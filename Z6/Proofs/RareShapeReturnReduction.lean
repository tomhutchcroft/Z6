module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Law
import Z6.Foundations.TwoPoint
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Foundations.RootedLaw
import Z6.Foundations.CovarianceSign
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LastVisitExitWeightBounds
import Z6.Proofs.LastVisitPairDeletionBoundAux

/-! # Reduction of the rare part to a row test -/

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary230

/-- `J * μ`. -/
noncomputable def Jmu (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z))

/-- `J * τ`. -/
noncomputable def Jtau (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (interaction L z) * twoPoint L β (x - z)

theorem chiReal_coe (L : ℕ) (β : ℝ≥0) : chiReal L (β : ℝ) = (susceptibility L β).toReal := by
  simp [chiReal]

theorem susc_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    susceptibility L β = ENNReal.ofReal (chiReal L (β : ℝ)) := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]

theorem chi_pos {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < chiReal L (β : ℝ) :=
  chiReal_pos (by simpa using hβ)

theorem twoPoint_eq_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (y : Fin 6 → ℤ) :
    twoPoint L β y = susceptibility L β * ENNReal.ofReal (normalizedTwoPoint L β y) := by
  unfold normalizedTwoPoint
  rw [ENNReal.ofReal_div_of_pos (chi_pos hβ), ENNReal.ofReal_toReal (twoPoint_ne_top L β y),
    ← susc_eq hβ]
  rw [ENNReal.mul_div_cancel (by have := one_le_susceptibility L β; intro h; rw [h] at this; simp at this)
    (susceptibility_lt_top hβ).ne]

theorem Jtau_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Fin 6 → ℤ) :
    Jtau L β x = susceptibility L β * Jmu L β x := by
  unfold Jtau Jmu
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [twoPoint_eq_mul hβ, mul_left_comm]

theorem explorationRate_Jtau {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    explorationRate L β (Jtau L β) C w = susceptibility L β * explorationRate L β (Jmu L β) C w := by
  unfold explorationRate finLift
  split_ifs with h
  · simp_rw [Jtau_eq hβ, mul_left_comm _ (susceptibility L β), ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    ring
  · simp

theorem Jmu_le_one {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (x : Fin 6 → ℤ) : Jmu L β x ≤ 1 := by
  unfold Jmu
  have h1 : ∀ y, ENNReal.ofReal (normalizedTwoPoint L β y) ≤ 1 := by
    intro y
    refine ENNReal.ofReal_le_one.2 ?_
    unfold normalizedTwoPoint
    rw [div_le_one (chi_pos hβ)]
    rw [chiReal_coe]
    refine ENNReal.toReal_mono (susceptibility_lt_top hβ).ne ?_
    rw [← tsum_twoPoint]
    exact le_tsum _ y
  calc _ ≤ ∑' z, ENNReal.ofReal (interaction L z) * 1 := by
        refine tsum_le_tsum fun z => ?_
        gcongr
        exact h1 _
    _ = ∑' z : Fin 6 → ℤ, ENNReal.ofReal (interaction L (z - 0)) := by simp
    _ = 1 := Auxiliary226.row_sum hL 0

theorem tsum_attach_eq {L : ℕ} (hL : 1 ≤ L) (C : Finset (Fin 6 → ℤ)) :
    ∑' i : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L C i) = (C.card : ℝ≥0∞) := by
  unfold attachWeight
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp [Auxiliary226.row_sum hL]

theorem explorationRate_Jmu_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    explorationRate L β (Jmu L β) A w ≤ (A.encard : ℝ≥0∞) * susceptibility L β := by
  unfold explorationRate finLift
  split_ifs with h
  · set C := h.toFinset with hC
    have henc : (A.encard : ℝ≥0∞) = (C.card : ℝ≥0∞) := by
      rw [Set.Finite.encard_eq_coe_toFinset_card h]
      simp [hC]
    rw [henc]
    have hin : ∀ i : Fin 6 → ℤ, ∑' v, twoPointOff L β C i v * Jmu L β (v - w) ≤
        susceptibility L β := by
      intro i
      calc _ ≤ ∑' v, twoPoint L β (v - i) * 1 := by
            refine tsum_le_tsum fun v => ?_
            gcongr
            · exact Auxiliary227.twoPointOff_le_twoPoint L β C i v
            · exact Jmu_le_one hL hβ _
        _ = ∑' x, twoPoint L β x := by
            simp only [mul_one]
            exact (Equiv.subRight i).tsum_eq (twoPoint L β)
        _ = _ := tsum_twoPoint L β
    calc _ ≤ ∑' i : {i : Fin 6 → ℤ // i ∉ C},
          ENNReal.ofReal (attachWeight L C i) * susceptibility L β := by
          refine tsum_le_tsum fun i => ?_
          gcongr
          exact hin i
      _ ≤ ∑' i : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L C i) * susceptibility L β :=
          tsum_comp_le_tsum_of_injective
            (Subtype.val_injective (p := fun x : Fin 6 → ℤ => x ∉ C))
            (fun i => ENNReal.ofReal (attachWeight L C i) * susceptibility L β)
      _ = _ := by rw [ENNReal.tsum_mul_right, tsum_attach_eq hL]
  · exact bot_le

theorem cs_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 3 =
      ENNReal.ofReal (flowS L (β : ℝ) ^ 3) := by
  have hχ := chi_pos hβ
  have hx : 0 ≤ xiSqReal L (β : ℝ) := by
    unfold xiSqReal; positivity
  have h6 : corrLength L β ^ 6 = xiSqReal L (β : ℝ) ^ 3 := by
    unfold corrLength
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hx]
  rw [h6, susc_eq hβ, flowS, div_pow, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow hx, ENNReal.ofReal_pow hχ.le]

theorem cs_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 3 < ⊤ := by
  rw [cs_eq hβ]; exact ENNReal.ofReal_lt_top

theorem rowNorm_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ p, (explorationRateNorm L β β (Jmu L β) p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
      (1 / (100000 : ℝ)) < ⊤ := by
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  set K : ℝ≥0∞ := ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 3 *
    susceptibility L β with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (cs_lt_top hβ).ne (susceptibility_lt_top hβ).ne
  have hpt : ∀ p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ),
      explorationRateNorm L β β (Jmu L β) p.1 p.2 ≤ K * (p.1.encard : ℝ≥0∞) := by
    intro p
    unfold explorationRateNorm
    calc _ ≤ ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 3 *
          ((p.1.encard : ℝ≥0∞) * susceptibility L β) := by
          gcongr
          exact explorationRate_Jmu_le hL hβ _ _
      _ = _ := by rw [hK]; ring
  have hN : (100000 : ℝ) = ((100000 : ℕ) : ℝ) := by norm_num
  calc ∫⁻ p, (explorationRateNorm L β β (Jmu L β) p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β
      ≤ ∫⁻ p, (fun A : Set (Fin 6 → ℤ) => (K * (A.encard : ℝ≥0∞)) ^ (100000 : ℕ)) p.1
          ∂rootedLaw L β := by
        refine lintegral_mono fun p => ?_
        rw [hN, ENNReal.rpow_natCast]
        exact pow_le_pow_left' (hpt p) _
    _ = volumeBiased L β (fun A : Set (Fin 6 → ℤ) => (K * (A.encard : ℝ≥0∞)) ^ (100000 : ℕ)) :=
        Auxiliary257.lintegral_fst_rootedLaw hβ (fun A : Set (Fin 6 → ℤ) => (K * (A.encard : ℝ≥0∞)) ^ (100000 : ℕ))
    _ < ⊤ := by
        unfold volumeBiased
        refine ENNReal.div_lt_top ?_ ?_
        · have : ∀ ω : Bond → Bool, ((cluster ω 0).encard : ℝ≥0∞) *
              (K * ((cluster ω 0).encard : ℝ≥0∞)) ^ (100000 : ℕ) =
              K ^ (100000 : ℕ) * ((cluster ω 0).encard : ℝ≥0∞) ^ (100000 + 1 : ℕ) := by
            intro ω; rw [mul_pow]; ring
          simp_rw [this]
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hKt)]
          exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top (lt_top_iff_ne_top.2 hKt))
            (volumeMoment_lt_top hβ _)).ne
        · exact (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'

noncomputable def exitWeightD (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
      offMoment L β C 1 x) / susceptibility L β

theorem holder_bound (L : ℕ) (β : ℝ≥0) (U e : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ p, e p * U p ∂rootedLaw L β ≤
      (∫⁻ p, U p ^ (100000 : ℝ) ∂rootedLaw L β) ^ (1 / (100000 : ℝ)) *
        (∫⁻ p, e p ^ ((100000 : ℝ) / (100000 - 1)) ∂rootedLaw L β) ^
          (1 / ((100000 : ℝ) / (100000 - 1))) := by
  have hpq : (100000 : ℝ).HolderConjugate ((100000 : ℝ) / (100000 - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).2 rfl
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (rootedLaw L β) hpq
    (Auxiliary257.aemeasurable_rootedLaw L β U) (Auxiliary257.aemeasurable_rootedLaw L β e)
  simpa [mul_comm] using h

theorem rowNorm_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) :
    (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
        (1 / (100000 : ℝ)) =
      ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 3 *
        (∫⁻ p, (explorationRate L β g p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
          (1 / (100000 : ℝ)) := by
  set c := ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 3 with hc
  have hct : c ≠ ⊤ := (cs_lt_top hβ).ne
  have h1 : ∀ p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ),
      (explorationRateNorm L β β g p.1 p.2) ^ (100000 : ℝ) =
        c ^ (100000 : ℝ) * (explorationRate L β g p.1 p.2) ^ (100000 : ℝ) := by
    intro p
    unfold explorationRateNorm
    rw [← hc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hct),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

/-- the real inequality at the end -/
theorem real_ineq {G χ V S lam C₁ c4 : ℝ} (hG : 0 < G) (hχ : 0 < χ) (hV : 0 < V) (hS : 0 ≤ S)
    (hc4 : 0 < c4) (hC₁ : 0 < C₁) (hlam : lam = c4 * (V ^ 2 / S ^ 3)) :
    (G ^ 2 * χ)⁻¹ * χ * (C₁ * G * lam ^ (1 - 1 / 155 - 3 / 100000 : ℝ)) ≤
      C₁ / c4 * lam ^ (2 - 1 / 155 - 3 / 100000 : ℝ) / (G * V ^ 2) * S ^ 3 := by
  have hl0 : 0 ≤ lam := by rw [hlam]; positivity
  rcases hl0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by norm_num)]
    simp only [mul_zero]
    positivity
  · have hS0 : S ≠ 0 := by
      rintro rfl
      rw [hlam] at hpos
      simp at hpos
    have hS3 : S ^ 3 ≠ 0 := pow_ne_zero _ hS0
    have hlS : lam * S ^ 3 = c4 * V ^ 2 := by
      rw [hlam]; field_simp
    have he : (2 - 1 / 155 - 3 / 100000 : ℝ) = (1 - 1 / 155 - 3 / 100000 : ℝ) + 1 := by ring
    rw [he, Real.rpow_add hpos, Real.rpow_one]
    have : C₁ / c4 * (lam ^ (1 - 1 / 155 - 3 / 100000 : ℝ) * lam) / (G * V ^ 2) * S ^ 3 =
        C₁ * lam ^ (1 - 1 / 155 - 3 / 100000 : ℝ) * (lam * S ^ 3) / (c4 * (G * V ^ 2)) := by
      field_simp
    rw [this, hlS]
    apply le_of_eq
    field_simp

end Auxiliary230

open Auxiliary230 in
theorem rare_shape_return_reduction_of_inputs
    (h_last_visit_pair_deletion_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 →
      0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
          (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
              offMoment L β C 1 x) / susceptibility L β
        let g (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) * twoPoint L β (x - z)
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          ENNReal.ofReal (G ^ 2 * χ) * pair (fun A C => f C * lossAC 1 A C) ≤
            ∫⁻ p, f p.1 * finLift (fun C => exitWeight C p.2) p.1 * explorationRate L β g p.1 p.2 ∂rootedLaw L β)
    (h_rare_shape_exit_and_pair_bounds : ∀ (C₀ : ℝ), 0 < C₀ → ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
      δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ ν m : ℝ, 0 < ν → 1 < m →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
          (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
              offMoment L β C 1 x) / susceptibility L β
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          let F (A : Set (Fin 6 → ℤ)) := if ENNReal.ofReal (d ^ ν) < f A then f A else 0
          let p := m / (m - 1)
          pair (fun A B => (f B - F B) * lossAC 1 A B) ≤ ENNReal.ofReal (3 * d ^ (1 + ν)) ∧
          (∫⁻ s, (F s.1 * finLift (fun C => exitWeight C s.2) s.1) ^ p ∂rootedLaw L β) ^
            (1 / p) ≤ ENNReal.ofReal (C * G * d ^ (1 - ν - 3 / m)))
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let V := flowV L β
        let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
          (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
        let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
          ENNReal.ofReal (normalizedTwoPoint L β (x - z))
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          let F (A : Set (Fin 6 → ℤ)) := if ENNReal.ofReal (d ^ (1/155 : ℝ)) < f A then f A else 0
          rowNorm Jμ 100000 < ⊤ ∧ pair (fun A B => F B * lossAC 1 A B) ≤
            ENNReal.ofReal (C * d ^ (2 - 1/155 - 3/100000 : ℝ) / (G * V ^ 2)) *
              rowNorm Jμ 100000 := by
  obtain ⟨L₂, h2⟩ := h_last_visit_pair_deletion_bound δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₁, hC₁, h1'⟩ := h_rare_shape_exit_and_pair_bounds C₀ hC₀ δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L₁, h1⟩ := h1' (1 / 155) 100000 (by norm_num) (by norm_num)
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  refine ⟨C₁ / continuumC4, by positivity, max (max L₁ L₂) 1, ?_⟩
  intro L hL T hist β hβ hS hT
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hr := h1 L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) T hist β hβ hS hT
  have hl := h2 L (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) T hist β hβ hS hT
  intro G χ d pair lossAC V rowNorm Jμ f hinv hbd hvb F
  have hrow : rowNorm Jμ 100000 < ⊤ := rowNorm_lt_top hL1 hβ
  refine ⟨hrow, ?_⟩
  have hχ : 0 < chiReal L (β : ℝ) := chi_pos hβ
  have hGpos : 0 < G := Auxiliary226.flow_pos hL1 hβ
  have hVpos : 0 < V := flowV_pos (by simpa using hβ)
  have hS0 : 0 ≤ flowS L (β : ℝ) := flowS_nonneg _ _
  have hd : d = continuumC4 * (V ^ 2 / (flowS L (β : ℝ)) ^ 3) := rfl
  have hreal := real_ineq hGpos hχ hVpos hS0 hc4 hC₁ hd
  have hFinv : ∀ (x : Fin 6 → ℤ) A, F ((· + x) '' A) = F A := by
    intro x A; simp only [F, hinv]
  have hlast : ENNReal.ofReal (G ^ 2 * χ) * pair (fun A C => F C * lossAC 1 A C) ≤
      ∫⁻ p, F p.1 * finLift (fun C => exitWeightD L β C p.2) p.1 *
        explorationRate L β (Jtau L β) p.1 p.2 ∂rootedLaw L β := hl F hFinv
  have hrare : (∫⁻ s, (F s.1 * finLift (fun C => exitWeightD L β C s.2) s.1) ^
      ((100000 : ℝ) / (100000 - 1)) ∂rootedLaw L β) ^ (1 / ((100000 : ℝ) / (100000 - 1))) ≤
      ENNReal.ofReal (C₁ * G * d ^ (1 - 1 / 155 - 3 / 100000 : ℝ)) :=
    (hr f hinv hbd hvb).2
  have hrowEq : rowNorm Jμ 100000 = ENNReal.ofReal (flowS L (β : ℝ) ^ 3) *
      (∫⁻ p, (explorationRate L β (Jmu L β) p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
        (1 / (100000 : ℝ)) := by
    refine (rowNorm_eq hβ (Jmu L β)).trans ?_
    rw [cs_eq hβ]
  set EJ := (∫⁻ p, (explorationRate L β (Jmu L β) p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
        (1 / (100000 : ℝ)) with hEJ
  have hsusc : susceptibility L β = ENNReal.ofReal χ := susc_eq hβ
  have hsne : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have ha0 : ENNReal.ofReal (G ^ 2 * χ) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hI : ∫⁻ p, F p.1 * finLift (fun C => exitWeightD L β C p.2) p.1 *
        explorationRate L β (Jtau L β) p.1 p.2 ∂rootedLaw L β ≤
      susceptibility L β * (EJ * ENNReal.ofReal (C₁ * G * d ^ (1 - 1 / 155 - 3 / 100000 : ℝ))) := by
    calc _ = ∫⁻ p, susceptibility L β * (explorationRate L β (Jmu L β) p.1 p.2 *
            (F p.1 * finLift (fun C => exitWeightD L β C p.2) p.1)) ∂rootedLaw L β := by
          refine lintegral_congr fun p => ?_
          rw [explorationRate_Jtau hβ]; ring
      _ = susceptibility L β * ∫⁻ p, (F p.1 * finLift (fun C => exitWeightD L β C p.2) p.1) *
            explorationRate L β (Jmu L β) p.1 p.2 ∂rootedLaw L β := by
          rw [lintegral_const_mul' _ _ hsne]
          congr 1
          refine lintegral_congr fun p => ?_
          ring
      _ ≤ _ := by
          gcongr
          refine (holder_bound L β (fun p => explorationRate L β (Jmu L β) p.1 p.2)
            (fun p => F p.1 * finLift (fun C => exitWeightD L β C p.2) p.1)).trans ?_
          gcongr
  calc pair (fun A B => F B * lossAC 1 A B)
      = (ENNReal.ofReal (G ^ 2 * χ))⁻¹ *
          (ENNReal.ofReal (G ^ 2 * χ) * pair (fun A B => F B * lossAC 1 A B)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (G ^ 2 * χ))⁻¹ * (susceptibility L β *
          (EJ * ENNReal.ofReal (C₁ * G * d ^ (1 - 1 / 155 - 3 / 100000 : ℝ)))) :=
        by have hlI := hlast.trans hI; gcongr
    _ = ENNReal.ofReal ((G ^ 2 * χ)⁻¹ * χ * (C₁ * G * d ^ (1 - 1 / 155 - 3 / 100000 : ℝ))) * EJ := by
        have hdn : 0 ≤ d ^ (1 - 1 / 155 - 3 / 100000 : ℝ) := Real.rpow_nonneg
          (by rw [hd]; positivity) _
        have hinv' : (ENNReal.ofReal (G ^ 2 * χ))⁻¹ = ENNReal.ofReal ((G ^ 2 * χ)⁻¹) :=
          (ENNReal.ofReal_inv_of_pos (by positivity)).symm
        rw [hinv', hsusc, ENNReal.ofReal_mul (by positivity : 0 ≤ (G ^ 2 * χ)⁻¹ * χ),
          ENNReal.ofReal_mul (by positivity : 0 ≤ (G ^ 2 * χ)⁻¹)]
        ring
    _ ≤ ENNReal.ofReal (C₁ / continuumC4 * d ^ (2 - 1 / 155 - 3 / 100000 : ℝ) / (G * V ^ 2) *
          flowS L (β : ℝ) ^ 3) * EJ := by
        gcongr
    _ = ENNReal.ofReal (C₁ / continuumC4 * d ^ (2 - 1 / 155 - 3 / 100000 : ℝ) / (G * V ^ 2)) *
          rowNorm Jμ 100000 := by
        rw [hrowEq, ← mul_assoc, ENNReal.ofReal_mul]
        have : 0 ≤ C₁ / continuumC4 * d ^ (2 - 1 / 155 - 3 / 100000 : ℝ) / (G * V ^ 2) :=
          div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by rw [hd]; positivity) _))
            (by positivity)
        exact this

end Z6

end
