module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import all Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux3
import Z6.Proofs.TwoSeededCycleSwitching
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Proofs.CycleGeneratorRootResidualBoundAux
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import Z6.Proofs.JoiningPairRateMoment
import Z6.Proofs.PivotalPairAllPowerTail
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
public import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Proofs.SelectingContactPivotalVolumeTail
import all Z6.Proofs.AttachmentRowMarginalAndLossBounds
import Z6.Proofs.UnmarkedFirstPairContactLossBound
import Z6.Foundations.Rerooting

/-! Wave residual estimates from the coarse history's pair-forcing and moment bounds. -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open Z6.TreeWitnesses (Site)

namespace Z6.Auxiliary2713.FixedRankSpatialCycleLawsOnHistory

private theorem aux16_wave_test {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (k : EuclideanSpace ℝ (Fin 6))
    (hk : ‖k‖ * corrLength L β ≤ 1) :
    let θ := F19.rescaledTorusFrequency 1 k
    let f := Auxiliary2972.test L β k
    (∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
      finLift f ((fun a => x + a) '' A) = finLift f A) ∧
    (∀ A : Finset (Fin 6 → ℤ), f A ≤ ENNReal.ofReal (3 / flowG L β)) ∧
    volumeBiased L β (fun A => finLift f A ^ 2) ≤ markVariance L β θ := by
  intro θ f
  have he (A : Set (Fin 6 → ℤ)) (hA : A.Finite) : finLift f A =
      ENNReal.ofReal (Auxiliary2972.residual L β k A) := by
    rw [← hA.coe_toFinset, finLift_coe]
    rfl
  refine ⟨?_, fun A => ENNReal.ofReal_le_ofReal (Auxiliary2972.mark hL hb hg k hk _), ?_⟩
  · intro A x
    by_cases hA : A.Finite
    · have hm := Auxiliary265.isCovariant_fourierMark θ
      have hfin : volumeBiased L β (fun B => ‖fourierMark θ B‖ₑ ^ 2) < ⊤ := by
        refine lt_of_le_of_lt (b := volumeBiased L β (fun _ => 1)) (Auxiliary214.volumeBiased_mono _ _ ?_) ?_
        · intro B
          rw [← ofReal_norm]
          exact pow_le_one₀ (by simp) (ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ B))
        · rw [Auxiliary265.volumeBiased_one hb]; exact ENNReal.one_lt_top
      have hc := Auxiliary140.contact_covariant hL hb _ hm hfin
      rw [he _ (hA.image _), he A hA]
      change ENNReal.ofReal ‖markResidual L β θ (x +ᵥ A)‖ = ENNReal.ofReal ‖markResidual L β θ A‖
      rw [markResidual, hc A hA x, hm A hA x, mul_left_comm (markRayleigh _ _ _),
        ← mul_sub, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul]
      rfl
    · have hI : ¬ ((fun a => x + a) '' A).Finite :=
        fun h => hA (h.of_finite_image (add_right_injective x).injOn)
      simp only [finLift, hI, hA, dite_false]
  · refine Auxiliary214.volumeBiased_mono _ _ ?_
    intro A
    by_cases hA : A.Finite
    · rw [he _ hA, Auxiliary2972.residual, ofReal_norm]
      exact le_rfl
    simp [finLift, hA]

/-- The pair-forcing hypothesis controls the wave residual after scaling its variance to the
prescribed test budget. -/
private theorem aux16_single_wave {L : ℕ} {β : ℝ≥0} {j C₀ : ℝ} (Cpair : ℝ → ℝ)
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hj : 0 < j) (hC₀ : 0 < C₀)
    (k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ * corrLength L β ≤ 1)
    (hv : markVariance L β (F19.rescaledTorusFrequency 1 k) ≤ ENNReal.ofReal (C₀*j)) :
    let G := flowG L β
    let χ := chiReal L β
    let P (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
      Auxiliary415.pairNum L β f / ENNReal.ofReal (G * χ ^ 2)
    let Y (A D : Set (Fin 6 → ℤ)) := mergeRate L A D / ENNReal.ofReal (G * χ)
    let loss (A D : Set (Fin 6 → ℤ)) :=
      finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β 1 A' D')) D) A
    (∀ C_f ≥ (0 : ℝ), ∀ f : Finset (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
        finLift f ((fun a => x + a) '' A) = finLift f A) →
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
      volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
      P (fun A D => Y A D * (finLift f A + loss A D)) ≤
        ENNReal.ofReal (Cpair C_f * j ^ (1 + Auxiliary2972.κ / 4))) →
    Auxiliary2972.singleMark L β (Auxiliary2972.residual L β k) ≤
      ENNReal.ofReal ((1+C₀) * |Cpair 3| * j ^ (1 + Auxiliary2972.κ / 4)) := by
  intro G χ P Y loss hF
  let a := (1+C₀)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC₀])
  have hac : a^2 * C₀ ≤ 1 := calc
    a^2 * C₀ ≤ a * C₀ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le ha₁) hC₀.le
    _ ≤ 1 := by
      unfold a
      rw [inv_mul_eq_div, div_le_one (by positivity)]
      linarith
  let f := fun A => ENNReal.ofReal a * Auxiliary2972.test L β k A
  have hf (A : Set (Fin 6 → ℤ)) :
      finLift f A = ENNReal.ofReal a * finLift (Auxiliary2972.test L β k) A := by
    by_cases h : A.Finite
    · rw [← h.coe_toFinset, finLift_coe, finLift_coe]
    · simp [finLift, h]
  obtain ⟨hshift, hmax, hvar⟩ := aux16_wave_test hL hb hg k hk
  have hfvar : volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j := by
    simp_rw [hf, mul_pow]
    rw [Auxiliary214.volumeBiased_const_mul' _ _ _ (by finiteness)]
    refine (mul_le_mul' le_rfl (hvar.trans hv)).trans ?_
    rw [← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hj.le hac
  have hs (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
      finLift f ((fun z => x + z) '' A) = finLift f A := by rw [hf, hf, hshift A x]
  have hfmax (A : Finset (Fin 6 → ℤ)) (_ : A.Nonempty) : f A ≤ ENNReal.ofReal (3 / G) :=
    (mul_le_mul' (ENNReal.ofReal_le_one.mpr ha₁) (hmax A)).trans_eq (one_mul _)
  have h := hF 3 (by norm_num) f hs hfmax hfvar
  let B := P (fun A D => Y A D * finLift (Auxiliary2972.test L β k) A)
  have hle : ENNReal.ofReal a * B ≤ _ := calc
    ENNReal.ofReal a * B = P (fun A D => Y A D * finLift f A) := by
      simp only [B, hf, mul_left_comm (Y _ _), P, Auxiliary415.pairNum_const_mul ENNReal.ofReal_ne_top,
        mul_div_assoc]
    _ ≤ P (fun A D => Y A D * (finLift f A + loss A D)) := by
      unfold P
      refine ENNReal.div_le_div_right (Auxiliary415.pairNum_mono_on ?_) _
      intro ω D _ _
      exact mul_le_mul' le_rfl le_self_add
    _ ≤ ENNReal.ofReal (Cpair 3 * j ^ (1 + Auxiliary2972.κ / 4)) := h
  have hB : Auxiliary2972.singleMark L β (Auxiliary2972.residual L β k) = B := by
    unfold Auxiliary2972.singleMark B
    simp only [Auxiliary366.oneContact_base, Auxiliary2972.residual_lift]
    rfl
  rw [hB]
  have ha' : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hdiv : B ≤ ENNReal.ofReal (|Cpair 3| * j ^ (1 + Auxiliary2972.κ / 4)) / ENNReal.ofReal a := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl ha') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hle.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  refine hdiv.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos ha]
  congr 1
  unfold a
  rw [div_inv_eq_mul]
  ring

-- Retain the tail before the contact reduction.
open Auxiliary1457 in
private theorem aux16_one_contact_tail (r : ℕ) (ν Q : ℝ)
    (hν : 0 < ν) (hQ : 0 < Q) (c₀ M : ℝ) (hc₀ : 0 < c₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0},
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) →
      c₀ ≤ flowG L β → flowB L β ≤ M → 0 < flowLambda L β → flowLambda L β ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom k) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A =>
              ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q + 1))) ^ (1 / 2 : ℝ)) →
      Auxiliary366.oneContact L β (fun ω A H x v =>
        Auxiliary366.tailTest (ENNReal.ofReal (flowLambda L β ^ (-ν)))
          (ENNReal.ofReal (flowG L β)⁻¹) r (Auxiliary366.marks L β (clockScale L β) ω A H x v)) ≤
            ENNReal.ofReal (C * flowLambda L β ^ Q) := by
  let p : ℝ := (Q + 1) / ν
  have hp : 0 ≤ p := by unfold p; positivity
  have hνp : ν * p = Q + 1 := by unfold p; field_simp [hν.ne']
  obtain ⟨k, hk⟩ := exists_nat_ge ((r : ℝ) + 1 + p)
  let n := k + 1
  let j := 2 * n
  have hn : 1 ≤ n := by unfold n; omega
  have hj : 1 ≤ j := by unfold j; omega
  have hnj : n ≤ j := by unfold j; omega
  have hjr : (r : ℝ) + 1 + p ≤ j := hk.trans (by exact_mod_cast (show k ≤ j by unfold j n; omega))
  let B := 1 + ∑ i ∈ Finset.range (j + 3), |Cmom i|
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBC (i : ℕ) (hi : i ≤ j + 2) : Cmom i ≤ B := by
    have hh := Finset.single_le_sum (f := fun i => |Cmom i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (show i < j + 3 by omega))
    unfold B
    linarith [le_abs_self (Cmom i)]
  let Cp := max 1 (Cpiv j)
  have hCp : 0 < Cp := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨Kr, hKr, hrate⟩ := Auxiliary1205.pair_score n hn
  let V := Kr * B * M ^ j
  let H := (2 * |M|) ^ j * Cp * (1 + B) ^ (1 / 2 : ℝ)
  let S := (5 : ℝ) ^ ((j : ℝ) - 1) * (1 + B + B + V + H)
  have hV : 0 ≤ V := by unfold V j; rw [pow_mul]; positivity
  have hS : 0 < S := by unfold S H; positivity
  let C := (S / c₀) * c₀⁻¹
  refine ⟨j+2, by omega, C, by unfold C; positivity, ?_⟩
  intro L β hL₁ hβ hhalf hGlow hBM hl hl₁ hvol hpiv
  let lam := flowLambda L β
  let G := flowG L β
  let χ := chiReal L β
  let ζ := zetaReal L β
  let μ := Auxiliary366.marksLaw L β (clockScale L β)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < G := hc₀.trans_le hGlow
  have hχ : 0 < χ := chiReal_pos hβ'
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hclock : 0 ≤ clockScale L β := by
    unfold clockScale switchingFactor
    have hβpos : 0 < (β : ℝ) := by linarith
    exact (div_pos (mul_pos hG hχ) (div_pos (entryJ_pos hL₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβpos (entryJ_pos hL₁)))))).le
  have hglo : c₀ * lam ≤ G := (mul_le_of_le_one_right hc₀.le hl₁).trans hGlow
  have hM : 0 < M := (show 0 < flowB L β by
    unfold flowB flowV
    exact div_pos (Real.sqrt_pos.mpr (div_pos hζ (pow_pos hχ 2))) hG).trans_le hBM
  have hscale : ζ ≤ (M * (G * χ))^2 := by
    unfold flowB flowV at hBM
    rw [Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le, div_le_iff₀ hG, div_le_iff₀ hχ, mul_assoc] at hBM
    exact (Real.sqrt_le_iff.mp hBM).2
  have vol (i : ℕ) (hi : i ≤ j+1) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^i) ≤ ENNReal.ofReal B := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hβ i]
    exact ENNReal.ofReal_le_ofReal
      ((hvol (i+1) (by omega) (by omega)).trans (hBC _ (by omega)))
  have rate := Auxiliary1205.rate_moment hL₁ hβ hG hM hKr hB hscale n (hrate hL₁ hhalf hβ)
    ((hvol (n+1) (by omega) (by omega)).trans (hBC _ (by omega)))
  have clock := pivotal_mark_moment hL₁ hβ hhalf hG hχ hζ hB hBM j hCp
    (vol _ le_rfl) (fun U u => (hpiv j hj (by omega) U u).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) le_rfl) le_rfl))
  have sreal : susceptibility L β = ENNReal.ofReal χ := by
    rw [show χ = _ from chiReal_coe L β, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have norm_bound (X : ℝ≥0∞) (D : ℝ) (hD : 0 ≤ D)
      (h : X ≤ susceptibility L β ^ 2 * ENNReal.ofReal D) :
      X / ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (D / G) := by
    refine (ENNReal.div_le_div_right h _).trans_eq ?_
    rw [sreal, ← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_mul (pow_nonneg hχ.le _),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    exact (div_eq_div_iff (mul_ne_zero hG.ne' (pow_ne_zero _ hχ.ne')) hG.ne').2 (by ring)
  have shape (F : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z, F (z.1, z.2.1, z.2.2.1) ∂μ) =
        Auxiliary1205.pair L β (fun A B => F (ENNReal.ofReal (Auxiliary1205.Z L β A),
          ENNReal.ofReal (Auxiliary1205.Z L β B), ENNReal.ofReal (Auxiliary1205.Y L β A B))) /
          ENNReal.ofReal (G * χ ^ 2) := by
    let F' (A B : Set Site) := F ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
      (B.encard : ℝ≥0∞) / ENNReal.ofReal ζ, mergeRate L A B / ENNReal.ofReal (G * χ))
    have hf : Measurable (fun z : Auxiliary366.Marks => F (z.1, z.2.1, z.2.2.1)) :=
      hF.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
    change (∫⁻ z, F (z.1,z.2.1,z.2.2.1) ∂Auxiliary366.marksLaw L β (clockScale L β)) = _
    rw [Auxiliary366.marks_integral hβ (clockScale L β) (fun z => F (z.1,z.2.1,z.2.2.1)) hf]
    change Auxiliary366.oneContact L β (fun _ A B _ _ => F' A B) = _
    rw [Auxiliary366.oneContact_base, ← shape_pair_eq hβ F']
    congr 1
    apply congrArg (Auxiliary1205.pair L β)
    funext A B
    simp only [F', Auxiliary1205.Z, Auxiliary1205.Y, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    rw [ENNReal.ofReal_div_of_pos (show 0 < flowG L β * chiReal L β from mul_pos hG hχ),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
        (Auxiliary243.mergeRate_le_card hL₁ A B))]
    rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_div_of_pos hζ,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h₀ : (∫⁻ _ : Auxiliary366.Marks, (1 : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (1 / G) := by
    rw [show (∫⁻ _ : Auxiliary366.Marks, (1 : ℝ≥0∞) ∂μ) =
        (∫⁻ z, (fun _ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => (1 : ℝ≥0∞)) (z.1,z.2.1,z.2.2.1) ∂μ) from rfl,
      shape _ measurable_const]
    apply norm_bound _ 1 (by norm_num)
    rw [ENNReal.ofReal_one, mul_one, pow_two]
    exact (Auxiliary1205.first hL₁ β (fun _ => 1)).trans
      (by simp [Auxiliary1205.avg, Auxiliary93.root_mass_total hβ])
  let W (A : Finset Site) := ENNReal.ofReal (Auxiliary1205.Z L β A) ^ j
  have hW : Auxiliary1205.avg L β W ≤ susceptibility L β * ENNReal.ofReal B :=
    Auxiliary1205.avg_vol hβ (vol _ (by omega))
  have h₁ : (∫⁻ z, z.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (B / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.1 ^ j) (by fun_prop)]
    exact norm_bound _ B hB.le ((Auxiliary1205.first hL₁ β W).trans (by rw [pow_two, mul_assoc]; gcongr))
  have h₁' : (∫⁻ z, z.2.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (B / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.2.1 ^ j) (by fun_prop)]
    have h := Auxiliary1205.second hL₁ β W (fun A z => by
      simp only [W, Auxiliary1205.Z, Finset.card_image_of_injective _ (add_left_injective z)])
    exact norm_bound _ B hB.le (h.trans (by rw [pow_two, mul_assoc]; gcongr))
  have h₂ : (∫⁻ z, z.2.2.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (V / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.2.2 ^ j) (by fun_prop)]
    exact norm_bound _ V hV rate
  have h₃ (i : Fin 1) : (∫⁻ z, z.2.2.2 i ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (H / G) := by
    rw [Auxiliary366.marks_integral hβ _ _ (by fun_prop)]
    simpa only [Auxiliary366.marks, ENNReal.rpow_natCast] using clock
  have htail := Auxiliary1006.tail_bound 1 (μ.map Auxiliary1197.regroup) lam ν (r + 1) 0 p j G 0 hl
    (by positivity) le_rfl hp (by simpa using hjr) (by exact_mod_cast hj) _ _ _ _
    ((Auxiliary1197.group_pair μ (f := fun _ => 1) measurable_const).trans_le h₀)
    ((Auxiliary1197.group_pair μ (f := fun x => x.1 ^ (j : ℝ)) (by fun_prop)).trans_le h₁)
    ((Auxiliary1197.group_pair μ (f := fun x => x.2.1 ^ (j : ℝ)) (by fun_prop)).trans_le h₁')
    ((Auxiliary1197.group_pair μ (f := fun x => x.2.2 ^ (j : ℝ)) (by fun_prop)).trans_le h₂)
    (fun i => (Auxiliary1197.group_single μ i (f := fun x => x ^ (j : ℝ)) (by fun_prop)).trans_le (h₃ i))
  have hH : 0 ≤ H := by unfold H; positivity
  have htail' : (∫⁻ z in {z | ENNReal.ofReal (lam ^ (-ν)) < Auxiliary366.markSize z},
      Auxiliary366.markSize z ^ r * z.2.2.1 ∂μ) ≤ ENNReal.ofReal ((S / c₀) * lam ^ Q) := by
    have ht := Auxiliary1197.tail_transport μ G r 1 0 hG.le (by positivity) zero_le_one
      (ENNReal.ofReal (lam ^ (-ν)))
    have he := Auxiliary1006.assemble 1 (lam ^ (ν*p)) 1 j (1/G) (B/G) (V/G) (H/G)
      (Real.rpow_nonneg hl.le _) zero_le_one (by exact_mod_cast hj)
      (by positivity) (by positivity) (div_nonneg hV hG.le) (div_nonneg hH hG.le)
    simp only [ENNReal.rpow_natCast, ENNReal.rpow_one, Real.rpow_zero,
      ENNReal.ofReal_one, mul_one, ENNReal.rpow_zero] at ht
    simp only [Real.rpow_zero, ENNReal.rpow_zero, ENNReal.ofReal_one, mul_one] at htail
    have hscalar : lam ^ (ν * p) * 1 * (((1 + 4 : ℕ) : ℝ) ^ ((j : ℝ)-1) *
        (1/G + B/G + B/G + V/G + (1 : ℕ) * (H/G))) ≤ (S / c₀) * lam ^ Q := by
      norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, one_mul]
      rw [hνp, Real.rpow_add hl, Real.rpow_one]
      calc
        _ = (lam * (S / G)) * lam ^ Q := by unfold S; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hl.le _)
          rw [show lam * (S / G) = (lam * S) / G by ring, div_le_div_iff₀ hG hc₀]
          nlinarith [mul_le_mul_of_nonneg_right hglo hS.le]
    have hfirst := ht.trans (htail.trans ((by simpa only [ENNReal.ofReal_one, mul_one] using he :
      _ = _).trans_le (ENNReal.ofReal_le_ofReal hscalar)))
    simpa only [Auxiliary366.markSize, ENNReal.rpow_natCast, ENNReal.rpow_one, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      mul_one] using hfirst
  apply Auxiliary366.marks_tail hβ
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' htail' (ENNReal.ofReal_le_ofReal (inv_anti₀ hc₀ hGlow))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold C
  ring

/-- The marked wave term in the local generator estimate, in cycle units. -/
theorem aux16_wave_mass (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (M c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) (Cpair : ℝ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ},
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      0 < j → c₀ * j ≤ flowLambda L β → flowLambda L β ≤ 1 →
      c₀ ≤ flowG L β → flowB L β ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      (∀ θ, markVariance L β θ ≤ ENNReal.ofReal (C₀*j)) →
      let G := flowG L β
      let χ := chiReal L β
      let P (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set (Fin 6 → ℤ) // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A D : Set (Fin 6 → ℤ)) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let loss (A D : Set (Fin 6 → ℤ)) :=
        finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β 1 A' D')) D) A
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
          finLift f ((fun a => x + a) '' A) = finLift f A) →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        P (fun A D => Y A D * (finLift f A + loss A D)) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + Auxiliary2972.κ / 4))) →
      ∀ i : Fin r, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * corrLength L β ≤ 1 →
        Auxiliary2972.waveMass L β i w ≤ ENNReal.ofReal
          (cycleUnitU L β r * (C * flowLambda L β ^ (Auxiliary2972.κ / 16))) := by
  let ν := Auxiliary2972.κ / (16 * r)
  have hν : 0 < ν := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    dsimp [ν, Auxiliary2972.κ]
    positivity
  obtain ⟨J,hJ,T,hT,ht⟩ := aux16_one_contact_tail r ν 2 hν (by norm_num) c₀ M hc₀ Cmom Cpiv
  let q := 1 + Auxiliary2972.κ / 4
  have hq : 0 ≤ q := by norm_num [q, Auxiliary2972.κ]
  let A := 1 + (1+C₀) * |Cpair 3| * c₀ ^ (-q)
  let D := 2 ^ (r-2) * 2 * (A + 3 * T)
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨J,hJ,D,hD,?_⟩
  intro L β j hL hb hβ hj hlo hhi hg₀ hB hvol hpiv hvar G χ P Y loss hF i hi w hw
  let lam := flowLambda L β
  have hl : 0 < lam := (mul_pos hc₀ hj).trans_le hlo
  have hg := hc₀.trans_le hg₀
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have hx : 0 < (β : ℝ) := by linarith
  have hb₀ := NNReal.coe_pos.mp hx
  have hn : 0 < clockScale L β := by
    unfold clockScale switchingFactor
    exact div_pos (mul_pos hg hχ) (div_pos (entryJ_pos hL)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hx (entryJ_pos hL)))))
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  let B := Auxiliary2972.residual L β w
  have hraw := aux16_single_wave Cpair hL hb hg hj hC₀ w hw (hvar _) hF
  have hbase : Auxiliary2972.singleMark L β B ≤ ENNReal.ofReal (A * lam ^ (1 + Auxiliary2972.κ / 4)) := by
    refine hraw.trans (ENNReal.ofReal_le_ofReal ?_)
    have hjlam : j ≤ lam / c₀ := (le_div_iff₀ hc₀).mpr (by simpa [mul_comm] using hlo)
    have h := Real.rpow_le_rpow hj.le hjlam hq
    rw [Real.div_rpow hl.le hc₀.le, div_eq_mul_inv, ← Real.rpow_neg hc₀.le] at h
    change (1+C₀) * |Cpair 3| * j ^ q ≤ A * lam ^ q
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    unfold A
    have := Real.rpow_nonneg hl.le q
    nlinarith only [this]
  have htail := ht hL hb hβ hg₀ hB hl hhi hvol hpiv
  have hbound := Auxiliary2972.capped hb hg hχ hζ hr hn hl hhi hA hT B
    (Auxiliary2972.mark hL hb hg w hw) hbase (by simpa only [Auxiliary2972.cap, ν, Real.rpow_two] using htail)
  apply Auxiliary2972.control_scale hl hu (C := D) le_rfl
  refine le_trans ?_ (mul_le_mul' le_rfl hbound)
  let f (_ : Bond → Bool) (A _ : Set (Fin 6 → ℤ)) (_ _ : Fin 6 → ℤ)
      (_ _ : Fin 2 → Fin 6 → ℤ) := ENNReal.ofReal (B A)
  have hs := two_seeded_cycle_switching_of_inputs
    (fun _ hL _ hβ₀ hb => switching_lemma hL hβ₀ hb)
    resolved_two_contact_mass_and_marginal (fun _ _ _ hc => (pivotal_path_order hc))
    L hL β hb₀ hb r hr i hi f (fun _ _ _ _ _ _ => measurable_const) 0 0 le_rfl
    (Fin.pos_iff_ne_zero.mpr hi)
  dsimp only at hs
  simp only [f, Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hs
  have hSource := Auxiliary366.cycle_input_le hζ i none (fun A _ => ENNReal.ofReal (B A))
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, ENNReal.ofReal_one, div_one,
    mul_one] at hSource
  rw [Auxiliary2972.waveMass, Auxiliary155.mass_eq_rootBracket]
  refine (ENNReal.div_le_div_right hSource _).trans ?_
  rw [hs, Auxiliary2972.twoMark, Auxiliary366.contact_eq_arrows]
  refine mul_le_mul' le_rfl (ENNReal.div_le_div_right (Auxiliary532.rb_mono L β ?_) _)
  intro ω A
  refine tsum_le_tsum fun H => tsum_le_tsum fun v => tsum_le_tsum fun u =>
    tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (1 +
    ((pivotalDist ω (y 0) u + pivotalDist ω (y 1) u : ℕ) : ℝ) / clockScale L β) ^ (r - 2))]
  exact mul_le_mul' (Auxiliary366.count_choose_bound hr i hi ω (y 0) (y 1) u (clockScale L β) hn) le_rfl

/-- The first-contact residual term in the cycle generator. -/
theorem aux16_root_residual_mass (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (M c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) (Cpair : ℝ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ},
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      0 < j → c₀ * j ≤ flowLambda L β → flowLambda L β ≤ 1 →
      c₀ ≤ flowG L β → flowB L β ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      eta1 L β ≤ ENNReal.ofReal (C₀*j) →
      let G := flowG L β
      let χ := chiReal L β
      let P (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set (Fin 6 → ℤ) // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A D : Set (Fin 6 → ℤ)) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let loss (A D : Set (Fin 6 → ℤ)) :=
        finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β 1 A' D')) D) A
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
          finLift f ((fun a => x + a) '' A) = finLift f A) →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        P (fun A D => Y A D * (finLift f A + loss A D)) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + Auxiliary2972.κ / 4))) →
      ∀ i : Fin r, i ≠ 0 →
        Auxiliary155.mass L β 0 (Auxiliary155.residualTerm L β (markVector [0,i]) 1 0) ≤
          ENNReal.ofReal (cycleUnitU L β r * (C * flowLambda L β ^ (Auxiliary2972.κ / 16))) := by
  let ν := Auxiliary2972.κ / (16 * r)
  have hν : 0 < ν := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    dsimp [ν, Auxiliary2972.κ]
    positivity
  obtain ⟨J,hJ,T,hT,ht⟩ := aux16_one_contact_tail r ν 2 hν (by norm_num) c₀ M hc₀ Cmom Cpiv
  let q := 1 + Auxiliary2972.κ / 4
  have hq : 0 ≤ q := by norm_num [q, Auxiliary2972.κ]
  let a := (1+C₀)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC₀])
  have hac : a^2 * C₀ ≤ 1 := calc
    a^2 * C₀ ≤ a * C₀ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le ha₁) hC₀.le
    _ ≤ 1 := by
      unfold a
      rw [inv_mul_eq_div, div_le_one (by positivity)]
      linarith
  let A := 1 + a⁻¹ * |Cpair 2| * c₀ ^ (-q)
  let D := 2 ^ (r-2) * 2 * (A + 3 * T)
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨J,hJ,D,hD,?_⟩
  intro L β j hL hb hβ hj hlo hhi hg₀ hBM hvol hpiv hvar G χ P Y loss hF i hi
  let lam := flowLambda L β
  have hl : 0 < lam := (mul_pos hc₀ hj).trans_le hlo
  have hg := hc₀.trans_le hg₀
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have hx : 0 < (β : ℝ) := by linarith
  have hb₀ := NNReal.coe_pos.mp hx
  let n := clockScale L β
  have hn : 0 < n := by
    unfold n clockScale switchingFactor
    exact div_pos (mul_pos hg hχ) (div_pos (entryJ_pos hL)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hx (entryJ_pos hL)))))
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  let c (A : Finset Site) := attachRate L β 1 A - volumeBiasedReal L β (finLift (attachRate L β 1))
  let f₀ (A : Finset Site) := ENNReal.ofReal |c A|
  let br (A H : Set Site) := finLift (fun A' => |c A'|) A +
    finLift (fun A' => finLift (fun H' => contactLoss L β 1 A' H') H) A
  have hcontact (A H : Finset Site) : 0 ≤ contactLoss L β 1 A H :=
    Auxiliary155.contactLoss_nonneg hb 1 A H
  have hbrel (A H : Set Site) :
      ENNReal.ofReal (br A H) = finLift f₀ A + loss A H := by
    by_cases hA : A.Finite
    · rw [← hA.coe_toFinset]
      by_cases hH : H.Finite
      · rw [← hH.coe_toFinset]
        simp only [br, f₀, loss, finLift_coe, ENNReal.ofReal_add (abs_nonneg _) (hcontact _ _)]
      · simp only [br, f₀, loss, finLift_coe]
        simp [finLift, hH]
    · simp [br, loss, finLift, hA]
  have hMean := Auxiliary366.attachment_mean_bound hb hg hχ 1
    (fun A _ => Auxiliary1004.attachRate_le_inv hL hb hg 1 A)
  have htwo : (2 / G : ℝ) = G⁻¹ + G⁻¹ := by rw [div_eq_mul_inv]; ring
  have hcenter (A : Finset Site) : |c A| ≤ 2 / G := by
    have hn₀ := Auxiliary280.finLift_attach_nonneg hg.le 1 (A : Set Site)
    rw [finLift_coe] at hn₀
    have hv := Auxiliary1004.attachRate_le_inv hL hb hg 1 A
    have h := abs_add_le (attachRate L β 1 A) (-volumeBiasedReal L β (finLift (attachRate L β 1)))
    dsimp only [c]
    rw [abs_neg, abs_of_nonneg hn₀, abs_of_nonneg hMean.1] at h
    exact h.trans (by linarith only [hv,hMean.2,htwo])
  have hbr (A H : Set Site) (hA : A.Finite) (hH : H.Finite) (_ : A.Nonempty) (hd : Disjoint A H) :
      ENNReal.ofReal (br A H) ≤ ENNReal.ofReal 3 * ENNReal.ofReal G⁻¹ := by
    have hd' : Disjoint hA.toFinset hH.toFinset := by
      simpa [← Finset.disjoint_coe, hA.coe_toFinset, hH.coe_toFinset] using hd
    obtain ⟨_,_,_,he,_,_⟩ := exterior_deletion_loss_nonneg hL hb
      hA.toFinset hH.toFinset hd' 1 le_rfl
    have hnum : contactLossNum L β 1 hA.toFinset hH.toFinset ≤ (attachMoment L β hA.toFinset 1).toReal :=
      Auxiliary1004.num_le hL hb hA.toFinset hH.toFinset 1 le_rfl he
    have hLoss : contactLoss L β 1 hA.toFinset hH.toFinset ≤ G⁻¹ := by
      refine le_trans ?_ (Auxiliary1004.attachRate_le_inv hL hb hg 1 hA.toFinset)
      unfold contactLoss attachRate
      simp only [Nat.sub_self, pow_zero, mul_one, volumeMoment_one, ← chiReal_coe]
      rw [mul_right_comm]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    rw [← hA.coe_toFinset, ← hH.coe_toFinset, ← ENNReal.ofReal_mul (by norm_num)]
    simp only [br,finLift_coe]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hcenter hA.toFinset, hLoss, htwo])
  let f (A : Finset Site) := ENNReal.ofReal a * f₀ A
  have hf (A : Set Site) : finLift f A = ENNReal.ofReal a * finLift f₀ A := by
    by_cases h : A.Finite
    · rw [← h.coe_toFinset, finLift_coe, finLift_coe]
    · simp [finLift, h]
  have hshift (A : Set Site) (x : Site) : finLift f ((fun z => x + z) '' A) = finLift f A := by
    by_cases hA : A.Finite
    · rw [← hA.coe_toFinset, ← Finset.coe_image, finLift_coe, finLift_coe]
      unfold f f₀ c
      rw [show (fun z : Site => x + z) = (· + x) from funext fun z => add_comm x z,
        Auxiliary155.attachRate_shift]
    · have hn : ¬ ((fun z => x + z) '' A).Finite :=
        fun h => hA (h.of_finite_image (add_right_injective x).injOn)
      simp only [finLift, hn, hA, dite_false]
  have hvar' : volumeBiased L β (fun A => finLift f₀ A ^ 2) = eta1 L β := by
    unfold eta1
    apply congrArg (volumeBiased L β)
    funext A
    by_cases hA : A.Finite
    · rw [← hA.coe_toFinset, finLift_coe, finLift_coe]
      simp only [f₀]
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · simp [finLift, hA]
  have hfv : volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j := by
    simp_rw [hf, mul_pow]
    rw [Auxiliary214.volumeBiased_const_mul' _ _ _ (by finiteness), hvar']
    refine (mul_le_mul' le_rfl hvar).trans ?_
    rw [← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hj.le hac
  have hfmax (A : Finset Site) (_ : A.Nonempty) : f A ≤ ENNReal.ofReal (2 / G) :=
    (mul_le_mul' (ENNReal.ofReal_le_one.mpr ha₁) (ENNReal.ofReal_le_ofReal (hcenter A))).trans_eq
      (one_mul _)
  have hforce := hF 2 (by norm_num) f hshift hfmax hfv
  change Auxiliary415.pairNum L β (fun A H => Y A H * (finLift f A + loss A H)) /
    ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (Cpair 2 * j ^ q) at hforce
  let S := Auxiliary366.oneContact L β (fun _ A H _ _ => Y A H * ENNReal.ofReal (br A H))
  have hscaled : ENNReal.ofReal a * S ≤ ENNReal.ofReal (|Cpair 2| * j ^ q) := by
    unfold S
    rw [Auxiliary366.oneContact_base]
    change ENNReal.ofReal a * (Auxiliary415.pairNum L β (fun A H => Y A H * ENNReal.ofReal (br A H)) /
      ENNReal.ofReal (G * χ ^ 2)) ≤ _
    rw [← mul_div_assoc, ← Auxiliary415.pairNum_const_mul ENNReal.ofReal_ne_top]
    refine (ENNReal.div_le_div_right (Auxiliary415.pairNum_mono_on ?_) _).trans
      (hforce.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))))
    intro ω H _ _
    rw [hbrel, ← mul_left_comm, mul_add, ← hf]
    have hd : ENNReal.ofReal a * loss (cluster ω 0) H ≤ loss (cluster ω 0) H := by
      simpa only [one_mul] using mul_le_mul' (ENNReal.ofReal_le_one.mpr ha₁) (le_refl (loss (cluster ω 0) H))
    exact mul_le_mul' le_rfl (add_le_add le_rfl hd)
  have hforce' : S ≤ ENNReal.ofReal (A * lam ^ q) := by
    have hs : S ≤ ENNReal.ofReal (|Cpair 2| * j ^ q) / ENNReal.ofReal a := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm S]
      exact hscaled
    refine hs.trans ?_
    rw [← ENNReal.ofReal_div_of_pos ha]
    apply ENNReal.ofReal_le_ofReal
    have hjlam : j ≤ lam / c₀ := (le_div_iff₀ hc₀).mpr (by simpa [mul_comm] using hlo)
    have h := Real.rpow_le_rpow hj.le hjlam hq
    rw [Real.div_rpow hl.le hc₀.le, div_eq_mul_inv, ← Real.rpow_neg hc₀.le] at h
    calc
      _ = (a⁻¹ * |Cpair 2|) * j ^ q := by ring
      _ ≤ (a⁻¹ * |Cpair 2|) * (lam ^ q * c₀ ^ (-q)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by unfold A; nlinarith only [Real.rpow_nonneg hl.le q]
  let poly := fun (ω : Bond → Bool) (y y' v : Site) =>
    (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / n) ^ (r - 2)
  let B := Auxiliary366.contactBracket L β (fun ω A H y y' v => ENNReal.ofReal (poly ω y y' v * br A H))
  have hB : B ≤ ENNReal.ofReal (D * lam ^ (1 + Auxiliary2972.κ / 16)) := by
    let f (ω : Bond → Bool) (A H : Set Site) (x v : Site) :=
      ENNReal.ofReal ((1 + ((pivotalDist ω x v : ℝ) / n)) ^ (r - 2) * br A H)
    have hsplit : B ≤ (2 : ℝ≥0∞) ^ (r - 2) * 2 *
        Auxiliary366.oneContact L β (fun ω A H x v => Y A H * f ω A H x v) := by
      refine Auxiliary366.contact_reduce hg hχ _ (by simp) _ f ?_
      intro ω A H y y' v
      have h := Auxiliary532.ofReal_poly_le (P := br A H)
        (D := ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ))
        (D₁ := (pivotalDist ω y v : ℝ)) (D₂ := (pivotalDist ω y' v : ℝ)) (r - 2) hn.le
        (by push_cast; exact le_rfl) (by positivity) (by positivity) (by positivity)
      simpa only [f, poly, mul_comm, mul_left_comm, mul_assoc] using h
    have hcap := Auxiliary366.oneContact_cutoff hb hζ r hr n hn.le br false (Auxiliary2972.cap r lam)
      (ENNReal.ofReal 3) (ENNReal.ofReal G⁻¹) hbr
    simp only [Bool.false_eq_true, ite_false, mul_one] at hcap
    have htail := ht hL hb hβ hg₀ hBM hl hhi hvol hpiv
    have hc : Auxiliary2972.cap r lam ^ r = ENNReal.ofReal (lam ^ (-(Auxiliary2972.κ / 16))) := by
      unfold Auxiliary2972.cap
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hl.le]
      congr 2
      have hr₀ : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      field_simp
    refine (hsplit.trans (mul_le_mul' le_rfl (hcap.trans
      (add_le_add (mul_le_mul' le_rfl hforce') (mul_le_mul' le_rfl (by
        simpa only [Auxiliary2972.cap, ν, Real.rpow_two] using htail)))))).trans ?_
    have hpow : (2 : ℝ≥0∞) ^ (r-2) * 2 = ENNReal.ofReal (2 ^ (r-2) * 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [hc, hpow, ← ENNReal.ofReal_mul (by positivity : 0 ≤ lam ^ (-(Auxiliary2972.κ / 16))),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold D
    rw [mul_assoc (2 ^ (r-2) * 2 : ℝ) (A+3*T), add_mul A (3*T)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · rw [mul_left_comm, ← Real.rpow_add hl]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hl hhi (by norm_num [q,Auxiliary2972.κ])) hA.le
    · rw [← mul_assoc, ← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hl hhi (by norm_num [Auxiliary2972.κ])) (by positivity)
  apply Auxiliary2972.control_scale hl hu (C := D) le_rfl
  refine le_trans ?_ (mul_le_mul' le_rfl hB)
  let f (_ : Bond → Bool) (A H : Set Site) (_ _ : Site)
      (_ _ : Fin 2 → Site) := ENNReal.ofReal (br A H)
  have hs := two_seeded_cycle_switching_of_inputs
    (fun _ hL _ hβ₀ hb => switching_lemma hL hβ₀ hb)
    resolved_two_contact_mass_and_marginal (fun _ _ _ hc => pivotal_path_order hc)
    L hL β hb₀ hb r hr i hi f (fun _ _ _ _ _ _ => measurable_const) 0 0 le_rfl
    (Fin.pos_iff_ne_zero.mpr hi)
  dsimp only at hs
  simp only [f, Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hs
  have hSource := Auxiliary366.cycle_input_le hζ i none (fun A H => ENNReal.ofReal (br A H))
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, ENNReal.ofReal_one, div_one,
    mul_one] at hSource
  rw [Auxiliary155.mass_eq_rootBracket]
  have hterm (A : Auxiliary155.Tuple r) :
      Auxiliary155.residualTerm L β (markVector [0,i]) 1 0 A =
      Auxiliary155.markedWeight L (markVector [0,i]) A *
        ENNReal.ofReal (br (A 0) (otherClustersUnion A 0)) := by
    simp only [Auxiliary155.residualTerm, Auxiliary155.residualBound, br, c, finLift_coe]
  simp only [hterm, Auxiliary155.markedWeight]
  refine (ENNReal.div_le_div_right hSource _).trans ?_
  rw [hs]
  dsimp only [B]
  rw [Auxiliary366.contact_eq_arrows]
  refine mul_le_mul' le_rfl (ENNReal.div_le_div_right (Auxiliary532.rb_mono L β ?_) _)
  intro ω A
  refine tsum_le_tsum fun H => tsum_le_tsum fun v => tsum_le_tsum fun u =>
    tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
  rw [ENNReal.ofReal_mul (by unfold poly; positivity)]
  exact mul_le_mul' (Auxiliary366.count_choose_bound hr i hi ω (y 0) (y 1) u n hn) le_rfl

end Z6.Auxiliary2713.FixedRankSpatialCycleLawsOnHistory
