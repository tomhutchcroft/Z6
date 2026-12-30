module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Defs.Sec5
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.Intensity

/-!
# Earlier cluster attachment exception

The conditional theorem `Z6.earlier_cluster_attachment_exception_of_inputs` follows the paper: the
growth lower bound gives `F ≥ (h/4) Z low`, conditional Jensen with `A ⊆ later A` and the semigroup
mean identity bound the volume-biased moment of `F ^ j` by `χ(β)/χ(β_y)` times a volume moment of
the terminal law, and Markov's inequality handles the exceptional event.
-/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary297

theorem jensen_pow {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (g : α → ℝ≥0∞) (hg : Measurable g) (n : ℕ) (hn : 1 ≤ n) :
    (∫⁻ a, g a ∂μ) ^ n ≤ ∫⁻ a, g a ^ n ∂μ := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn'
  · simp
  have hp : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  have key := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := g) hp
  rw [eLpNorm_one_eq_lintegral_eNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; omega) (by simp)] at key
  simp only [eNorm_eq_self, ENNReal.toReal_natCast, ENNReal.rpow_natCast] at key
  have key2 := pow_le_pow_left' key n
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← ENNReal.rpow_natCast ((∫⁻ a, g a ^ n ∂μ) ^ (1 / (n : ℝ))) n, ← ENNReal.rpow_mul] at key2
  simpa [one_div, inv_mul_cancel₀ hn0] using key2
  all_goals exact hg.aestronglyMeasurable

theorem seed_measurable (A : Finset (Fin 6 → ℤ)) :
    Measurable fun q : (Bond → Bool) × (Bond → Bool) => seedConfig A q.1 q.2 := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold seedConfig
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply e).comp measurable_snd
  · exact (measurable_pi_apply e).comp measurable_fst

theorem later_measurable (A : Finset (Fin 6 → ℤ)) : Measurable (Auxiliary52.later A) := by
  classical
  apply Measurable.of_mem
  intro v
  simp only [Auxiliary52.later, Set.mem_iUnion, exists_prop]
  apply measurableSet_setOfPred.mp
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
    (Measurable.setOf ((measurable_set_mem v).comp
      ((Bridge.measurable_cluster a).comp (seed_measurable A))))

theorem subset_later (A : Finset (Fin 6 → ℤ)) (q : (Bond → Bool) × (Bond → Bool)) :
    (A : Set (Fin 6 → ℤ)) ⊆ Auxiliary52.later A q := by
  intro a ha
  simp only [Auxiliary52.later, Set.mem_iUnion]
  exact ⟨a, ha, Relation.ReflTransGen.refl⟩

theorem vb_mono {L : ℕ} {β : ℝ≥0} {F G : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A, F A ≤ G A) : volumeBiased L β F ≤ volumeBiased L β G := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => by gcongr; exact h _) _

theorem ratio_cancel {a b n : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) : a / b * (b / (a * n)) = n⁻¹ := by
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  calc a * b⁻¹ * (b * (a⁻¹ * n⁻¹)) = (a * a⁻¹) * (b * b⁻¹) * n⁻¹ := by ring
    _ = n⁻¹ := by rw [ENNReal.mul_inv_cancel ha0 hat, ENNReal.mul_inv_cancel hb0 hbt]; simp

/-- The Jensen step of the paper: the volume-biased mean of the `j`-th power of the conditional mean
of the later volume is at most `χ(β)/χ(β_y)` times the volume moment at the later
intensity. -/
theorem volumeBiased_F_pow_le (L : ℕ) {βy β : ℝ≥0} (hyb : βy ≤ β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hζ : 0 < zetaReal L β)
    (F : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hFdef : ∀ A, F A = ∫⁻ q, (((Auxiliary52.later A q).encard : ℝ≥0∞) /
      ENNReal.ofReal (zetaReal L β)) ^ m ∂Auxiliary52.seedLaw L βy β)
    (hFfin : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → F A < ⊤) :
    volumeBiased L βy (fun A => finLift F A ^ j) ≤
      susceptibility L β / susceptibility L βy *
        volumeBiased L β (fun C => ENNReal.ofReal (normalizedVolume L β C) ^ (m * j)) := by
  have hβy : (βy : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hyb) hβ
  have hζ'0 : ENNReal.ofReal (zetaReal L β) ≠ 0 := by simpa using hζ
  have hζ'top : ENNReal.ofReal (zetaReal L β) ≠ ⊤ := ENNReal.ofReal_ne_top
  let f : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun C => ENNReal.ofReal (normalizedVolume L β C) ^ (m * j)
  have hmassm : Measurable fun C : Set (Fin 6 → ℤ) => (C.encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp
      ((ENNReal.measurable_toReal.comp hmassm).div_const _)).pow_const _
  have hmean := Auxiliary52.pos_mean L hyb hβ f hf
  have hχy0 : susceptibility L βy ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L βy)).ne'
  have hχytop : susceptibility L βy ≠ ⊤ := (susceptibility_lt_top hβy).ne
  have hχ0 : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχtop : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have pt : ∀ A : Finset (Fin 6 → ℤ), F A ^ j ≤
      susceptibility L β / susceptibility L βy * Auxiliary52.posOp L βy β f A := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | hA
    · have h0 : F ∅ = 0 := by
        rw [hFdef]
        simp [Auxiliary52.later]
        omega
      rw [h0, zero_pow (by omega)]
      exact zero_le
    have hn0 : (A.card : ℝ≥0∞) ≠ 0 := by
      simpa using hA.card_pos.ne'
    have hntop : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hgm : Measurable fun q => (((Auxiliary52.later A q).encard : ℝ≥0∞) /
        ENNReal.ofReal (zetaReal L β)) ^ m :=
      ((hmassm.comp (later_measurable A)).div_const _).pow_const _
    have hae : ∀ᵐ q ∂Auxiliary52.seedLaw L βy β, ((Auxiliary52.later A q).encard : ℝ≥0∞) ≠ ⊤ := by
      have h1 := ae_lt_top hgm (by rw [← hFdef]; exact (hFfin A hA).ne)
      filter_upwards [h1] with q hq hq'
      rw [hq', ENNReal.top_div_of_ne_top hζ'top, ENNReal.top_pow (by omega)] at hq
      exact lt_irrefl _ hq
    have hI : (A.card : ℝ≥0∞) * F A ^ j ≤
        ∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) * f (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L βy β := by
      have hjen := jensen_pow (Auxiliary52.seedLaw L βy β) _ hgm j hj
      rw [← hFdef] at hjen
      calc (A.card : ℝ≥0∞) * F A ^ j
          ≤ (A.card : ℝ≥0∞) * ∫⁻ q, ((((Auxiliary52.later A q).encard : ℝ≥0∞) /
              ENNReal.ofReal (zetaReal L β)) ^ m) ^ j ∂Auxiliary52.seedLaw L βy β := by gcongr
        _ = ∫⁻ q, (A.card : ℝ≥0∞) * ((((Auxiliary52.later A q).encard : ℝ≥0∞) /
              ENNReal.ofReal (zetaReal L β)) ^ m) ^ j ∂Auxiliary52.seedLaw L βy β :=
            (lintegral_const_mul' _ _ hntop).symm
        _ ≤ _ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with q hq
          have hle : (A.card : ℝ≥0∞) ≤ ((Auxiliary52.later A q).encard : ℝ≥0∞) := by
            have h1 : ((A : Set (Fin 6 → ℤ)).encard) ≤ (Auxiliary52.later A q).encard :=
              Set.encard_le_encard (subset_later A q)
            have h2 : (A.card : ℝ≥0∞) = (((A : Set (Fin 6 → ℤ)).encard : ℕ∞) : ℝ≥0∞) := by
              rw [Set.encard_coe_eq_coe_finsetCard]; simp
            rw [h2]
            exact ENat.toENNReal_le.mpr h1
          have hfq : f (Auxiliary52.later A q) = (((Auxiliary52.later A q).encard : ℝ≥0∞) /
              ENNReal.ofReal (zetaReal L β)) ^ (m * j) := by
            simp only [f, normalizedVolume]
            rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal hq]
          rw [hfq, ← pow_mul]
          gcongr
    have halg : susceptibility L β / susceptibility L βy * Auxiliary52.posOp L βy β f A =
        (A.card : ℝ≥0∞)⁻¹ * ∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) * f (Auxiliary52.later A q)
          ∂Auxiliary52.seedLaw L βy β := by
      simp only [Auxiliary52.posOp]
      rw [← mul_assoc, ratio_cancel hχ0 hχtop hχy0 hχytop]
    rw [halg]
    calc F A ^ j = (A.card : ℝ≥0∞)⁻¹ * ((A.card : ℝ≥0∞) * F A ^ j) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hntop, one_mul]
      _ ≤ _ := by gcongr
  have hpt : ∀ K : Set (Fin 6 → ℤ), finLift F K ^ j ≤
      susceptibility L β / susceptibility L βy * finLift (Auxiliary52.posOp L βy β f) K := by
    intro K
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ : ∃ A : Finset (Fin 6 → ℤ), K = ↑A :=
        ⟨hK.toFinset, (Set.Finite.coe_toFinset hK).symm⟩
      rw [finLift_coe, finLift_coe]
      exact pt A
    · have hj0 : j ≠ 0 := by omega
      simp [finLift, hK, hj0]
  calc volumeBiased L βy (fun A => finLift F A ^ j)
      ≤ volumeBiased L βy (fun K => susceptibility L β / susceptibility L βy *
          finLift (Auxiliary52.posOp L βy β f) K) := vb_mono hpt
    _ = susceptibility L β / susceptibility L βy *
          volumeBiased L βy (finLift (Auxiliary52.posOp L βy β f)) :=
        volumeBiased_const_mul hβy _ _
    _ = _ := by rw [hmean]

theorem chiReal_zero (L : ℕ) : chiReal L 0 = 1 := by
  simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]

end Auxiliary297

set_option linter.unusedVariables false in
theorem earlier_cluster_attachment_exception_of_inputs
    (h_shell_seed_growth_lower_bound : ∀ (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1 / 10)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_ : 0 < c₀) (_ : c₀ ≤ 1) (_ : δ ≤ 1e-8),
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let h := lam ^ ε / Real.sqrt z
            let y := χ / (1 + h)
            ∀ βy : ℝ≥0, (βy : ℝ≥0∞) < criticalIntensity L → chiReal L βy = y →
              let Δ := (β : ℝ) - βy
              let low (A : Finset Site) := R A (fun C =>
                if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
              let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βy))
              let later (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) :=
                ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
              let F (A : Finset Site) := ∫⁻ q,
                (((later A q).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ m ∂seedLaw
              h / (2 * G * χ) ≤ Δ ∧ Δ ≤ 2 * h / (G * χ) ∧
              Δ * G * χ * ystar ≤ 2 * lam ^ (ε / 2) ∧
              ∀ A : Finset Site, A.Nonempty →
                F A < ⊤ ∧ ENNReal.ofReal (h / 4) * Z (A : Set Site) * low A ≤ F A)
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let h := lam ^ ε / Real.sqrt z
            let y := χ / (1 + h)
            ∀ βy : ℝ≥0, (βy : ℝ≥0∞) < criticalIntensity L → chiReal L βy = y →
              let Δ := (β : ℝ) - βy
              let low (A : Finset Site) := R A (fun C =>
                if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
              let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βy))
              let later (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) :=
                ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
              let F (A : Finset Site) := ∫⁻ q,
                (((later A q).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ m ∂seedLaw
              let exceptional := fun A : Set Site => ENNReal.ofReal z < Z A ∧
                ENNReal.ofReal (lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ))) < finLift low A
              volumeBiased L βy (fun A => finLift F A ^ j) ≤ ENNReal.ofReal (C * (1 + h)) ∧
              volumeBiased L βy (fun A => if exceptional A then 1 else 0) ≤
                ENNReal.ofReal (C * lam ^ ((j : ℝ) * ε - 1)) := by
  classical
  obtain ⟨L₁, hL₁⟩ := h_shell_seed_growth_lower_bound ε hε hε₁ δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨C₁, hC₁, L₂, hL₂⟩ :=
    h_stopped_normalized_volume_moments (2 * j + 1) δ M c₀ K K' hc₀ hc₀₁
  refine ⟨2 * 4 ^ j * C₁, by positivity, max (max L₁ L₂) 1, ?_⟩
  intro L hL T hT β hβ h1 h2 Site G χ ζ lam Y Z R m hm z hz1 hz2 ystar h y βy hβy hchi Δ low
    seedLaw later F exceptional
  have hLL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hΔ1, -, -, hF⟩ := hL₁ L hLL1 T hT β hβ h1 h2 m hm z hz1 hz2 βy hβy hchi
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχpos : 0 < χ := chiReal_pos hsub
  have hβpos : (0 : ℝ) < β := by
    rcases (β.coe_nonneg).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have h3 : flowTime L β = 0 := by
        rw [flowTime, ← h0, Auxiliary297.chiReal_zero]; simp
      have h4 := one_le_entryR hL1
      unfold entryS0 at h1
      nlinarith
  have hlam : 0 < lam := flowLambda_pos hL1 hβpos hsub
  have hlam1 : lam ≤ 1 := by
    by_contra hc
    replace hc := not_le.mp hc
    have h5 : lam ^ 2 ≤ lam⁻¹ := hz1.trans hz2
    have h6 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
    nlinarith
  have hzpos : 0 < z := lt_of_lt_of_le (by positivity) hz1
  have hG : 0 ≤ G := flowG_nonneg hsub
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.2 hzpos
  have ha : 0 < lam ^ ε := Real.rpow_pos_of_pos hlam ε
  have ha1 : lam ^ ε ≤ 1 := Real.rpow_le_one hlam.le hlam1 hε.le
  have hh0 : 0 ≤ h := div_nonneg ha.le hs.le
  have hyb : βy ≤ β := by
    have h5 : 0 ≤ h / (2 * G * χ) :=
      div_nonneg hh0 (mul_nonneg (mul_nonneg two_pos.le hG) hχpos.le)
    have h6 : (βy : ℝ) ≤ β := by
      linarith
    exact_mod_cast h6
  have hζpos : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal hsub)
  have hFdef : ∀ A, F A = ∫⁻ q, (((Auxiliary52.later A q).encard : ℝ≥0∞) /
      ENNReal.ofReal (zetaReal L β)) ^ m ∂Auxiliary52.seedLaw L βy β := fun A => rfl
  have hFfin : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → F A < ⊤ := fun A hA => (hF A hA).1
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hvb := Auxiliary297.volumeBiased_F_pow_le L hyb hβ hm1 hj hζpos F hFdef hFfin
  have hk : m * j + 1 ≤ 2 * j + 1 := by rcases hm with rfl | rfl <;> omega
  obtain ⟨-, hzC, hbias⟩ := hL₂ L hLL2 T hT β hβ h1 h2 (m * j + 1) (by omega) hk
  simp only [Nat.add_sub_cancel] at hbias
  have hypos : 0 < y := div_pos hχpos (by linarith)
  have hsuscβ : susceptibility L β = ENNReal.ofReal χ := by
    rw [show χ = (susceptibility L β).toReal from chiReal_coe L β,
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hsuscy : susceptibility L βy = ENNReal.ofReal y := by
    rw [← hchi, chiReal_coe L βy, ENNReal.ofReal_toReal (susceptibility_lt_top hβy).ne]
  have hc : susceptibility L β / susceptibility L βy = ENNReal.ofReal (1 + h) := by
    rw [hsuscβ, hsuscy, ← ENNReal.ofReal_div_of_pos hypos]
    congr 1
    simp only [y]
    field_simp
  have hpart1 : volumeBiased L βy (fun A => finLift F A ^ j) ≤ ENNReal.ofReal (C₁ * (1 + h)) := by
    refine hvb.trans ?_
    rw [hc, hbias, ← ENNReal.ofReal_mul (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    have h7 : (volumeMoment L β (m * j + 1)).toReal /
        (chiReal L β * zetaReal L β ^ (m * j + 1 - 1)) ≤ C₁ := hzC
    have h8 : (volumeMoment L β (m * j + 1)).toReal /
        (chiReal L β * zetaReal L β ^ (m * j)) ≤ C₁ := by simpa using h7
    calc _ ≤ (1 + h) * C₁ := mul_le_mul_of_nonneg_left h8 (by linarith)
      _ = C₁ * (1 + h) := mul_comm _ _
  have hexc : ∀ K : Set (Fin 6 → ℤ), (if exceptional K then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (4 * lam ^ ε) ^ j * finLift F K ^ j := by
    intro K
    by_cases hK : exceptional K
    swap
    · simp [hK]
    simp only [hK, ↓reduceIte]
    obtain ⟨hK1, hK2⟩ := hK
    have hfin : K.Finite := by
      by_contra hnf
      simp [finLift, hnf] at hK2
    obtain ⟨A, rfl⟩ : ∃ A : Finset (Fin 6 → ℤ), K = ↑A :=
      ⟨hfin.toFinset, (Set.Finite.coe_toFinset hfin).symm⟩
    rw [finLift_coe] at hK2 ⊢
    have hne : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with rfl | h'
      · simp [Z] at hK1
      · exact h'
    have hlow := (hF A hne).2
    have a1 := hK1.le
    have a2 := hK2.le
    have hneg : lam ^ (-ε) = (lam ^ ε)⁻¹ := Real.rpow_neg hlam.le ε
    have hneg2 : lam ^ (-2 * ε) = (lam ^ ε * lam ^ ε)⁻¹ := by
      rw [show -2 * ε = -(ε + ε) by ring, Real.rpow_neg hlam.le, Real.rpow_add hlam]
    have hzneg : z ^ (-(1 / 2 : ℝ)) = (Real.sqrt z)⁻¹ := by
      rw [Real.rpow_neg hzpos.le, Real.sqrt_eq_rpow]
    have hzz : z = Real.sqrt z * Real.sqrt z := (Real.mul_self_sqrt hzpos.le).symm
    have e1 : ENNReal.ofReal (lam ^ (-ε) / 4) ≤ F A := by
      calc ENNReal.ofReal (lam ^ (-ε) / 4)
          = ENNReal.ofReal (h / 4) * ENNReal.ofReal z *
              ENNReal.ofReal (lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [hneg, hneg2, hzneg]
            simp only [h]
            field_simp
            exact Real.sq_sqrt hzpos.le
        _ ≤ ENNReal.ofReal (h / 4) * Z (A : Set Site) * low A := by gcongr
        _ ≤ F A := hlow
    have e2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * lam ^ ε) * F A := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (4 * lam ^ ε) * ENNReal.ofReal (lam ^ (-ε) / 4) := by
            rw [← ENNReal.ofReal_mul (by positivity), hneg]
            have : 4 * lam ^ ε * ((lam ^ ε)⁻¹ / 4) = 1 := by field_simp
            rw [this, ENNReal.ofReal_one]
        _ ≤ _ := by gcongr
    calc (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (4 * lam ^ ε) * F A) ^ j := one_le_pow₀ e2
      _ = _ := mul_pow _ _ _
  have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have hCle : C₁ ≤ 2 * 4 ^ j * C₁ := by nlinarith
  refine ⟨hpart1.trans (ENNReal.ofReal_le_ofReal (by nlinarith)), ?_⟩
  have hsq : lam ≤ Real.sqrt z := by
    have := Real.sqrt_le_sqrt hz1
    rwa [Real.sqrt_sq hlam.le] at this
  have hh1 : 1 + h ≤ 2 / lam := by
    have h9 : h ≤ 1 / lam := by
      calc h = lam ^ ε / Real.sqrt z := rfl
        _ ≤ 1 / lam := by
          rw [div_le_div_iff₀ hs hlam]
          nlinarith
    have h10 : 1 ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    calc 1 + h ≤ 1 / lam + 1 / lam := by linarith
      _ = 2 / lam := by ring
  have hexp : lam ^ ((j : ℝ) * ε - 1) = (lam ^ ε) ^ j / lam := by
    rw [Real.rpow_sub_one hlam.ne', mul_comm (j : ℝ) ε, Real.rpow_mul_natCast hlam.le]
  calc volumeBiased L βy (fun A => if exceptional A then 1 else 0)
      ≤ volumeBiased L βy (fun K => ENNReal.ofReal (4 * lam ^ ε) ^ j * finLift F K ^ j) :=
        Auxiliary297.vb_mono hexc
    _ = ENNReal.ofReal (4 * lam ^ ε) ^ j * volumeBiased L βy (fun K => finLift F K ^ j) :=
        volumeBiased_const_mul hβy _ _
    _ ≤ ENNReal.ofReal (4 * lam ^ ε) ^ j * ENNReal.ofReal (C₁ * (1 + h)) := by gcongr
    _ = ENNReal.ofReal ((4 * lam ^ ε) ^ j * (C₁ * (1 + h))) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hexp]
        calc (4 * lam ^ ε) ^ j * (C₁ * (1 + h))
            = 4 ^ j * (lam ^ ε) ^ j * (C₁ * (1 + h)) := by rw [mul_pow]
          _ ≤ 4 ^ j * (lam ^ ε) ^ j * (C₁ * (2 / lam)) := by gcongr
          _ = 2 * 4 ^ j * C₁ * ((lam ^ ε) ^ j / lam) := by ring

end Z6
