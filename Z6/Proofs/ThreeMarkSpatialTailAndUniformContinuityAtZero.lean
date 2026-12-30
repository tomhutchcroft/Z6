module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux2

/-! # Three-mark spatial tail and uniform continuity at zero -/

public section

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6

namespace Auxiliary853

/-- The uniform continuity estimate at zero, given a bound on the fourth biased moment. -/
theorem uniform_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {C : ℝ} (hC : 0 < C)
    (hb4 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal C) {R ρ : ℝ} (hR : 0 < R) (h : Fin 3 → UnitAddTorus (Fin 6))
    (hh : ∀ i, ∃ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ ρ ∧
      h i = F19.rescaledTorusFrequency (corrLength L β) w) (hsum : ∑ i, h i = 0) :
    ‖markedTransform L β h hsum - 1‖ ≤
      4 * C ^ (1 / 2 : ℝ) / R + 2 * R * ρ * C ^ (1 / 2 : ℝ) := by
  have hρ : 0 ≤ ρ := by
    obtain ⟨w, hw, -⟩ := hh 1
    exact (norm_nonneg w).trans hw
  have hM : 0 < C ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hC _
  have hRpos : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  have hsq : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (C ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num)]
    exact ENNReal.rpow_le_rpow hb4 (by norm_num)
  have htail := spatial_tail hβ hξ hR
  dsimp only at htail
  obtain ⟨-, -, -, h2q, h3⟩ := htail
  set q := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
    finLift (fun F => ((F.filter fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖).card :
      ℝ≥0∞) / (F.card : ℝ≥0∞)) A) with hq
  have hq' : q ≤ ENNReal.ofReal (C ^ (1 / 2 : ℝ)) / ENNReal.ofReal R := by
    have h2 := h2q.trans h3
    rw [mul_div_assoc] at h2
    have h2' := (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1 h2
    exact h2'.trans (by gcongr)
  have hdev := volumeBiased_devBound_le hβ
    (fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖)
    (c := ENNReal.ofReal (2 * R * ρ)) ENNReal.ofReal_ne_top
  have hT : volumeBiased L β (devBound L β (fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖)
      (ENNReal.ofReal (2 * R * ρ))) ≤
      ENNReal.ofReal (4 * C ^ (1 / 2 : ℝ) / R + 2 * R * ρ * C ^ (1 / 2 : ℝ)) := by
    refine hdev.trans ?_
    calc 4 * q + ENNReal.ofReal (2 * R * ρ) * volumeBiased L β
          (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ^ (1 / 2 : ℝ)
        ≤ 4 * (ENNReal.ofReal (C ^ (1 / 2 : ℝ)) / ENNReal.ofReal R) +
            ENNReal.ofReal (2 * R * ρ) * ENNReal.ofReal (C ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_div_of_pos hR, ← ENNReal.ofReal_mul (by positivity),
            show 4 * C ^ (1 / 2 : ℝ) / R = 4 * (C ^ (1 / 2 : ℝ) / R) by ring,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_ofNat]
  have hfin := hT.trans_lt ENNReal.ofReal_lt_top
  have key := norm_vbc_sub_one_le hβ
    (finLift (markedClusterTest L β (fun i : Fin (1 + 1) => h i.succ) Finset.univ
      Finset.univ_nonempty)) (measurable_finLift' _)
    (three_test_norm_le hβ hξ h hh) _ hfin (three_test_sub_le hβ hξ hR h hh)
  refine (le_of_eq_of_le ?_ key).trans ?_
  · rfl
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hT

/-- For a large flow time the intensity is positive, hence the correlation length is. -/
theorem corrLength_pos_of_flowTime {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : 1 ≤ flowTime L β) : 0 < corrLength L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have h0 : 0 < (β : ℝ) := by
    by_contra! h
    have hz : (β : ℝ) = 0 := le_antisymm h β.coe_nonneg
    have ht : flowTime L 0 = 0 := by
      simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
        PercLib.Percolation.Bond.chi_intensity_zero]
    have := hs
    rw [hz, ht] at this
    exact absurd this (by norm_num)
  have hS := flowS_pos hL h0 hβ'
  have hχ := chiReal_pos hβ'
  have : 0 < xiSqReal L β := by
    unfold flowS at hS
    exact (div_pos_iff_of_pos_right hχ).1 hS
  exact Real.sqrt_pos.2 this

/-- Rescaling the frequencies is additive. -/
theorem sum_rescaled {ξ : ℝ} (w : Fin 3 → EuclideanSpace ℝ (Fin 6)) (hw : ∑ i, w i = 0) :
    ∑ i, F19.rescaledTorusFrequency ξ (w i) = 0 := by
  funext j
  have hj : ∑ i, w i j = 0 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 6) => (v : Fin 6 → ℝ)) hw) j
    simpa [Finset.sum_apply] using this
  simp only [F19.rescaledTorusFrequency, Finset.sum_apply, Pi.zero_apply]
  rw [← QuotientAddGroup.mk_sum, ← Finset.sum_div, hj]
  simp

/-- The fourth biased moment of the normalized volume, in `ℝ≥0∞` and in `ℝ`. -/
theorem volumeBiased_sq_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) =
      ENNReal.ofReal (volumeBiasedReal L β (fun A => normalizedVolume L β A ^ 2)) := by
  have hζ := zetaReal_pos' hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hint : Integrable (fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      normalizedVolume L β (cluster ω 0) ^ 2) (percolationMeasure L β) := by
    have h := (integrable_toReal_of_lintegral_ne_top
      (μ := percolationMeasure L β)
      (f := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ^ 3)
      (measurable_encard_cluster.pow_const 3).aemeasurable
      (lintegral_encard_pow_lt_top hβ 3).ne).div_const (zetaReal L β ^ 2)
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_pow, normalizedVolume]
    field_simp
  rw [volumeBiasedReal, ENNReal.ofReal_div_of_pos hχ,
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω => by
      have : 0 ≤ normalizedVolume L β (cluster ω 0) := div_nonneg ENNReal.toReal_nonneg hζ.le
      positivity), chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne, volumeBiased]
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  have : 0 ≤ normalizedVolume L β (cluster ω 0) := div_nonneg ENNReal.toReal_nonneg hζ.le
  simp only
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h,
    ENNReal.ofReal_pow this]

end Auxiliary853

/-- Conditional on the bounded zero-frequency transforms (used for the fourth biased moment bound and
the normalization at order three). -/
theorem three_mark_spatial_tail_and_uniform_continuity_at_zero_of_inputs
    (h_zero_frequency_transforms_bounded_by_damped_recursion :
      ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let b := fun (n : ℕ) (c : ℝ) =>
        (markedTransform L c.toNNReal (n := n) 0 (by simp)).re
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        markedTransform L β (n := 0) 0 (by simp) = 1 ∧
        markedTransform L β (n := 1) 0 (by simp) = 1) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          DifferentiableWithinAt ℝ (b n) (Set.Ici 0) (β : ℝ) ∧
          |(n : ℝ) * vRate L β| < ε ∧
          |timeDeriv L (b n) β + ((n : ℝ) - 1 + (n : ℝ) * vRate L β) * b n β -
            ∑ I ∈ parts, b (I.card - 1) β * b (Iᶜ.card - 1) β| < ε) ∧
      ∀ n : ℕ, ∃ t₀ : ℝ, ∃ C > (0 : ℝ), ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        ‖markedTransform L β (n := n) 0 (by simp)‖ ≤ C) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ t₀ : ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        ∀ R > (0 : ℝ),
          let outside := fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖
          let p := (∫⁻ ω, finLift (fun A =>
                ((A.product A).filter (fun xy => outside xy.1 ∨ outside xy.2)).card) (cluster ω 0)
              ∂percolationMeasure L β) / (susceptibility L β * ENNReal.ofReal (zetaReal L β))
          let q := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
            finLift (fun F => ((F.filter outside).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A)
          let b₄ := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2)
          let τ := (∑' x, if outside x then twoPoint L β x else 0) / susceptibility L β
          b₄ < ⊤ ∧ τ < ⊤ ∧ p ≤ 2 * q ∧
          2 * q ≤ 2 * b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) ∧
          2 * b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) ≤
            2 * b₄ ^ (1 / 2 : ℝ) / ENNReal.ofReal R) ∧
      ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β → ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)),
          (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ ρ) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0, 0 < corrLength L β ∧ ‖markedTransform L β h hh - 1‖ < ε := by
  obtain ⟨L₁, hL₁⟩ := h_zero_frequency_transforms_bounded_by_damped_recursion
  refine ⟨max L₁ 1, fun L hL => ?_⟩
  have hLge : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hin := hL₁ L hLge
  dsimp only at hin
  obtain ⟨-, -, h3⟩ := hin
  obtain ⟨t₁, C, hC, hbd⟩ := h3 2
  refine ⟨max t₁ 1, ?_, ?_⟩
  · intro β hβ ht R hR
    exact Auxiliary853.spatial_tail hβ
      (Auxiliary853.corrLength_pos_of_flowTime hL1 hβ (le_trans (le_max_right _ _) ht)) hR
  · intro ε hε
    have hM : 0 < C ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hC _
    set M := C ^ (1 / 2 : ℝ) with hMdef
    have hR : 0 < 8 * M / ε := by positivity
    refine ⟨ε / (8 * (8 * M / ε) * M), by positivity, ?_⟩
    intro β hβ ht w hsum hw h
    have hξ := Auxiliary853.corrLength_pos_of_flowTime hL1 hβ (le_trans (le_max_right _ _) ht)
    have hsum' : ∑ i, h i = 0 := Auxiliary853.sum_rescaled w hsum
    refine ⟨hsum', hξ, ?_⟩
    have hb4 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
        ENNReal.ofReal C := by
      rw [Auxiliary853.volumeBiased_sq_eq hβ]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := hbd β hβ (le_trans (le_max_left _ _) ht)
      have h0 : markedTransform L β (n := 2) 0 (by simp) =
          markedTransform L β (fun _ : Fin (2 + 2) => 0) (by simp) := rfl
      rw [h0, markedTransform_zero hβ 2, Complex.norm_real, Real.norm_eq_abs] at h2
      exact (le_abs_self _).trans h2
    have hu := Auxiliary853.uniform_bound hβ hξ hC hb4 (R := 8 * M / ε)
      (ρ := ε / (8 * (8 * M / ε) * M)) hR h (fun i => ⟨w i, hw i, rfl⟩) hsum'
    have e1 : 4 * M / (8 * M / ε) = ε / 2 := by field_simp; ring
    have e2 : 2 * (8 * M / ε) * (ε / (8 * (8 * M / ε) * M)) * M = ε / 4 := by
      field_simp; ring
    rw [e1, e2] at hu
    linarith

end Z6
