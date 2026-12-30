module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux

/-! # Three-mark spatial tail: helper layer 2 -/

public section

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6
namespace Auxiliary853

/-- A function of a finite cluster is measurable on sets of sites. -/
theorem measurable_finLift' {R : Type*} [Zero R] [MeasurableSpace R]
    (F : Finset (Fin 6 → ℤ) → R) : Measurable (finLift F) := by
  apply (measurable_const (a := (0 : R))).measurable_of_countable_ne
  refine Set.Countable.ofPred_finite.mono fun s hs => ?_
  by_contra hn
  exact hs (by simp [finLift, show ¬ s.Finite from hn])

theorem measurable_normalizedVolume (L : ℕ) (β : ℝ≥0) :
    Measurable (normalizedVolume L β) :=
  Bridge.measurable_coe_encard.ennreal_toReal.div_const _

theorem measurable_toReal_encard_cluster :
    Measurable fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞).toReal :=
  measurable_encard_cluster.ennreal_toReal

theorem integrable_encard_sq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 2)
      (percolationMeasure L β) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (μ := percolationMeasure L β)
    (f := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ^ 2)
    (measurable_encard_cluster.pow_const 2).aemeasurable
    (lintegral_encard_pow_lt_top hβ 2).ne
  simpa only [ENNReal.toReal_pow] using h

/-- A bounded-by-volume test against the cluster size is integrable. -/
theorem integrable_card_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Set (Fin 6 → ℤ) → ℂ) (hG : Measurable G)
    (hb : ∀ A, ‖G A‖ ≤ normalizedVolume L β A) :
    Integrable (fun ω : Bond → Bool =>
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * G (cluster ω 0)) (percolationMeasure L β) := by
  refine Integrable.mono' ((integrable_encard_sq hβ).div_const (zetaReal L β)) ?_ ?_
  · exact ((Complex.measurable_ofReal.comp measurable_toReal_encard_cluster).mul
      (hG.comp (Bridge.measurable_cluster 0))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc _ ≤ ((cluster ω 0).encard : ℝ≥0∞).toReal * normalizedVolume L β (cluster ω 0) :=
          mul_le_mul_of_nonneg_left (hb _) ENNReal.toReal_nonneg
      _ = _ := by rw [normalizedVolume]; ring

/-- Comparison of a complex volume-biased test with `1 = Ê Z`, by a nonnegative majorant. -/
theorem norm_vbc_sub_one_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Set (Fin 6 → ℤ) → ℂ) (hG : Measurable G)
    (hb : ∀ A, ‖G A‖ ≤ normalizedVolume L β A) (B : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hB : volumeBiased L β B < ⊤)
    (hGB : ∀ A, ENNReal.ofReal ‖G A - (normalizedVolume L β A : ℂ)‖ ≤ B A) :
    ‖volumeBiasedComplex L β (fun _ => G) - 1‖ ≤ (volumeBiased L β B).toReal := by
  have hζ := zetaReal_pos' hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hχt := (susceptibility_lt_top hβ).ne
  have hχ0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have h1 : volumeBiasedComplex L β (fun _ A => (normalizedVolume L β A : ℂ)) = 1 := by
    rw [volumeBiasedComplex_ofReal, volumeBiasedReal_normalizedVolume hβ]
    simp
  have hZ : ∀ A, 0 ≤ normalizedVolume L β A := fun A =>
    div_nonneg ENNReal.toReal_nonneg hζ.le
  have hint1 := integrable_card_mul hβ G hG hb
  have hint2 := integrable_card_mul hβ (fun A => (normalizedVolume L β A : ℂ))
    (Complex.measurable_ofReal.comp (measurable_normalizedVolume L β))
    (fun A => by rw [Complex.norm_real, Real.norm_of_nonneg (hZ A)])
  set D : (Bond → Bool) → ℂ := fun ω =>
    (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (G (cluster ω 0) - (normalizedVolume L β (cluster ω 0) : ℂ)) with hD
  have hsub : volumeBiasedComplex L β (fun _ => G) - 1 =
      (∫ ω, D ω ∂percolationMeasure L β) / (chiReal L β : ℂ) := by
    rw [← h1, volumeBiasedComplex, volumeBiasedComplex, ← sub_div]
    congr 1
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hD, mul_sub]
  have hDm : Measurable D := by
    refine (Complex.measurable_ofReal.comp measurable_toReal_encard_cluster).mul ?_
    exact (hG.comp (Bridge.measurable_cluster 0)).sub
      (Complex.measurable_ofReal.comp ((measurable_normalizedVolume L β).comp
        (Bridge.measurable_cluster 0)))
  have hlint : ∫ ω, ‖D ω‖ ∂percolationMeasure L β =
      (∫⁻ ω, ENNReal.ofReal ‖D ω‖ ∂percolationMeasure L β).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hDm.norm.aestronglyMeasurable
  have hle : ∫⁻ ω, ENNReal.ofReal ‖D ω‖ ∂percolationMeasure L β ≤
      volumeBiased L β B * susceptibility L β := by
    rw [volumeBiased, ENNReal.div_mul_cancel hχ0 hχt]
    refine lintegral_mono_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
    simp only [hD, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h]
    exact mul_le_mul_right (hGB _) _
  have hfin : volumeBiased L β B * susceptibility L β ≠ ⊤ :=
    ENNReal.mul_ne_top hB.ne hχt
  rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg hχ.le, div_le_iff₀ hχ]
  calc ‖∫ ω, D ω ∂percolationMeasure L β‖ ≤ ∫ ω, ‖D ω‖ ∂percolationMeasure L β :=
        norm_integral_le_integral_norm _
    _ = (∫⁻ ω, ENNReal.ofReal ‖D ω‖ ∂percolationMeasure L β).toReal := hlint
    _ ≤ (volumeBiased L β B * susceptibility L β).toReal := ENNReal.toReal_mono hfin hle
    _ = (volumeBiased L β B).toReal * chiReal L β := by rw [ENNReal.toReal_mul, chiReal_coe]

/-- Phase of a rescaled frequency. -/
private theorem phase_rescaled {ξ : ℝ} (hξ : 0 < ξ)
    (w : EuclideanSpace ℝ (Fin 6)) (x : Fin 6 → ℤ) :
    mFourier x (F19.rescaledTorusFrequency ξ w) =
      Complex.exp (↑(inner ℝ (ξ⁻¹ • latticeEuclid x) w) * Complex.I) := by
  simp only [mFourier, F19.rescaledTorusFrequency, ContinuousMap.coe_mk,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEuclid, PiLp.smul_apply, smul_eq_mul]
  push_cast
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  field_simp

/-- A single phase has modulus one. -/
theorem norm_mFourier_rescaled {ξ : ℝ} (hξ : 0 < ξ) (w : EuclideanSpace ℝ (Fin 6))
    (x : Fin 6 → ℤ) : ‖mFourier x (F19.rescaledTorusFrequency ξ w)‖ = 1 := by
  rw [phase_rescaled hξ]
  exact Complex.norm_exp_ofReal_mul_I _

/-- A single phase is close to one inside the ball, and at distance at most two outside. -/
theorem norm_phase_sub_one_le {ξ : ℝ} (hξ : 0 < ξ) {R ρ : ℝ} (hR : 0 ≤ R)
    (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ ρ) (x : Fin 6 → ℤ) :
    ‖mFourier x (F19.rescaledTorusFrequency ξ w) - 1‖ ≤
      if R * ξ < ‖latticeEuclid x‖ then 2 else R * ρ := by
  rw [phase_rescaled hξ]
  split_ifs with h
  · calc _ ≤ ‖Complex.exp (↑(inner ℝ (ξ⁻¹ • latticeEuclid x) w) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I]; norm_num
  · rw [mul_comm]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs]
    calc |inner ℝ (ξ⁻¹ • latticeEuclid x) w| ≤ ‖ξ⁻¹ • latticeEuclid x‖ * ‖w‖ :=
          abs_real_inner_le_norm _ _
      _ = ξ⁻¹ * ‖latticeEuclid x‖ * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hξ.le)]
      _ ≤ ξ⁻¹ * (R * ξ) * ρ := by
          have h' : ‖latticeEuclid x‖ ≤ R * ξ := not_lt.1 h
          gcongr
      _ = R * ρ := by field_simp

theorem fourierMark_coe (θ : UnitAddTorus (Fin 6)) (A : Finset (Fin 6 → ℤ)) :
    fourierMark θ (A : Set (Fin 6 → ℤ)) = (A.card : ℂ)⁻¹ * ∑ x ∈ A, mFourier x θ := by
  rw [fourierMark, Finset.tsum_subtype' A (fun x => mFourier x θ),
    Set.encard_coe_eq_coe_finsetCard]
  simp

theorem norm_fourierMark_le_one {ξ : ℝ} (hξ : 0 < ξ) (w : EuclideanSpace ℝ (Fin 6))
    (A : Finset (Fin 6 → ℤ)) :
    ‖fourierMark (F19.rescaledTorusFrequency ξ w) (A : Set (Fin 6 → ℤ))‖ ≤ 1 := by
  rw [fourierMark_coe]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
    calc _ ≤ ∑ x ∈ A, ‖mFourier x (F19.rescaledTorusFrequency ξ w)‖ := norm_sum_le _ _
      _ = A.card := by simp [norm_mFourier_rescaled hξ]
      _ = _ := by simp

theorem norm_fourierMark_sub_one_le {ξ : ℝ} (hξ : 0 < ξ) {R ρ : ℝ} (hR : 0 ≤ R)
    (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ ρ) (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    ‖fourierMark (F19.rescaledTorusFrequency ξ w) (A : Set (Fin 6 → ℤ)) - 1‖ ≤
      2 * (((A.filter fun x => R * ξ < ‖latticeEuclid x‖).card : ℝ) / (A.card : ℝ)) + R * ρ := by
  classical
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hnc : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have h1 : fourierMark (F19.rescaledTorusFrequency ξ w) (A : Set (Fin 6 → ℤ)) - 1 =
      (A.card : ℂ)⁻¹ * ∑ x ∈ A, (mFourier x (F19.rescaledTorusFrequency ξ w) - 1) := by
    rw [fourierMark_coe, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub]
    rw [inv_mul_cancel₀ hnc]
  rw [h1, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ hn]
  calc ‖∑ x ∈ A, (mFourier x (F19.rescaledTorusFrequency ξ w) - 1)‖
      ≤ ∑ x ∈ A, ‖mFourier x (F19.rescaledTorusFrequency ξ w) - 1‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ A, (2 * (if R * ξ < ‖latticeEuclid x‖ then (1 : ℝ) else 0) + R * ρ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine (norm_phase_sub_one_le hξ hR w hw x).trans ?_
        split_ifs with h
        · have : (0 : ℝ) ≤ R * ρ := by
            have := norm_nonneg w
            exact mul_nonneg hR (this.trans hw)
          linarith
        · simp
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp

theorem markedClusterTest_three (L : ℕ) (β : ℝ≥0) (h : Fin 3 → UnitAddTorus (Fin 6))
    (F : Finset (Fin 6 → ℤ)) :
    markedClusterTest L β (fun i : Fin (1 + 1) => h i.succ) Finset.univ Finset.univ_nonempty F =
      (normalizedVolume L β (F : Set (Fin 6 → ℤ)) : ℂ) *
        (fourierMark (h 1) (F : Set (Fin 6 → ℤ)) * fourierMark (h 2) (F : Set (Fin 6 → ℤ))) := by
  simp only [markedClusterTest, Finset.card_univ, Fintype.card_fin]
  rw [Fin.prod_univ_succ]
  simp

theorem normalizedVolume_empty (L : ℕ) (β : ℝ≥0) :
    normalizedVolume L β (∅ : Set (Fin 6 → ℤ)) = 0 := by
  simp [normalizedVolume]

theorem normalizedVolume_infinite (L : ℕ) (β : ℝ≥0) {A : Set (Fin 6 → ℤ)} (hA : ¬ A.Finite) :
    normalizedVolume L β A = 0 := by
  simp [normalizedVolume, Set.Infinite.encard_eq hA]

/-- The majorant of the deviation of the three-mark test from the normalized volume. -/
noncomputable def devBound (L : ℕ) (β : ℝ≥0) (out : (Fin 6 → ℤ) → Prop) [DecidablePred out]
    (c : ℝ≥0∞) (A : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  4 * (ENNReal.ofReal (normalizedVolume L β A) *
    finLift (fun F : Finset (Fin 6 → ℤ) => ((F.filter out).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A) +
    c * ENNReal.ofReal (normalizedVolume L β A)

theorem three_test_norm_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {ρ : ℝ} (h : Fin 3 → UnitAddTorus (Fin 6))
    (hh : ∀ i, ∃ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ ρ ∧
      h i = F19.rescaledTorusFrequency (corrLength L β) w) (A : Set (Fin 6 → ℤ)) :
    ‖finLift (markedClusterTest L β (fun i : Fin (1 + 1) => h i.succ) Finset.univ
      Finset.univ_nonempty) A‖ ≤ normalizedVolume L β A := by
  have hζ := zetaReal_pos' hβ
  by_cases hA : A.Finite
  · obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 6 → ℤ), A = ↑F := ⟨hA.toFinset, by simp⟩
    have hZ : 0 ≤ normalizedVolume L β (F : Set (Fin 6 → ℤ)) :=
      div_nonneg ENNReal.toReal_nonneg hζ.le
    rw [finLift_coe, markedClusterTest_three, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hZ]
    obtain ⟨w1, -, h1⟩ := hh 1
    obtain ⟨w2, -, h2⟩ := hh 2
    have e1 := norm_fourierMark_le_one hξ w1 F
    have e2 := norm_fourierMark_le_one hξ w2 F
    rw [h1, h2, norm_mul]
    calc _ ≤ normalizedVolume L β (F : Set (Fin 6 → ℤ)) * (1 * 1) := by gcongr
      _ = _ := by ring
  · have : finLift (markedClusterTest L β (fun i : Fin (1 + 1) => h i.succ) Finset.univ
        Finset.univ_nonempty) A = 0 := by simp [finLift, hA]
    rw [this, normalizedVolume_infinite L β hA]
    simp

theorem three_test_sub_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {R ρ : ℝ} (hR : 0 < R) (h : Fin 3 → UnitAddTorus (Fin 6))
    (hh : ∀ i, ∃ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ ρ ∧
      h i = F19.rescaledTorusFrequency (corrLength L β) w) (A : Set (Fin 6 → ℤ)) :
    ENNReal.ofReal ‖finLift (markedClusterTest L β (fun i : Fin (1 + 1) => h i.succ)
        Finset.univ Finset.univ_nonempty) A - (normalizedVolume L β A : ℂ)‖ ≤
      devBound L β (fun x => R * corrLength L β < ‖latticeEuclid x‖)
        (ENNReal.ofReal (2 * R * ρ)) A := by
  have hζ := zetaReal_pos' hβ
  by_cases hA : A.Finite
  · obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 6 → ℤ), A = ↑F := ⟨hA.toFinset, by simp⟩
    rcases F.eq_empty_or_nonempty with rfl | hF
    · rw [finLift_coe, markedClusterTest_three, Finset.coe_empty, normalizedVolume_empty]
      simp
    have hρ : 0 ≤ ρ := by
      obtain ⟨w, hw, -⟩ := hh 1
      exact (norm_nonneg w).trans hw
    have hn : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
    have hZ : 0 ≤ normalizedVolume L β (F : Set (Fin 6 → ℤ)) :=
      div_nonneg ENNReal.toReal_nonneg hζ.le
    obtain ⟨w1, hw1, h1⟩ := hh 1
    obtain ⟨w2, hw2, h2⟩ := hh 2
    set g : ℝ := ((F.filter fun x => R * corrLength L β < ‖latticeEuclid x‖).card : ℝ) /
      (F.card : ℝ) with hg
    have hg0 : 0 ≤ g := by positivity
    have e1 := norm_fourierMark_le_one hξ w1 F
    have e2 := norm_fourierMark_le_one hξ w2 F
    have d1 := norm_fourierMark_sub_one_le hξ hR.le w1 hw1 F hF
    have d2 := norm_fourierMark_sub_one_le hξ hR.le w2 hw2 F hF
    have hreal : ‖finLift (markedClusterTest L β (fun i : Fin (1 + 1) => h i.succ)
        Finset.univ Finset.univ_nonempty) (F : Set (Fin 6 → ℤ)) -
          (normalizedVolume L β (F : Set (Fin 6 → ℤ)) : ℂ)‖ ≤
        normalizedVolume L β (F : Set (Fin 6 → ℤ)) * (4 * g + 2 * R * ρ) := by
      rw [finLift_coe, markedClusterTest_three, h1, h2]
      set m1 := fourierMark (F19.rescaledTorusFrequency (corrLength L β) w1) (F : Set (Fin 6 → ℤ))
      set m2 := fourierMark (F19.rescaledTorusFrequency (corrLength L β) w2) (F : Set (Fin 6 → ℤ))
      have : (normalizedVolume L β (F : Set (Fin 6 → ℤ)) : ℂ) * (m1 * m2) -
          (normalizedVolume L β (F : Set (Fin 6 → ℤ)) : ℂ) =
          (normalizedVolume L β (F : Set (Fin 6 → ℤ)) : ℂ) * (m1 * (m2 - 1) + (m1 - 1)) := by
        ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ]
      refine mul_le_mul_of_nonneg_left ?_ hZ
      calc ‖m1 * (m2 - 1) + (m1 - 1)‖ ≤ ‖m1 * (m2 - 1)‖ + ‖m1 - 1‖ := norm_add_le _ _
        _ ≤ ‖m2 - 1‖ + ‖m1 - 1‖ := by
            rw [norm_mul]
            have := norm_nonneg (m2 - 1)
            nlinarith
        _ ≤ _ := by linarith
    have hgE : ENNReal.ofReal g =
        ((F.filter fun x => R * corrLength L β < ‖latticeEuclid x‖).card : ℝ≥0∞) /
          (F.card : ℝ≥0∞) := by
      rw [hg, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have h4 : ENNReal.ofReal (4 * g + 2 * R * ρ) =
        4 * ENNReal.ofReal g + ENNReal.ofReal (2 * R * ρ) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num)]
      norm_num
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_mul hZ, h4, hgE, devBound, finLift_coe]
    exact le_of_eq (by ring)
  · have : finLift (markedClusterTest L β (fun i : Fin (1 + 1) => h i.succ) Finset.univ
        Finset.univ_nonempty) A = 0 := by simp [finLift, hA]
    rw [this, normalizedVolume_infinite L β hA]
    simp

theorem volumeBiased_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun _ => 1) = 1 := by
  rw [volumeBiased]
  simp only [mul_one]
  exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    (susceptibility_lt_top hβ).ne

theorem volumeBiased_devBound_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (out : (Fin 6 → ℤ) → Prop) [DecidablePred out] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    volumeBiased L β (devBound L β out c) ≤
      4 * volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
        finLift (fun F => ((F.filter out).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A) +
      c * volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ^ (1 / 2 : ℝ) := by
  have hac : ∀ F : Set (Fin 6 → ℤ) → ℝ≥0∞, AEMeasurable (fun ω => F (cluster ω 0))
      ((susceptibility L β)⁻¹ • (percolationMeasure L β).withDensity fun ω =>
        ((cluster ω 0).encard : ℝ≥0∞)) := fun F =>
    (aemeasurable_comp_cluster' hβ F).mono_ac
      (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _))
  have hZ : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)) ≤
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ^ (1 / 2 : ℝ) := by
    have h := volumeBiased_mul_le hβ (fun A => ENNReal.ofReal (normalizedVolume L β A))
      (fun _ => 1)
    simp only [mul_one, one_pow, volumeBiased_one hβ, ENNReal.one_rpow] at h
    exact h
  have hsum : volumeBiased L β (devBound L β out c) =
      4 * volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
        finLift (fun F => ((F.filter out).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A) +
      c * volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)) := by
    simp only [volumeBiased_eq_lintegral hβ, devBound]
    have h1 := (hac (fun A => ENNReal.ofReal (normalizedVolume L β A) *
      finLift (fun F => ((F.filter out).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A)).const_mul 4
    rw [lintegral_add_left' h1, lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ hc]
  rw [hsum]
  gcongr

end Auxiliary853
end Z6
