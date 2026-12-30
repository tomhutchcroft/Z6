module

public import Mathlib
public import Z6.Defs.Sec3
import Z6.Bridge.Critical
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.TreeGraphBounds

/-!
# The second-derivative identity for the seed transform

The finite interaction range bounds the joining probabilities of a fixed seed by a finite sum of
shifted two-point functions. This gives the radial second moment needed to differentiate its
directional transforms and sum at zero.
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary93

private abbrev Site := Fin 6 → ℤ
private abbrev Space := EuclideanSpace ℝ (Fin 6)

private lemma shifted_moment_lt_top {L : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hm : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L t z))
    (u b : Site) :
    (∑' v : Site, ENNReal.ofReal (‖latticeEuclid (v - u)‖ ^ 2) * twoPoint L t (v - b)) < ⊤ := by
  have hx : (∑' z : Site, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L t z) < ⊤ := by
    have hχ := chiReal_pos (L := L) (β := (t : ℝ)) (by rwa [ENNReal.ofReal_coe_nnreal])
    have hs : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * (twoPoint L t z).toReal) := by
      convert hm.mul_right (chiReal L t) using 1
      ext z
      rw [normalizedTwoPoint]
      field_simp
    have hterm (z : Site) : ENNReal.ofReal (‖latticeEuclid z‖ ^ 2 * (twoPoint L t z).toReal) =
        ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L t z := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (twoPoint_ne_top L t z)]
    simp_rw [← hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have htri (v : Site) :
      ‖latticeEuclid (v - u)‖ ^ 2 ≤
        2 * ‖latticeEuclid (v - b)‖ ^ 2 + 2 * ‖latticeEuclid (b - u)‖ ^ 2 := by
    have h : latticeEuclid (v - u) = latticeEuclid (v - b) + latticeEuclid (b - u) := by
      ext i
      simp [latticeEuclid, PiLp.add_apply, Pi.sub_apply]
    calc
      _ ≤ (‖latticeEuclid (v - b)‖ + ‖latticeEuclid (b - u)‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [h]
        exact norm_add_le _ _
      _ ≤ _ := by nlinarith [sq_nonneg (‖latticeEuclid (v - b)‖ - ‖latticeEuclid (b - u)‖)]
  refine lt_of_le_of_lt (tsum_le_tsum (fun v => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (htri v)) _)) ?_
  simp_rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * ‖latticeEuclid (_ - b)‖ ^ 2)
    (by positivity : 0 ≤ 2 * ‖latticeEuclid (b - u)‖ ^ 2), add_mul,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
  simp_rw [tsum_add, ← mul_assoc, ENNReal.tsum_mul_left]
  have hmass : (∑' v : Site, twoPoint L t (v - b)) < ⊤ := by
    rw [show (∑' v : Site, twoPoint L t (v - b)) = ∑' z, twoPoint L t z from
      (Equiv.subRight b).tsum_eq _ , tsum_twoPoint]
    exact susceptibility_lt_top ht
  have hshift : (∑' v : Site, ENNReal.ofReal (‖latticeEuclid (v - b)‖ ^ 2) *
      twoPoint L t (v - b)) < ⊤ := by
    exact lt_of_eq_of_lt ((Equiv.subRight b).tsum_eq
      (fun z => ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L t z)) hx
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hshift,
    ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass)⟩

-- Only a finite set of exterior vertices can be hit directly from a finite seed.
private lemma seed_join_bound (L : ℕ) (s t : ℝ≥0) (A : Finset Site) :
    ∃ B : Finset Site, ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ v : Site,
      futureJoinProb L s t A v ≤ (if v ∈ A then 1 else 0) +
        D * ∑ b ∈ B, twoPoint L t (v - b) := by
  classical
  let Q : Finset Site := Finset.Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ))
  let B := A.biUnion fun a => Q.image (fun z => z + a)
  let J := ENNReal.ofReal (entryJ L)
  let D := (↑(t - s) : ℝ≥0∞) * (A.card * J)
  refine ⟨B, D, by dsimp [D, J]; finiteness, fun v => ?_⟩
  by_cases hv : v ∈ A
  · simp [hv, Auxiliary57.futureJoinProb_of_mem L s t A hv]
  simp only [hv, ite_false, zero_add]
  let E (b : Site) := {ω : Bond → Bool | v ∈ cluster ω b}
  have hm (b : Site) : MeasurableSet (E b) := (Bridge.measurable_cluster b) (measurableSet_mem v)
  have hr (ω : Bond → Bool) :
      mergeRate L A (cluster (closeAt A ω) v) ≤
        (A.card * J) * ∑ b ∈ B, (E b).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    unfold mergeRate
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _a : A, J * ∑ b ∈ B, (E b).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
        apply Finset.sum_le_sum
        intro a _
        rw [tsum_subtype (s := cluster (closeAt A ω) v)
          (f := fun b : Site => ENNReal.ofReal (interaction L (b - a))),
          Finset.mul_sum, sum_eq_tsum_indicator]
        apply tsum_le_tsum
        intro b
        by_cases hb : b ∈ B
        · rw [Set.indicator_of_mem (show b ∈ (B : Set Site) from hb)]
          by_cases hbC : b ∈ cluster (closeAt A ω) v
          · have he : ω ∈ E b := (mem_cluster_comm ω v b).1 (Auxiliary13.mem_cluster_of_closeAt hbC)
            rw [Set.indicator_of_mem hbC, Set.indicator_of_mem he, mul_one, interaction_eq_ite]
            split_ifs <;> simp [J]
          · rw [Set.indicator_of_notMem hbC]
            exact zero_le
        · have hout : b - (a : Site) ∉ Q := by
            intro h
            exact hb (Finset.mem_biUnion.mpr ⟨a, a.property,
              Finset.mem_image.mpr ⟨b - (a : Site), h, sub_add_cancel _ _⟩⟩)
          have hz := Bridge.interaction_eq_zero_of_notMem L _ hout
          simp [hb, hz, Set.indicator_apply]
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [Auxiliary57.futureJoinProb_eq_lintegral_hit L s t A hv]
  calc
    _ ≤ ∫⁻ ω, D * ∑ b ∈ B, (E b).indicator (fun _ => (1 : ℝ≥0∞)) ω
        ∂percolationMeasure L t := by
      refine lintegral_mono fun ω => (Auxiliary57.hit_le_rate L (t - s) A _).trans ?_
      dsimp only [D]
      rw [mul_assoc]
      exact mul_le_mul_right (hr ω) _
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun b _ =>
        measurable_const.indicator (hm b)), lintegral_finsetSum _ (fun b _ =>
        measurable_const.indicator (hm b))]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [lintegral_indicator_const (hm b), one_mul]
      exact Auxiliary13.percolationMeasure_mem_cluster L t b v

private lemma seed_moment_lt_top {L : ℕ} {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hm : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L t z))
    (A : Finset Site) : seedSpatialMoment L s t 2 A < ⊤ := by
  classical
  obtain ⟨B, D, hD, hB⟩ := seed_join_bound L s t A
  have hsum (u : Site) :
      (∑' v, ENNReal.ofReal (‖latticeEuclid (v - u)‖ ^ 2) * futureJoinProb L s t A v) < ⊤ := by
    let F (v : Site) := ENNReal.ofReal (‖latticeEuclid (v - u)‖ ^ 2)
    refine lt_of_le_of_lt (tsum_le_tsum fun v => mul_le_mul_right (hB v) (F v)) ?_
    have he (v : Site) : F v * ((if v ∈ A then 1 else 0) + D * ∑ b ∈ B, twoPoint L t (v - b)) =
        F v * (if v ∈ A then 1 else 0) + D * ∑ b ∈ B, F v * twoPoint L t (v - b) := by
      rw [mul_add, mul_left_comm (F v) D, Finset.mul_sum]
    simp_rw [he]
    rw [tsum_add, ENNReal.tsum_mul_left,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    have hfirst : (∑' v, F v * (if v ∈ A then 1 else 0)) < ⊤ := by
      have heq (v : Site) : F v * (if v ∈ A then 1 else 0) =
          (A : Set Site).indicator F v := by simp [Set.indicator_apply, mul_ite]
      simp_rw [heq]
      rw [← sum_eq_tsum_indicator]
      exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
    have hsecond := ENNReal.sum_lt_top.mpr (fun b (_ : b ∈ B) => shifted_moment_lt_top ht hm u b)
    finiteness
  simp only [seedSpatialMoment]
  have hχs := (susceptibility_lt_top hs).ne
  have hχt := (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hcard : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  have hsum' := ENNReal.sum_lt_top.mpr (fun u (_ : u ∈ A) => hsum u)
  finiteness

private theorem seed_lintegral_moment (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂seedMeasure L s t A) =
      ENNReal.ofReal ((corrLength L t)⁻¹ ^ p) * seedSpatialMoment L s t p A := by
  classical
  unfold seedMeasure seedSpatialMoment
  rw [lintegral_sum_measure, tsum_prod']
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (corrLength_nonneg L t)), mul_pow,
    ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (corrLength_nonneg L t)) _)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro v
  simp only [div_eq_mul_inv]
  let weight := ENNReal.ofReal (‖latticeEuclid (v - (a : Site))‖ ^ p)
  change _ * (_ * weight) = _ * (_ * (weight * _))
  ac_rfl

private theorem seed_finite {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) : IsFiniteMeasure (seedMeasure L s t A) := by
  classical
  constructor
  rw [← lintegral_one, show (fun _ : Space => (1 : ℝ≥0∞)) =
    (fun x : Space => ENNReal.ofReal (‖x‖ ^ (0 : ℕ))) by simp, seed_lintegral_moment]
  simp only [pow_zero, ENNReal.ofReal_one, one_mul]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [seedSpatialMoment]
  rw [Auxiliary57.seedSpatialMoment_zero_eq_exterior L s t A hA]
  have hχs := susceptibility_lt_top hs
  have hχt := (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
  have hcard : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  have hext := Auxiliary57.exterior_total_lt_top hL (b := s) ht A
  finiteness

private noncomputable def rescaledTwoPointLaw (L : ℕ) (b : ℝ≥0) : Measure Space :=
  (Measure.count.withDensity (fun x : Site => ENNReal.ofReal (normalizedTwoPoint L b x))).map
    (fun x => (corrLength L b)⁻¹ • latticeEuclid x)

private lemma rescaledTwoPointLaw_eq_sum (L : ℕ) (b : ℝ≥0) :
    rescaledTwoPointLaw L b =
      Measure.sum fun x : Site =>
        ENNReal.ofReal (normalizedTwoPoint L b x) •
          Measure.dirac ((corrLength L b)⁻¹ • latticeEuclid x) := by
  let f (x : Site) : Space := (corrLength L b)⁻¹ • latticeEuclid x
  have hf : Measurable f := measurable_of_countable _
  change (Measure.count.withDensity _).map f = _
  rw [count_withDensity, Measure.map_sum hf.aemeasurable]
  congr 1
  funext x
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]

private theorem rescaledTwoPointLaw_finite {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : IsFiniteMeasure (rescaledTwoPointLaw L b) := by
  constructor
  simp only [rescaledTwoPointLaw_eq_sum, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L b)
    (summable_normalizedTwoPoint hb)]
  exact ENNReal.ofReal_lt_top

-- The phase computation is the one used in Z6.Defs.Sec10.phase_rescaledTorusFrequency.
private theorem twoPoint_phase {ξ : ℝ} (hξ : 0 < ξ) (w : Space) (x : Site) :
    mFourier x (fun l => ((w l / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)) =
      Complex.exp ((inner ℝ w (ξ⁻¹ • latticeEuclid x) : ℝ) * Complex.I) := by
  rw [real_inner_comm]
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEuclid, PiLp.smul_apply, smul_eq_mul]
  push_cast
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  field_simp

private theorem twoPoint_fourier {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L b) (w : Space) :
    (∫ x, Complex.exp ((inner ℝ w x : ℝ) * Complex.I) ∂rescaledTwoPointLaw L b) =
      (phi L b (fun l => ((w l / (2 * Real.pi * corrLength L b) : ℝ) : UnitAddCircle)) : ℂ) := by
  rw [← phiHat_eq_ofReal_phi, phiHat, rescaledTwoPointLaw_eq_sum]
  rw [integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top)]
  · refine tsum_congr fun z => ?_
    rw [twoPoint_phase hξ, ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L b z),
      Complex.real_smul, smul_eq_mul]
  · simpa [Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L b _)] using summable_normalizedTwoPoint hb

private lemma twoPoint_moment_rescaled {L : ℕ} {t : ℝ≥0}
    (hm : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L t z)) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂rescaledTwoPointLaw L t) =
      ENNReal.ofReal (twoPointMoment L t 2 / corrLength L t ^ 2) := by
  have hc := corrLength_nonneg L t
  simp only [rescaledTwoPointLaw_eq_sum, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc), mul_pow, inv_pow]
  simp_rw [← ENNReal.ofReal_mul (normalizedTwoPoint_nonneg L t _)]
  have he (z : Site) :
      normalizedTwoPoint L t z * ((corrLength L t ^ 2)⁻¹ * ‖latticeEuclid z‖ ^ 2) =
        (corrLength L t ^ 2)⁻¹ * (‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L t z) := by ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (normalizedTwoPoint_nonneg L t z))) (hm.mul_left _), tsum_mul_left]
  congr 1
  rw [twoPointMoment, div_eq_mul_inv, mul_comm]

private noncomputable def axisTransform (μ : Measure Space) (i : Fin 6) (r : ℝ) : ℂ :=
  ∫ x, Complex.exp ((inner ℝ (r • EuclideanSpace.single i (1 : ℝ)) x : ℝ) * Complex.I) ∂μ

private lemma transform_second {μ : Measure Space} [IsFiniteMeasure μ]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) < ⊤) (i : Fin 6) :
    Integrable (fun x : Space => (x i) ^ 2) μ ∧
      ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (axisTransform μ i) ∧
      iteratedDeriv 2 (axisTransform μ i) 0 = -((∫ x, (x i) ^ 2 ∂μ : ℝ) : ℂ) := by
  let Q (x : Space) : ℝ := x i
  let ν := μ.map Q
  have hQ : Measurable Q := by fun_prop
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ Q
  have hQ2 (x : Space) : (Q x) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Finset.single_le_sum (f := fun j : Fin 6 => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
  have hpow : (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν) < ⊤ := by
    rw [lintegral_map (by fun_prop) hQ]
    exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hQ2 x)).trans_lt hm
  have hid : MemLp id (2 : ℕ) ν := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp)
      continuous_id.aestronglyMeasurable).2
    have he (y : ℝ) : ‖y‖ₑ ^ 2 = ENNReal.ofReal (y ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg y), Real.norm_eq_abs, sq_abs]
    simpa only [id_eq, ENNReal.toReal_natCast, ENNReal.rpow_natCast, he] using hpow
  have hi : Integrable (fun x : Space => (x i) ^ 2) μ := by
    refine ⟨(hQ.pow_const _).aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖(Q x) ^ 2‖ₑ ∂μ) < ⊤
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg (Q _))]
    exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hQ2 x)).trans_lt hm
  have hchar : axisTransform μ i = charFun ν := by
    funext r
    rw [axisTransform, charFun_apply_real, integral_map hQ.aemeasurable (by fun_prop)]
    simp only [Q, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      Complex.ofReal_mul]
  refine ⟨hi, hchar ▸ contDiff_charFun hid, ?_⟩
  rw [hchar, iteratedDeriv_charFun_zero hid, Complex.I_sq, neg_one_mul,
    integral_map hQ.aemeasurable (by fun_prop)]

private lemma sum_directional_moments {μ : Measure Space} [IsFiniteMeasure μ]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) < ⊤) :
    ∑ i : Fin 6, (∫ x : Space, (x i) ^ 2 ∂μ) =
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ).toReal := by
  rw [← integral_finsetSum _ (fun i _ => (transform_second hm i).1)]
  have he (x : Space) : (∑ i : Fin 6, (x i) ^ 2) = ‖x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (by fun_prop : AEStronglyMeasurable (fun x : Space => ‖x‖ ^ 2) μ)]

theorem radial_sum_derivatives {L : ℕ} {s t : ℝ≥0} (hL : 1 ≤ L)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L t)
    (hm : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L t z))
    (hM : twoPointMoment L t 2 = xiSqReal L t) (A : Finset (Fin 6 → ℤ)) :
    let f (i : Fin 6) (r : ℝ) :=
      (∫ x, Complex.exp ((inner ℝ (r • EuclideanSpace.single i (1 : ℝ)) x : ℝ) *
        Complex.I) ∂seedMeasure L s t A) -
        (phi L t (fun l => (((r • EuclideanSpace.single i (1 : ℝ)) l /
          (2 * Real.pi * corrLength L t) : ℝ) : UnitAddCircle)) : ℂ)
    (((seedRadialMoment L s t 2 A).toReal - 1 : ℝ) : ℂ) =
      -∑ i : Fin 6, iteratedDeriv 2 (f i) 0 := by
  intro f
  let μ := seedMeasure L s t A
  let ν := rescaledTwoPointLaw L t
  let : IsFiniteMeasure μ := seed_finite hL hs ht A
  let : IsFiniteMeasure ν := rescaledTwoPointLaw_finite ht
  have hrad : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) = seedRadialMoment L s t 2 A := by
    rw [show μ = seedMeasure L s t A from rfl, seed_lintegral_moment, seedRadialMoment,
      inv_pow, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hξ), div_eq_mul_inv, mul_comm]
  have hμ : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) < ⊤ := by
    rw [hrad, seedRadialMoment]
    exact ENNReal.div_lt_top (seed_moment_lt_top hs ht hm A).ne
      (ENNReal.ofReal_pos.2 (sq_pos_of_pos hξ)).ne'
  have hν' : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ν) = 1 := by
    rw [show ν = rescaledTwoPointLaw L t from rfl, twoPoint_moment_rescaled hm, hM,
      ← corrLength_sq, div_self (sq_pos_of_pos hξ).ne', ENNReal.ofReal_one]
  have hν : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ν) < ⊤ := hν'.trans_lt ENNReal.one_lt_top
  have hderiv (i : Fin 6) : iteratedDeriv 2 (f i) 0 =
      -((∫ x : Space, (x i) ^ 2 ∂μ : ℝ) : ℂ) + (∫ x : Space, (x i) ^ 2 ∂ν : ℝ) := by
    have hf : f i = axisTransform μ i - axisTransform ν i := by
      funext r
      dsimp only [f, Pi.sub_apply]
      rw [show axisTransform ν i r = _ from twoPoint_fourier ht hξ _]
      rfl
    rw [hf, iteratedDeriv_sub (transform_second hμ i).2.1.contDiffAt
      (transform_second hν i).2.1.contDiffAt, (transform_second hμ i).2.2,
      (transform_second hν i).2.2, sub_neg_eq_add]
  simp_rw [hderiv, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Complex.ofReal_sum,
    sum_directional_moments hμ, sum_directional_moments hν, hrad, hν', ENNReal.toReal_one]
  push_cast
  ring

end Z6.Auxiliary93

end
