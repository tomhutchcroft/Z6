module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.SigmaOffEqPivotalWeight
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import all Z6.Proofs.ClockCorrectedBDerivativeAndError

/-!
# Variation of constants for the deleted two-point function

The deleted two-point function is differentiable in the susceptibility with derivative `σ`; with
the clipped coefficient the solution of the linear equation is given by variation of constants.
The propagator is absolutely continuous, so the product rule holds almost everywhere.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary2095

/-- Variation of constants for a clipped coefficient: an abstract form. -/
theorem duhamel {x₀ x k : ℝ} (h0 : 0 < x₀) (hle : x₀ ≤ x) {g s h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc x₀ x)) (hd : ∀ y ∈ Ioo x₀ x, HasDerivAt g (s y) y)
    (hs : ∀ y ∈ Icc x₀ x, 0 ≤ s y) (hgn : ∀ y ∈ Icc x₀ x, 0 ≤ g y)
    (hh : AEMeasurable h (volume.restrict (Ioc x₀ x)))
    (hk : ∀ y ∈ Icc x₀ x, (h y ^ 2)⁻¹ ≤ k) :
    let a := fun y => if g y = 0 then 0 else min ((h y ^ 2)⁻¹) (y * s y / g y)
    let b := fun y => s y - a y * g y / y
    let E := fun y => Real.exp (∫ z in y..x, a z / z)
    IntervalIntegrable (fun y => a y / y) volume x₀ x ∧
    IntervalIntegrable (fun y => E y * b y) volume x₀ x ∧
    g x = E x₀ * g x₀ + (∫ y in x₀..x, E y * b y) ∧
    (∀ y ∈ Icc x₀ x, 1 ≤ E y ∧ E y ≤ Real.exp (k * Real.log (x / x₀))) := by
  intro a b E
  have hxI : x ∈ Icc x₀ x := ⟨hle, le_rfl⟩
  have hk0 : 0 ≤ k := (inv_nonneg.mpr (sq_nonneg _)).trans (hk x hxI)
  have ha0 : ∀ y ∈ Icc x₀ x, 0 ≤ a y := by
    intro y hy
    simp only [a]
    split_ifs
    · exact le_rfl
    · exact le_min (inv_nonneg.mpr (sq_nonneg _))
        (div_nonneg (mul_nonneg (h0.le.trans hy.1) (hs y hy)) (hgn y hy))
  have hak : ∀ y ∈ Icc x₀ x, a y ≤ k := by
    intro y hy
    simp only [a]
    split_ifs
    · exact hk0
    · exact (min_le_left _ _).trans (hk y hy)
  have hab : ∀ y ∈ Icc x₀ x, 0 ≤ a y * g y / y ∧ a y * g y / y ≤ s y := by
    intro y hy
    have hy0 : 0 < y := h0.trans_le hy.1
    refine ⟨div_nonneg (mul_nonneg (ha0 y hy) (hgn y hy)) hy0.le, ?_⟩
    rw [div_le_iff₀ hy0]
    by_cases h1 : g y = 0
    · rw [h1, mul_zero]
      exact mul_nonneg (hs y hy) hy0.le
    · have hg0 : 0 < g y := lt_of_le_of_ne (hgn y hy) (Ne.symm h1)
      have hay : a y ≤ y * s y / g y := by
        simp only [a, h1, ↓reduceIte]
        exact min_le_right _ _
      calc a y * g y ≤ y * s y / g y * g y := mul_le_mul_of_nonneg_right hay hg0.le
        _ = s y * y := by field_simp
  have hsi : IntervalIntegrable s volume x₀ x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hg hd (fun y hy => hs y (Ioo_subset_Icc_self hy))
  have hgm : AEMeasurable g (volume.restrict (Ioc x₀ x)) :=
    (hg.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hsm : AEMeasurable s (volume.restrict (Ioc x₀ x)) := hsi.1.aemeasurable
  have ham : AEMeasurable a (volume.restrict (Ioc x₀ x)) := by
    refine ⟨fun y => if hgm.mk g y = 0 then 0
      else min ((hh.mk h y ^ 2)⁻¹) (y * hsm.mk s y / hgm.mk g y), ?_, ?_⟩
    · exact Measurable.ite (measurableSet_eq_fun hgm.measurable_mk measurable_const)
        measurable_const (((hh.measurable_mk.pow_const 2).inv).min
          ((measurable_id.mul hsm.measurable_mk).div hgm.measurable_mk))
    · filter_upwards [hgm.ae_eq_mk, hh.ae_eq_mk, hsm.ae_eq_mk] with y h1 h2 h3
      simp only [a, h1, h2, h3]
  let f := fun y => a y / y
  have hfi : IntervalIntegrable f volume x₀ x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine Integrable.of_bound (ham.div aemeasurable_id).aestronglyMeasurable (k / x₀) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
    have hy' : y ∈ Icc x₀ x := Ioc_subset_Icc_self hy
    have hy0 : 0 < y := h0.trans hy.1
    rw [Real.norm_of_nonneg (div_nonneg (ha0 y hy') hy0.le)]
    calc a y / y ≤ k / y := by gcongr; exact hak y hy'
      _ ≤ k / x₀ := by gcongr; exact hy.1.le
  have hbi : IntervalIntegrable b volume x₀ x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine Integrable.mono' hsi.1
      (hsm.sub ((ham.mul hgm).div aemeasurable_id)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
    obtain ⟨h1, h2⟩ := hab y (Ioc_subset_Icc_self hy)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h2)]
    exact sub_le_self _ h1
  have hF : ∀ y ∈ Icc x₀ x,
      0 ≤ ∫ z in y..x, f z ∧ ∫ z in y..x, f z ≤ k * Real.log (x / x₀) := by
    intro y hy
    have hy0 : 0 < y := h0.trans_le hy.1
    have hsub : uIcc y x ⊆ uIcc x₀ x := by
      rw [uIcc_of_le hy.2, uIcc_of_le hle]
      exact Icc_subset_Icc_left hy.1
    have hfy := hfi.mono_set hsub
    constructor
    · exact intervalIntegral.integral_nonneg hy.2 fun z hz =>
        div_nonneg (ha0 z ⟨hy.1.trans hz.1, hz.2⟩) (hy0.le.trans hz.1)
    · have hc : ContinuousOn (fun z : ℝ => k * (1 / z)) (Icc y x) :=
        continuousOn_const.mul (continuousOn_const.div continuousOn_id
          fun z hz => (hy0.trans_le hz.1).ne')
      have hle' : ∀ z ∈ Icc y x, f z ≤ k * (1 / z) := by
        intro z hz
        have hz0 : 0 < z := hy0.trans_le hz.1
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hak z ⟨hy.1.trans hz.1, hz.2⟩) hz0.le
      calc ∫ z in y..x, f z ≤ ∫ z in y..x, k * (1 / z) :=
            intervalIntegral.integral_mono_on hy.2 hfy (hc.intervalIntegrable_of_Icc hy.2) hle'
        _ = k * Real.log (x / y) := by
            rw [intervalIntegral.integral_const_mul,
              integral_one_div_of_pos hy0 (hy0.trans_le hy.2)]
        _ ≤ k * Real.log (x / x₀) := by
            apply mul_le_mul_of_nonneg_left _ hk0
            apply Real.log_le_log (div_pos (hy0.trans_le hy.2) hy0)
            exact div_le_div_of_nonneg_left (h0.trans_le hle).le h0 hy.1
  have hFac : AbsolutelyContinuousOnInterval (fun y => ∫ z in y..x, f z) x₀ x := by
    have h := (hfi.absolutelyContinuousOnInterval_intervalIntegral (c := x) right_mem_uIcc).neg
    refine h.congr fun w _ => ?_
    show -(∫ z in x..w, f z) = ∫ z in w..x, f z
    exact (intervalIntegral.integral_symm x w).symm
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn (n := 1)
    (s := Icc 0 (k * Real.log (x / x₀)))).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo (fun y => ∫ z in y..x, f z) (uIcc x₀ x)
      (Icc 0 (k * Real.log (x / x₀))) := by
    intro y hy
    rw [uIcc_of_le hle] at hy
    exact hF y hy
  have hEac : AbsolutelyContinuousOnInterval E x₀ x :=
    hK.comp_absolutelyContinuousOnInterval hmaps hFac
  have hgac : AbsolutelyContinuousOnInterval g x₀ x := by
    have h := (hsi.absolutelyContinuousOnInterval_intervalIntegral (c := x₀) left_mem_uIcc).add
      ((contDiffOn_const (c := g x₀)).absolutelyContinuousOnInterval (a := x₀) (b := x))
    refine h.congr fun w hw => ?_
    rw [uIcc_of_le hle] at hw
    show (∫ z in x₀..w, s z) + g x₀ = g w
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw.1
      (hg.mono (Icc_subset_Icc_right hw.2)) (fun z hz => hd z ⟨hz.1, hz.2.trans_le hw.2⟩)
      (hsi.mono_set (by
        rw [uIcc_of_le hle, uIcc_of_le hw.1]
        exact Icc_subset_Icc_right hw.2))]
    ring
  have hne : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff, measure_singleton]
  have hcongr : ∫ y in x₀..x, E y * b y =
      ∫ y in x₀..x, deriv E y * g y + E y * deriv g y := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfi.ae_hasDerivAt_integral, hne] with y hy hyx hyI
    rw [uIoc_of_le hle] at hyI
    have hyo : y ∈ Ioo x₀ x := ⟨hyI.1, lt_of_le_of_ne hyI.2 hyx⟩
    have hyc : y ∈ uIcc x₀ x := by
      rw [uIcc_of_le hle]
      exact Ioo_subset_Icc_self hyo
    have h1 := (hy hyc x right_mem_uIcc).neg
    have hFd : HasDerivAt (fun y => ∫ z in y..x, f z) (-f y) y := by
      convert h1 using 1
      funext w
      exact intervalIntegral.integral_symm x w
    have hEd : HasDerivAt E (Real.exp (∫ z in y..x, f z) * -f y) y := hFd.exp
    rw [hEd.deriv, (hd y hyo).deriv]
    simp only [b, f, E]
    ring
  have hint := hEac.integral_deriv_mul_eq_sub hgac
  have hEx : E x = 1 := by simp [E]
  refine ⟨hfi, hbi.continuousOn_mul hEac.continuousOn, ?_, ?_⟩
  · rw [hcongr, hint, hEx]
    ring
  · intro y hy
    obtain ⟨h1, h2⟩ := hF y hy
    exact ⟨Real.one_le_exp h1, Real.exp_le_exp.mpr h2⟩

/-- The deleted two-point function is differentiable at a positive subcritical intensity, with
derivative `σ G χ²`. -/
theorem twoPointOff_hasDerivAt {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0} (hγ0 : 0 < γ)
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    HasDerivAt (fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal)
      (sigmaOff L γ U u v * (flowG L γ * chiReal L γ ^ 2)) γ := by
  classical
  have hdiff : ∃ D, HasDerivAt (fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal) D γ := by
    by_cases hu : u ∈ U
    · refine ⟨0, ?_⟩
      have h : (fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal) = fun _ => 0 := by
        funext b
        simp [twoPointOff, clusterOff_of_mem hu]
      rw [h]
      exact hasDerivAt_const _ _
    · obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hγ
      obtain ⟨_, _, C, hC⟩ := (subcritical_uniform_integrability hL hb).1
      have hd := Auxiliary838.box_to_lattice hL hγ0 (ENNReal.coe_lt_coe.mp hβb) hb U u v
        (fun m R η hm hin => ((box_truncation L).1 m R u η hm).2 hin)
        (by simpa only [pow_one] using (box_truncation L).2.2 b hb 1)
        (fun t ht => ((hC t ht).1).trans_lt ENNReal.ofReal_lt_top)
      rw [Auxiliary838.mean_conn L U hu v] at hd
      exact ⟨_, hd⟩
  obtain ⟨D, hD⟩ := hdiff
  have hγ' : ENNReal.ofReal (γ : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hG : 0 < flowG L γ * chiReal L γ ^ 2 :=
    mul_pos (Auxiliary745.chi_deriv hL γ.coe_nonneg hγ').1 (sq_pos_of_pos (chiReal_pos hγ'))
  have hσ : sigmaOff L γ U u v = D / (flowG L γ * chiReal L γ ^ 2) := by
    rw [sigmaOff, hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ γ.coe_nonneg)]
  rw [hσ, div_mul_cancel₀ _ hG.ne']
  exact hD

/-- Along a continuous inverse of the susceptibility the deleted two-point function has
derivative `σ` in the susceptibility variable. -/
theorem comp_hasDerivAt {L : ℕ} (hL : 1 ≤ L) {B : ℝ → ℝ≥0} {y : ℝ} {S : Set ℝ}
    (hS : S ∈ 𝓝 y) (hc : ContinuousOn B S) (hinv : ∀ z ∈ S, chiReal L (B z) = z)
    (h0 : 0 < B y) (hlt : (B y : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    HasDerivAt (fun z => (twoPointOff L (B z) U u v).toReal) (sigmaOff L (B y) U u v) y := by
  have hlt' : ENNReal.ofReal (B y : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := Auxiliary745.chi_deriv hL (B y).coe_nonneg hlt'
  have hχd : HasDerivAt (chiReal L) (flowG L (B y) * chiReal L (B y) ^ 2) (B y) :=
    hχ.2.hasDerivAt (Ici_mem_nhds (NNReal.coe_pos.mpr h0))
  have hpos : 0 < flowG L (B y) * chiReal L (B y) ^ 2 :=
    mul_pos hχ.1 (sq_pos_of_pos (chiReal_pos hlt'))
  have hB : HasDerivAt (fun z => (B z : ℝ)) (flowG L (B y) * chiReal L (B y) ^ 2)⁻¹ y :=
    HasDerivAt.of_local_left_inverse
      (NNReal.continuous_coe.continuousAt.comp (hc.continuousAt hS)) hχd hpos.ne'
      (eventually_of_mem hS fun z hz => hinv z hz)
  have h := (twoPointOff_hasDerivAt hL h0 hlt U u v).comp y hB
  convert h using 1
  · funext z
    simp [Function.comp, Real.toNNReal_coe]
  · rw [mul_inv_cancel_right₀ hpos.ne']

/-- Continuity of the deleted two-point function along a continuous path of positive
subcritical intensities. -/
theorem comp_continuousOn {L : ℕ} (hL : 1 ≤ L) {B : ℝ → ℝ≥0} {S : Set ℝ}
    (hc : ContinuousOn B S) (h0 : ∀ y ∈ S, 0 < B y)
    (hlt : ∀ y ∈ S, (B y : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    ContinuousOn (fun z => (twoPointOff L (B z) U u v).toReal) S := by
  intro y hy
  have hT := (twoPointOff_hasDerivAt hL (h0 y hy) (hlt y hy) U u v).continuousAt
  have hB : ContinuousWithinAt (fun z => (B z : ℝ)) S y :=
    NNReal.continuous_coe.comp_continuousOn hc y hy
  have h : ContinuousWithinAt
      ((fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal) ∘ fun z => (B z : ℝ)) S y :=
    ContinuousAt.comp_continuousWithinAt (x := y) (f := fun z => (B z : ℝ)) hT hB
  convert h using 1
  funext z
  simp [Function.comp, Real.toNNReal_coe]

/-- Measurability of `H = log (1 / λ)` along a continuous path. -/
theorem H_aemeasurable {L : ℕ} {a x : ℝ} {B : ℝ → ℝ≥0} (hc : ContinuousOn B (Icc a x)) :
    AEMeasurable (fun y => Real.log (1 / flowLambda L (B y))) (volume.restrict (Ioc a x)) := by
  have hl := (Auxiliary733.meas_lambda L).comp NNReal.continuous_coe.measurable
  exact ((measurable_const.div hl).log).comp_aemeasurable
    ((hc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)

end Z6.Auxiliary2095
