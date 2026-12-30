module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec7
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.StoppedSpatialClockStationaryProfileAndSourceAux

/-!
# Stationary spatial clock and its source

Integrating a radial derivative gives the stationary recurrence directly in resolvent form. Both
boundary terms vanish.

The spatial equation contains the residual of the scalar H equation. Use scalar transport to
estimate this term, then take the right limit at zero using the joint variation estimate in the
auxiliary file.
-/

public section
open Filter MeasureTheory UnitAddTorus Asymptotics Classical
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped BigOperators ContDiff Pointwise ComplexConjugate

namespace Z6
namespace Auxiliary2513
open Z6.Auxiliary1059 (clockX_c1 zero_limit spatial_time_endpoint)

private lemma radial_ae : ∀ᵐ r ∂clockRadialMeasure, r ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clockRadialMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => Set.Ioo_subset_Icc_self h)

private instance radial_fin : IsFiniteMeasure clockRadialMeasure := by
  unfold clockRadialMeasure
  apply isFiniteMeasure_withDensity_ofReal
  exact (((by fun_prop : Continuous fun r : ℝ => 3 * (1 - r) ^ 2).integrableOn_Icc
    (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self).hasFiniteIntegral

private lemma rad_int {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc 0 1)) :
    Integrable f clockRadialMeasure := by
  have hi : IntegrableOn f (Set.Icc 0 1) clockRadialMeasure :=
    h.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem radial_ae] at hi

private lemma density (f : ℝ → ℝ) :
    ∫ r, f r ∂clockRadialMeasure = ∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * f r := by
  unfold clockRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma regular {z : ℝ} (hz : 0 ≤ z) : F22.IsRadialClockParameter z := by
  intro r hr
  exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hz hr.1)).ne'

private lemma ker_cont {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (clockRadialKernel z) (Set.Icc 0 1) := by
  exact ContinuousOn.inv₀ (f := fun r => 1 + z * r) (by fun_prop) (regular hz)

private noncomputable def weight (r : ℝ) := r * (1 + 2 * r) / 3

private noncomputable def avg (z : ℝ) :=
  ∫ r, weight r * clockRadialKernel z r ∂clockRadialMeasure

private lemma avg_eq (z : ℝ) :
    avg z =
      (∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) / 3 := by
  rw [avg, density, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro r _
  unfold weight
  ring

private lemma denom {w r : ℝ} (hw : -(1 / 2) < w) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ 1 + w * r := by
  linarith [mul_le_mul_of_nonneg_right hw.le hr.1, hr.2]

private lemma avg_deriv {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt avg (∫ r, -(weight r * r) * clockRadialKernel z r ^ 2 ∂clockRadialMeasure) z := by
  have hker := ker_cont hz
  have hw : Continuous weight := by unfold weight; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := clockRadialMeasure)
    (F := fun w r : ℝ => weight r * clockRadialKernel w r)
    (F' := fun w r : ℝ => -(weight r * r) * clockRadialKernel w r ^ 2)
    (bound := fun r => ‖-(weight r * r)‖ * 2 ^ 2)
    (s := Set.Ioi (-(1 / 2))) (x₀ := z) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun w => ?_) (rad_int (by fun_prop))
    (rad_int (by fun_prop)).aestronglyMeasurable ?_ (rad_int (by fun_prop)) ?_).2
  · unfold clockRadialKernel
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [radial_ae] with r hr w hw'
    have hd := denom hw' hr
    have hp : 0 < 1 + w * r := by linarith
    have hle : ‖clockRadialKernel w r‖ ≤ 2 := by
      change ‖(1 + w * r)⁻¹‖ ≤ 2
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos hp, inv_le_iff_one_le_mul₀ hp]
      linarith
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) (norm_nonneg _)
  · filter_upwards [radial_ae] with r hr w hw'
    have h : HasDerivAt (fun w : ℝ => 1 + w * r) r w := by
      simpa using ((hasDerivAt_id' w).mul_const r).const_add 1
    have hn : 1 + w * r ≠ 0 := by linarith [denom hw' hr]
    refine ((h.inv hn).const_mul (weight r)).congr_deriv ?_
    change weight r * (-r / (1 + w * r) ^ 2) = -(weight r * r) * (1 + w * r)⁻¹ ^ 2
    rw [div_eq_mul_inv, inv_pow]
    ring

private lemma avg_diff {z : ℝ} (hz : 0 ≤ z) :
    (if z = 0 then -deriv avg 0 else (avg 0 - avg z) / z) =
      ∫ r, weight r * r * clockRadialKernel z r ∂clockRadialMeasure := by
  split_ifs with he
  · subst z
    rw [(avg_deriv le_rfl).deriv]
    simp [clockRadialKernel, integral_neg]
  have hker := ker_cont hz
  have hw : Continuous weight := by unfold weight; fun_prop
  have hzero : avg 0 = ∫ r, weight r ∂clockRadialMeasure := by simp [avg, clockRadialKernel]
  rw [hzero, avg, ← integral_sub (rad_int hw.continuousOn) (rad_int (by fun_prop)), ← integral_div]
  apply integral_congr_ae
  filter_upwards [radial_ae] with r hr
  have hn : 1 + z * r ≠ 0 := regular hz r hr
  change (weight r - weight r * (1 + z * r)⁻¹) / z = weight r * r * (1 + z * r)⁻¹
  field_simp
  ring

private lemma primitive {z r : ℝ} (hz : 0 ≤ z) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => (1 - y) ^ 3 * y ^ 2 * (1 + 2 * y) * clockRadialKernel z y)
      (3 * (1 - r) ^ 2 * ((1 + z) * (-(weight r * r) * clockRadialKernel z r ^ 2) +
        2 * (weight r * clockRadialKernel z r) -
        (2 * (weight r * r * clockRadialKernel z r) + 2 * (r ^ 3 * clockRadialKernel z r)))) r := by
  have hn : 1 + z * r ≠ 0 := regular hz r hr
  have hi := hasDerivAt_id' r
  have ha := (hasDerivAt_const r (1 : ℝ)).sub hi
  have hb := (hi.const_mul 2).const_add 1
  have hg := ((hi.const_mul z).const_add 1).inv hn
  refine ((((ha.pow 3).mul (hi.pow 2)).mul hb).mul hg).congr_deriv ?_
  simp only [weight, clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat]
  field_simp
  ring

private lemma stationary {z : ℝ} (hz : 0 ≤ z) :
    (1 + z) * deriv avg z + 2 * avg z =
      2 * (if z = 0 then -deriv avg 0 else (avg 0 - avg z) / z) +
        (2 * ∫ r, r ^ 3 * clockRadialKernel z r ∂clockRadialMeasure) := by
  have hker := ker_cont hz
  have hw : Continuous weight := by unfold weight; fun_prop
  have hi := rad_int (f := fun r => weight r * clockRadialKernel z r) (by fun_prop)
  have hd := rad_int (f := fun r => -(weight r * r) * clockRadialKernel z r ^ 2) (by fun_prop)
  have hq := rad_int (f := fun r => weight r * r * clockRadialKernel z r) (by fun_prop)
  have hs := rad_int (f := fun r => r ^ 3 * clockRadialKernel z r) (by fun_prop)
  rw [avg_diff hz, (avg_deriv hz).deriv, avg, ← sub_eq_zero,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hd.const_mul _) (hi.const_mul _),
    ← integral_add (hq.const_mul _) (hs.const_mul _)]
  erw [← integral_sub ((hd.const_mul (1 + z)).add (hi.const_mul 2)) ((hq.const_mul 2).add (hs.const_mul 2)),
    density]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => (1 - r) ^ 3 * r ^ 2 * (1 + 2 * r) * clockRadialKernel z r)
    (fun r hr => primitive hz (by rwa [Set.uIcc_of_le zero_le_one] at hr))]
  · simp
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    fun_prop

theorem stationary_profile :
      let profile (z : ℝ) :=
        (∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) / 3
      let diff (z : ℝ) (f : ℝ → ℝ) :=
        if z = 0 then -deriv f 0 else (f 0 - f z) / z
      let source (z r : ℝ) := r ^ 3 * clockRadialKernel z r
      profile 0 = 3 / 20 ∧
      (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ hz : F22.IsRadialClockParameter z,
        profile z = stationarySpatialClockProfile z hz) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        DifferentiableAt ℝ profile z ∧ Integrable (source z) clockRadialMeasure ∧
        IntervalIntegrable (fun r =>
          3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) volume 0 1 ∧
        (1 + z) * deriv profile z + 2 * profile z =
          2 * diff z profile + (2 * ∫ r, source z r ∂clockRadialMeasure)) := by
  intro profile diff source
  have heq : avg = profile := funext avg_eq
  refine ⟨stationarySpatialClockProfile_zero (𝕜 := ℝ), fun _ _ _ => rfl, ?_⟩
  intro z hz
  have hker := ker_cont hz.1
  rw [← heq]
  exact ⟨(avg_deriv hz.1).differentiableAt, rad_int (by unfold source; fun_prop),
    intervalIntegrable_stationarySpatialClockProfile (regular hz.1), stationary hz.1⟩

theorem source_split {z : ℝ} (hz : 0 ≤ z) :
    (∫ r, (r + r ^ 3) * clockRadialKernel z r ∂clockRadialMeasure) =
      clockCycleProfile z + ∫ r, r ^ 3 * clockRadialKernel z r ∂clockRadialMeasure := by
  have hker := ker_cont hz
  simp only [add_mul, clockCycleProfile, RCLike.ofReal_real_eq_id, id_eq]
  exact integral_add (rad_int (by fun_prop)) (rad_int (by fun_prop))

private lemma combine {sp : ℂ} {s a b u v : ℝ}
    (hsp : ‖sp - ((2 * (a + b) : ℝ) : ℂ)‖ ≤ u) (hs : |s - a| ≤ v) :
    |sp.re - 2 * s - 2 * b| ≤ u + 2 * v := by
  have hr := (Complex.abs_re_le_norm _).trans hsp
  rw [Complex.sub_re, Complex.ofReal_re] at hr
  rw [abs_le] at hr hs ⊢
  constructor <;> linarith

theorem real_source_bound {L : ℕ} {β : ℝ≥0} {z u v : ℝ} (hz : 0 ≤ z)
    (hsp : ‖clockSpatialSource L β (clockTest (clockScale L β) (z : ℂ)) -
      ((2 * ∫ r, (r + r ^ 3) * clockRadialKernel z r ∂clockRadialMeasure : ℝ) : ℂ)‖ ≤ u)
    (hs : |clockCycleSource L β (clockTest (clockScale L β) z) - clockCycleProfile z| ≤ v) :
    |(clockSpatialSource L β (clockTest (clockScale L β) (z : ℂ))).re -
      2 * clockCycleSource L β (clockTest (clockScale L β) z) -
      2 * ∫ r, r ^ 3 * clockRadialKernel z r ∂clockRadialMeasure| ≤ u + 2 * v := by
  rw [source_split hz] at hsp
  exact combine hsp hs

private lemma source_continuous :
    ContinuousWithinAt (fun z : ℝ => 2 * ∫ r, r ^ 3 * clockRadialKernel z r ∂clockRadialMeasure)
      (Set.Ioi 0) 0 := by
  apply ContinuousWithinAt.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun r : ℝ => r ^ 3)
    (F := fun z r : ℝ => r ^ 3 * clockRadialKernel z r) ?_ ?_ (rad_int (by fun_prop)) ?_
  · exact Eventually.of_forall fun z =>
      (by unfold clockRadialKernel; fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [radial_ae] with r hr
    have hz' : 0 < z := hz
    have hr' := hr.1
    have hd : 1 ≤ 1 + z * r := le_add_of_nonneg_right (mul_nonneg hz'.le hr')
    change ‖r ^ 3 * (1 + z * r)⁻¹‖ ≤ r ^ 3
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hd)
  · filter_upwards with r
    have hc : ContinuousAt (fun z : ℝ => r ^ 3 * (1 + z * r)⁻¹) 0 :=
      continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by simp))
    exact hc.continuousWithinAt

theorem extend_to_zero {L : ℕ} {β : ℝ≥0} {R : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ clockScale L β) :
    let X (b : ℝ) (z : ℝ) := clockX L b.toNNReal z
    let D (z : ℝ) := timeDeriv L (fun b => X b z) β
    let S (z : ℝ) := 2 * ∫ r, r ^ 3 * clockRadialKernel z r ∂clockRadialMeasure
    ContinuousWithinAt D (Set.Ioi 0) 0 →
    (∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
      |D z + (1 + z) * deriv (X β) z + 2 * X β z - 2 * ((X β 0 - X β z) / z) - S z| ≤ R) →
    |D 0 + (1 + 0) * deriv (X β) 0 + 2 * X β 0 - 2 * (-deriv (X β) 0) - S 0| ≤ R := by
  intro X D S ht he
  have hX : ContDiffAt ℝ 1 (X β) 0 := by
    simpa only [X, Real.toNNReal_coe] using clockX_c1 hL hb hn
  exact zero_limit hX ht source_continuous he

private lemma merge_bounds {s a S r ρ x b z u v : ℝ}
    (hs : |s - 2 * a - S| ≤ u)
    (hr : |r| ≤ v)
    (he : x = 2 * b / z + s - 2 * a + r - 2 * ρ) :
    |x - 2 * (b / z) - S + 2 * ρ| ≤ u + v := by
  rw [he, show 2 * b / z + s - 2 * a + r - 2 * ρ - 2 * (b / z) - S + 2 * ρ =
    s - 2 * a - S + r by ring]
  exact (abs_add_le _ _).trans (add_le_add hs hr)

private lemma abs_scalar_error {x ρ R : ℝ} (h : |x + 2 * ρ| ≤ R) :
    |x| ≤ R + 2 * |ρ| := by
  have h' := abs_sub (x + 2 * ρ) (2 * ρ)
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
  exact h'.trans (add_le_add_left h _)

open Set
variable {L : ℕ} {β : ℝ≥0}

private lemma powers {x ρ m lam c d C D : ℝ} (hl : 0 < lam) (hl' : lam ≤ 1)
    (hC : 0 < C) (hD : 0 < D) (hm : m ≤ C) (hx : |x + 2 * ρ| ≤ C * lam ^ c)
    (hρ : |ρ| ≤ D * (lam ^ d + lam * m)) :
    |x| ≤ (C + 2 * D * (1 + C)) * lam ^ min c (min d 1) := by
  let e := min c (min d 1)
  have h {a : ℝ} (ha : e ≤ a) := Real.rpow_le_rpow_of_exponent_ge hl hl' ha
  have h' : lam ≤ lam ^ e := by
    simpa using h (a := 1) ((min_le_right ..).trans (min_le_right ..))
  refine (abs_scalar_error hx).trans ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hρ
    (by norm_num : (0 : ℝ) ≤ 2))).trans ?_)
  calc
    _ ≤ C * lam ^ e + 2 * (D * (lam ^ e + lam ^ e * C)) := by
      have pc := h (a := c) (min_le_left ..)
      have pd := h (a := d) ((min_le_right ..).trans (min_le_left ..))
      have pm := (mul_le_mul_of_nonneg_left hm hl.le).trans (mul_le_mul_of_nonneg_right h' hC.le)
      exact add_le_add (mul_le_mul_of_nonneg_left pc hC.le) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add pd pm) hD.le) (by norm_num))
    _ = _ := by unfold e; ring

/-- Combine both transport errors on the positive interval and take the right limit. -/
theorem close_interval {c d C D : ℝ} (hL : 1 ≤ L) (hp : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hl' : flowLambda L β ≤ 1)
    (hn : 1 ≤ clockScale L β) (hu : 0 < cycleUnitU L β 2) (hξ : 0 < xiSqReal L β)
    (hC : 0 < C) (hD : 0 < D) :
    let X (b : ℝ) (z : ℝ) := clockX L b.toNNReal z
    let H (b : ℝ) (z : ℝ) := clockHTransform L b.toNNReal z
    let diff (z : ℝ) (f : ℝ → ℝ) := if z = 0 then -deriv f 0 else (f 0 - f z) / z
    let source (z r : ℝ) := r ^ 3 * clockRadialKernel z r
    let ρ₁ (z : ℝ) := timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z +
      H β z - 2 * (H β 0 - H β z) / z - clockCycleSource L β (clockTest (clockScale L β) z)
    H β 0 ≤ C →
    (∀ z ∈ Ioc (0 : ℝ) (1/2),
      DifferentiableWithinAt ℝ (fun b => X b z) (Ici 0) β ∧
      DifferentiableAt ℝ (X β) z ∧
      |timeDeriv L (fun b => X b z) β + (1 + z) * deriv (X β) z +
        2 * X β z - 2 * diff z (X β) - (2 * ∫ r, source z r ∂clockRadialMeasure) + 2 * ρ₁ z| ≤
        C * flowLambda L β ^ c) →
    (∀ z ∈ Ioc (0 : ℝ) (1/2), |ρ₁ z| ≤ D * (flowLambda L β ^ d + flowLambda L β * H β 0)) →
    ∀ z ∈ Icc (0 : ℝ) (1/2),
      DifferentiableWithinAt ℝ (fun b => X b z) (Ici 0) β ∧
      DifferentiableAt ℝ (X β) z ∧
      |timeDeriv L (fun b => X b z) β + (1 + z) * deriv (X β) z +
        2 * X β z - 2 * diff z (X β) - (2 * ∫ r, source z r ∂clockRadialMeasure)| ≤
        (C + 2 * D * (1 + C)) * flowLambda L β ^ min c (min d 1) := by
  intro X H diff source ρ₁ hH ht hρ
  have h (z : ℝ) (hz : z ∈ Ioc (0 : ℝ) (1/2)) :=
    powers hl hl' hC hD hH (ht z hz).2.2 (hρ z hz)
  intro z hz
  rcases hz.1.eq_or_lt with hz0 | hz0
  · subst z
    obtain ⟨hd, hc⟩ := spatial_time_endpoint hL hp hb hn hu hξ
      (fun z hz => (ht z hz).1)
    have hx : ContDiffAt ℝ 1 (X β) 0 := by
      simpa only [X, Real.toNNReal_coe] using clockX_c1 hL hb hn
    refine ⟨hd, hx.differentiableAt one_ne_zero, ?_⟩
    rw [show diff 0 (X β) = -deriv (X β) 0 from ite_eq_left rfl]
    apply extend_to_zero hL hb hn hc
    intro w hw
    simpa only [diff, ite_eq_right hw.1.ne'] using h w hw
  exact ⟨(ht z ⟨hz0, hz.2⟩).1, (ht z ⟨hz0, hz.2⟩).2.1, h z ⟨hz0, hz.2⟩⟩

end Auxiliary2513

open Auxiliary2513

set_option linter.unusedVariables false in
theorem stopped_spatial_clock_stationary_profile_and_source_of_inputs_v2
    (h_stopped_clock_scalar_sources_profile :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Ce : ℝ) (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        let test := clockTest (clockScale L β) z
        Integrable (fun p => test p.1) (F18.sourceLaw L β) ∧
        Integrable (fun p => (p.2.1 : ℝ) / zetaReal L β * test p.1) (F18.sourceLaw L β) ∧
        |clockCycleSource L β test - clockCycleProfile z| +
          |clockVolumeSource L β test - clockVolumeProfile z| ≤ C * flowLambda L β ^ c)
    (h_stopped_spatial_clock_source_and_rank_two_moment :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let ratio := (lossPSpatial L β).toReal / (cycleUnitU L β 2 * xiSqReal L β)
        0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
        lossPSpatial L β < ⊤ ∧ |ratio - 11 / 5| ≤ C * flowLambda L β ^ c ∧
        let sourceProfile (z : ℝ) (r : ℝ) := (r + r ^ 3) * clockRadialKernel z r
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          Integrable (sourceProfile z) clockRadialMeasure ∧
          Integrable (fun p : ℕ × ℕ × Site => ‖latticeEuclid p.2.2‖ ^ 2 * ‖test p.1‖)
            (F18.sourceLaw L β) ∧
          ContDiffAt ℝ 2 (clockPhasedSource L β test) 0 ∧
          ‖clockSpatialSource L β test - ((2 * ∫ r, sourceProfile z r ∂clockRadialMeasure : ℝ) : ℂ)‖ ≤
            C * flowLambda L β ^ c)
    (h_stopped_spatial_clock_transport :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let sig (b : ℝ) (z : ℝ) := clockSigma L b.toNNReal z
        let H (b : ℝ) (z : ℝ) := clockHTransform L b.toNNReal z
        let X (b : ℝ) (z : ℝ) := clockX L b.toNNReal z
        let lam := flowLambda L β
        0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < cycleUnitU L β 2 ∧
        0 < xiSqReal L β ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        sig β 0 ≤ C ∧ |X β 0| ≤ C ∧
        ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
          let ez := clockTest (clockScale L β) z
          let ezC := clockTest (clockScale L β) (z : ℂ)
          let spatial := (clockSpatialSource L β ezC).re
          let scalar := clockCycleSource L β ez
          let transport (F : ℝ → ℝ → ℝ) :=
            timeDeriv L (fun b => F b z) β + (1 + z) * deriv (F β) z
          (∀ w ∈ ({0, z} : Set ℝ),
            Integrable (clockTest (clockScale L β) w) (clockH L β) ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 * clockTest (clockScale L β) w p.2.1)
              (clockLabelledMeasure L β)) ∧
          Integrable (fun p : ℕ × ℕ × Site =>
            (1 + ‖latticeEuclid p.2.2‖ ^ 2) * ez p.1) (F18.sourceLaw L β) ∧
          ContDiffAt ℝ 2 (clockPhasedSource L β ezC) 0 ∧
          (∀ F ∈ ([sig, H, X] : List (ℝ → ℝ → ℝ)),
            DifferentiableWithinAt ℝ (fun b => F b z) (Set.Ici 0) β ∧
            DifferentiableAt ℝ (F β) z) ∧
          let ρ₁ := transport H + H β z - 2 * (H β 0 - H β z) / z - scalar
          ∃ ρ₃ : ℝ, |ρ₃| ≤ C * lam ^ (c / 2) ∧
            transport sig + 2 * sig β z = 2 * (sig β 0 - sig β z) / z + 2 * H β z + spatial + ρ₃ ∧
            transport X + 2 * X β z = 2 * (X β 0 - X β z) / z + spatial - 2 * scalar + ρ₃ - 2 * ρ₁)
    (h_continuation_supplies_spatial_transport_windows :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (q : ℕ) (hq : IsClockCutOrder q) (spatialRanks decoratedHalfRanks : Finset ℕ)
    (hranks : ∀ r ∈ spatialRanks, 2 ≤ r) (hdecorated : ∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k),
    let M := 4 * Bbar
    let rankFloor := max (clockMaxRank q)
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ∈ Set.Ioc (0 : ℝ) γstar, ∃ ce > (0 : ℝ),
    ∃ Cfixed > (0 : ℝ),
    ∃ c cScalar : ℝ, 0 < c ∧ 0 < cScalar ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp Ccyc Cscalar : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < Ccyc ∧ 0 < Cscalar ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ entryS0 L,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
      ClockStoppedBounds L δ M (entryS0 L) T ∧
      ∃ rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T →
        let lam := flowLambda L β
        0 < lam ∧ flowB L β ≤ M / 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ k)) ≤
            ENNReal.ofReal Csp ∧
          ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) (markProfileF L β) ∧
          ∀ j : ℕ, j ≤ 2 * k → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L β) w| ≤ Csp / flowG L β) ∧
        (∀ (p : ℕ) [NeZero p], p ∈ spatialRanks → ∀ i : Fin p, i ≠ 0 →
          |spatialCycleCoeff L β p i - spatialCycleConst p i.val| ≤ Ccyc * lam ^ c) ∧
        (∀ (k : ℕ) (hk : k ∈ decoratedHalfRanks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by
            exact Nat.mul_pos two_pos (by have := hdecorated k hk; omega)⟩
          ∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) →
              2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
          let one : LabelledTest g marks := fun _ _ _ _ => 1
          let small : LabelledTest g marks :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root marks small ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks small ≤ Ccyc * lam ^ c ∧
          identificationError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          boundaryError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          deletionError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks one - Ccyc * lam ^ c ≤ exposureG L β g root marks one) ∧
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam + 2 * lam * h| +
          |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cscalar * lam ^ (1 + cScalar) ∧
        0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
          Cscalar * (flowLambda L βs ^ cScalar + flowLambda L βs))
    (h_clock_stopped_scalar_transport :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
          let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
          let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
          let ez := clockTest (clockScale L β) z
          let lam := flowLambda L β
          DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
          DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
          Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
          Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
          Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
          ∃ ρ₁ ρ₂ : ℝ,
            timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
              2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
            timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
              2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
            |ρ₁| ≤ C * (lam ^ c + lam * H β 0) ∧
            |ρ₂| ≤ C * (lam ^ c + lam * (H β 0 + M β 0)))
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      let profile (z : ℝ) :=
        (∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) / 3
      let diff (z : ℝ) (f : ℝ → ℝ) :=
        if z = 0 then -deriv f 0 else (f 0 - f z) / z
      let source (z r : ℝ) := r ^ 3 * clockRadialKernel z r
      profile 0 = 3 / 20 ∧
      (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ hz : F22.IsRadialClockParameter z,
        profile z = stationarySpatialClockProfile z hz) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        DifferentiableAt ℝ profile z ∧ Integrable (source z) clockRadialMeasure ∧
        IntervalIntegrable (fun r =>
          3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) volume 0 1 ∧
        (1 + z) * deriv profile z + 2 * profile z =
          2 * diff z profile + (2 * ∫ r, source z r ∂clockRadialMeasure)) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let X (b : ℝ) (z : ℝ) := clockX L b.toNNReal z
        0 < flowLambda L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          DifferentiableWithinAt ℝ (fun b => X b z) (Set.Ici 0) β ∧
          DifferentiableAt ℝ (X β) z ∧
          |timeDeriv L (fun b => X b z) β + (1 + z) * deriv (X β) z +
            2 * X β z - 2 * diff z (X β) - (2 * ∫ r, source z r ∂clockRadialMeasure)| ≤
              C * flowLambda L β ^ c := by
  -- The target already assumes the stopped window, so no continuation is needed.
  clear h_continuation_supplies_spatial_transport_windows
  intro M_B
  obtain ⟨τs, hτs, hs⟩ := h_stopped_clock_scalar_sources_profile Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ Ce Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τp, hτp, hp⟩ := h_stopped_spatial_clock_source_and_rank_two_moment Cb CopAbs
    δ c₀ Ce K K' hδ hc₀ hc₀₁ Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨ct, hct, τt, hτt, ht⟩ := h_stopped_spatial_clock_transport Cb CopAbs δ c₀ Ce K K' hδ hc₀
    hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨d, hd', τd, hτd, hdT⟩ := h_clock_stopped_scalar_transport Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τd (min τt (min τs τp)), lt_min hτd (lt_min hτt (lt_min hτs hτp)), ?_⟩
  intro τ hτ hτ' earlyCut earlyErr Cfixed
  obtain ⟨hdτ, ht', hs', hp'⟩ : τ ≤ τd ∧ τ ≤ τt ∧ τ ≤ τs ∧ τ ≤ τp := by
    simpa only [le_min_iff] using hτ'
  obtain ⟨cs, hcs, hs⟩ := hs τ hτ hs' earlyCut earlyErr Cfixed
  obtain ⟨cp, hcp, hp⟩ := hp τ hτ hp' earlyCut earlyErr Cfixed
  let c := min (ct / 2) (min cs cp)
  have hc : 0 < c := lt_min (half_pos hct) (lt_min hcs hcp)
  refine ⟨min c (min d 1), lt_min hc (lt_min hd' zero_lt_one), ?_⟩
  intro Klook h r N Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv profileOrder hpo
  obtain ⟨Cs, hCs, Ls, hs⟩ := hs Klook h r N Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv profileOrder hpo
  obtain ⟨Cp, hCp, Lp, _, hp⟩ := hp Klook h r N Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv profileOrder hpo
  obtain ⟨Ct, hCt, Lt, hLt, ht⟩ := ht τ hτ ht' Klook profileOrder h r N Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
  let C := Cp + 2 * Cs + Ct
  obtain ⟨D, hD, Ld, hdT⟩ := hdT τ hτ hdτ Klook profileOrder h r N Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C + 2 * D * (1 + C), by positivity, max Lt (max Lp (max Ls (max Ld ⌈c₀⁻¹⌉₊))),
    hLt.trans (le_max_left _ _), ?_⟩
  intro L hL T he hb hv hl hf profile diff source
  obtain ⟨hzero, heq, hode⟩ := stationary_profile
  refine ⟨hzero, heq, hode, ?_⟩
  intro β hβ hstart hend X
  have hend' : flowTime L β ≤ T := by linarith
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨hlam, hsmall⟩ := Auxiliary242.lambda_le_one hL₁ (by omega) he.1 hβ hstart hend'
  have pow {a : ℝ} (ha : c ≤ a) :=
    Real.rpow_le_rpow_of_exponent_ge hlam hsmall ha
  have ps := pow (a := cs) ((min_le_right _ _).trans (min_le_left _ _))
  have pp := pow (a := cp) ((min_le_right _ _).trans (min_le_right _ _))
  have pt := pow (a := ct / 2) (min_le_left _ _)
  specialize hs L (by omega) T he hb hv hl hf β hβ hstart hend'
  obtain ⟨_, _, _, _, _, hp⟩ := hp L (by omega) T he hb hv hl hf β hβ hstart hend'
  obtain ⟨_, _, hu, hξ, _, hn, hd, hpos, hσ, hx, ht⟩ :=
    ht L (by omega) T he hb hv hl β hβ hstart hend
  refine ⟨hlam, hd, hpos, ?_⟩
  let H (b : ℝ) (z : ℝ) := clockHTransform L b.toNNReal z
  have src (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :=
    real_source_bound hz.1
      ((hp z hz).2.2.2.trans (mul_le_mul_of_nonneg_left pp hCp.le))
      (((le_add_of_nonneg_right (abs_nonneg _)).trans (hs z hz).2.2).trans
        (mul_le_mul_of_nonneg_left ps hCs.le))
  have hβp : 0 < β := by
    by_contra! h
    have heq : β = 0 := le_antisymm h bot_le
    norm_num [heq, clockScale, switchingFactor] at hn
  -- The two spatial mass bounds absorb the mass factor in the scalar error.
  have hH : H β 0 ≤ C := by
    have hX : X β 0 = clockSigma L (β : ℝ).toNNReal (0 : ℝ) - 2 * H β 0 := rfl
    have hx' : -Ct ≤ X β 0 := (abs_le.mp hx).1
    unfold C
    linarith only [hX, hx', hσ, hCs, hCp]
  refine close_interval (c := c) (d := d) hL₁ hβp hβ hlam hsmall hn hu hξ hC hD hH ?_ ?_
  · intro z hz
    obtain ⟨_, _, _, hdiff, ρ₃, hr, _, heqX⟩ := ht z hz
    obtain ⟨hxb, hxz⟩ := hdiff X (by simp [X])
    refine ⟨hxb, hxz, ?_⟩
    simp only [ite_eq_right hz.1.ne']
    refine (merge_bounds (src z ⟨hz.1.le, hz.2⟩)
      (hr.trans (mul_le_mul_of_nonneg_left pt hCt.le)) heqX).trans ?_
    unfold C
    exact le_of_eq (by ring)
  · intro z hz
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ρ, _, heqρ, _, hr, _⟩ :=
      hdT L (by omega) T he hb β hβ hstart hend' z hz.1 hz.2
    -- Identify the residual defined by spatial transport with the scalar witness.
    dsimp only
    rw [heqρ, add_assoc _ _ ρ, add_sub_cancel_left, add_sub_cancel_left]
    exact hr

end Z6
