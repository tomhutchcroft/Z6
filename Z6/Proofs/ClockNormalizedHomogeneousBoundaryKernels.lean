module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-!
# Boundary kernels of the clock transport equations

clk:boundary-kernels
-/

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

namespace Auxiliary667

private theorem hker (z r : ℝ) : clockRadialKernel z r = (1 + z * r)⁻¹ := by
  simp [clockRadialKernel]

private theorem pos_den {z r : ℝ} (hz : 0 ≤ z) (hr : r ∈ Set.uIcc (0 : ℝ) 1) :
    0 < 1 + z * r := by
  rw [Set.uIcc_of_le zero_le_one] at hr
  have := mul_nonneg hz hr.1
  linarith

private theorem ii (w : ℝ → ℝ) (hw : Continuous w) {z : ℝ} (hz : 0 ≤ z) :
    IntervalIntegrable (fun r => w r * clockRadialKernel z r) volume 0 1 := by
  simp only [hker]
  apply ContinuousOn.intervalIntegrable
  exact hw.continuousOn.mul
    (ContinuousOn.inv₀ (by fun_prop) fun r hr => (pos_den hz hr).ne')

private theorem cont0 (w : ℝ → ℝ) (hw : Continuous w) :
    ContinuousWithinAt (fun z => ∫ r in (0 : ℝ)..1, w r * clockRadialKernel z r)
      (Set.Ici 0) 0 := by
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun t => ‖w t‖)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Set.uIoc_of_le zero_le_one]
    have := (ii w hw hz).1
    exact this.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.Ioc_subset_Icc_self ht
    have hp := pos_den hz ht'
    rw [norm_mul, hker, norm_inv]
    have h1 : 1 ≤ ‖1 + z * t‖ := by
      rw [Real.norm_of_nonneg hp.le]
      have := mul_nonneg hz (Set.mem_Icc.1 (by rwa [Set.uIcc_of_le zero_le_one] at ht')).1
      linarith
    calc ‖w t‖ * ‖1 + z * t‖⁻¹ ≤ ‖w t‖ * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h1) (norm_nonneg _)
      _ = ‖w t‖ := mul_one _
  · exact (hw.norm).intervalIntegrable _ _
  · refine Filter.Eventually.of_forall fun t ht => ?_
    simp only [hker]
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by simp))

private theorem int_r {z : ℝ} (hz : 0 < z) :
    ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r =
      (z - Real.log (1 + z)) / z ^ 2 := by
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => r / z - Real.log (1 + z * r) / z ^ 2)
        (r * clockRadialKernel z r) r := by
    intro r hr
    have hp := (pos_den hz.le hr).ne'
    have h1 : HasDerivAt (fun r : ℝ => 1 + z * r) z r := by
      simpa using ((hasDerivAt_id r).const_mul z).const_add 1
    have := ((hasDerivAt_id r).div_const z).sub (h1.log hp |>.div_const (z ^ 2))
    refine this.congr_deriv ?_
    rw [hker]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii (fun r => r) continuous_id hz.le)]
  simp only [mul_zero, add_zero, Real.log_one, zero_div, sub_zero, mul_one]
  field_simp

private theorem int_one {z : ℝ} (hz : 0 < z) :
    ∫ r in (0 : ℝ)..1, clockRadialKernel z r = Real.log (1 + z) / z := by
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => Real.log (1 + z * r) / z)
        (clockRadialKernel z r) r := by
    intro r hr
    have hp := (pos_den hz.le hr).ne'
    have h1 : HasDerivAt (fun r : ℝ => 1 + z * r) z r := by
      simpa using ((hasDerivAt_id r).const_mul z).const_add 1
    have := (h1.log hp).div_const z
    refine this.congr_deriv ?_
    rw [hker]
    field_simp
  have hi := by simpa using ii (fun _ => 1) continuous_const hz.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

private theorem int_1r {z : ℝ} (hz : 0 < z) :
    ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r =
      ((1 + z) * Real.log (1 + z) - z) / z ^ 2 := by
  have h2 : (fun r : ℝ => (1 - r) * clockRadialKernel z r) =
      fun r => clockRadialKernel z r - r * clockRadialKernel z r := by
    funext r; ring
  have hi := by simpa using ii (fun _ => 1) continuous_const hz.le
  rw [h2, intervalIntegral.integral_sub hi (ii (fun r => r) continuous_id hz.le),
    int_one hz, int_r hz]
  field_simp
  ring

private theorem tail (w : ℝ → ℝ) (hd : ∀ z > 0, HasDerivAt w 0 z)
    (hc : ContinuousWithinAt w (Set.Ici 0) 0) (h0 : w 0 = 0) :
    ∀ z > 0, w z = 0 := by
  intro z hz
  have hconst : ∀ y ∈ Set.Ioi (0 : ℝ), w y = w z := fun y hy =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hy hz
  have h1 : Filter.Tendsto w (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have := hc.tendsto
    rw [h0] at this
    exact this.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have h2 : Filter.Tendsto (fun _ : ℝ => w z) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using hconst y hy
  exact tendsto_nhds_unique tendsto_const_nhds h2

private def Nrm (a : ℝ) (F : ℝ → ℝ) : Prop :=
  F 0 = 1 ∧ ContinuousWithinAt F (Set.Ici 0) 0 ∧
    ∀ z > 0, HasDerivAt F ((2 * (F 0 - F z) / z - a * F z) / (1 + z)) z

private theorem uniq1 {K F : ℝ → ℝ} (hK : Nrm 1 K) (hF : Nrm 1 F) :
    Set.EqOn F K (Set.Ici 0) := by
  obtain ⟨hK0, hKc, hKd⟩ := hK
  obtain ⟨hF0, hFc, hFd⟩ := hF
  have key := tail (fun z => z ^ 2 / (1 + z) * (F z - K z)) ?_ ?_ ?_
  · intro z hz
    rcases (Set.mem_Ici.1 hz).eq_or_lt with h | h
    · subst h; rw [hF0, hK0]
    · have := key z h
      have hz' : (0 : ℝ) < z ^ 2 / (1 + z) := by positivity
      have := (mul_eq_zero.1 this).resolve_left hz'.ne'
      linarith
  · intro z hz
    have hz1 : (1 + z) ≠ 0 := by positivity
    have := (((hasDerivAt_pow 2 z).div ((hasDerivAt_id z).const_add 1) hz1)).mul
      ((hFd z hz).sub (hKd z hz))
    refine this.congr_deriv ?_
    rw [hF0, hK0]
    simp only [Pi.sub_apply, Pi.div_apply, id]
    field_simp
    ring
  · have h1 : ContinuousWithinAt (fun z : ℝ => z ^ 2 / (1 + z)) (Set.Ici 0) 0 := by
      apply ContinuousAt.continuousWithinAt
      exact (continuousAt_id.pow 2).div (continuousAt_const.add continuousAt_id) (by simp)
    exact h1.mul (hFc.sub hKc)
  · simp

private theorem uniq2 {K F : ℝ → ℝ} (hK : Nrm 2 K) (hF : Nrm 2 F) :
    Set.EqOn F K (Set.Ici 0) := by
  obtain ⟨hK0, hKc, hKd⟩ := hK
  obtain ⟨hF0, hFc, hFd⟩ := hF
  have key := tail (fun z => z ^ 2 * (F z - K z)) ?_ ?_ ?_
  · intro z hz
    rcases (Set.mem_Ici.1 hz).eq_or_lt with h | h
    · subst h; rw [hF0, hK0]
    · have := key z h
      have hz' : (0 : ℝ) < z ^ 2 := by positivity
      have := (mul_eq_zero.1 this).resolve_left hz'.ne'
      linarith
  · intro z hz
    have hz1 : (1 + z) ≠ 0 := by positivity
    have := (hasDerivAt_pow 2 z).mul ((hFd z hz).sub (hKd z hz))
    refine this.congr_deriv ?_
    rw [hF0, hK0]
    simp only [Pi.sub_apply]
    field_simp
    ring
  · exact (continuousAt_id.pow 2).continuousWithinAt.mul (hFc.sub hKc)
  · simp

private theorem ode1 {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z : ℝ => 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2)
      ((2 * (1 - 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2) / z -
        1 * (2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2)) / (1 + z)) z := by
  have hz1 : (1 + z) ≠ 0 := by positivity
  have hL := ((hasDerivAt_id z).const_add 1).log hz1
  have hf := (((((hasDerivAt_id z).const_add 1).mul hL).sub (hasDerivAt_id z)).const_mul 2).div
    (hasDerivAt_pow 2 z) (by positivity)
  refine hf.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, id]
  field_simp
  ring

private theorem ode2 {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z : ℝ => 2 * (z - Real.log (1 + z)) / z ^ 2)
      ((2 * (1 - 2 * (z - Real.log (1 + z)) / z ^ 2) / z -
        2 * (2 * (z - Real.log (1 + z)) / z ^ 2)) / (1 + z)) z := by
  have hz1 : (1 + z) ≠ 0 := by positivity
  have hL := ((hasDerivAt_id z).const_add 1).log hz1
  have hf := ((((hasDerivAt_id z).sub hL).const_mul 2)).div
    (hasDerivAt_pow 2 z) (by positivity)
  refine hf.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  field_simp
  ring

private theorem K10 : 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel 0 r = 1 := by
  simp only [hker, zero_mul, add_zero, inv_one, mul_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  norm_num [integral_id]

private theorem K20 : 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel 0 r = 1 := by
  simp only [hker]
  norm_num [integral_id]

end Auxiliary667

/-- The integral kernels give the continuous solutions at zero. The logarithmic formulas have
removable singularities there and are stated for z > 0. -/
theorem clock_normalized_homogeneous_boundary_kernels :
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let normalized (a : ℝ) (F : ℝ → ℝ) :=
      F 0 = 1 ∧ ContinuousWithinAt F (Set.Ici 0) 0 ∧
      ∀ z > 0, HasDerivAt F ((2 * (F 0 - F z) / z - a * F z) / (1 + z)) z
    normalized 1 K₁ ∧ normalized 2 K₂ ∧
    (∀ z ≥ 0,
      IntervalIntegrable (fun r => (1 - r) * clockRadialKernel z r) volume 0 1 ∧
      IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1) ∧
    (∀ z > 0,
      K₁ z = 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2 ∧
      K₂ z = 2 * (z - Real.log (1 + z)) / z ^ 2) ∧
    (∀ F, normalized 1 F → Set.EqOn F K₁ (Set.Ici 0)) ∧
    (∀ F, normalized 2 F → Set.EqOn F K₂ (Set.Ici 0)) := by
  intro K₁ K₂ normalized
  have e1 : ∀ z > 0, K₁ z = 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2 := by
    intro z hz
    show 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r = _
    rw [Auxiliary667.int_1r hz]; ring
  have e2 : ∀ z > 0, K₂ z = 2 * (z - Real.log (1 + z)) / z ^ 2 := by
    intro z hz
    show 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r = _
    rw [Auxiliary667.int_r hz]; ring
  have n1 : Auxiliary667.Nrm 1 K₁ := by
    refine ⟨Auxiliary667.K10, ?_, fun z hz => ?_⟩
    · exact (Auxiliary667.cont0 (fun r => 1 - r) (by fun_prop)).const_smul (2 : ℝ)
    · have h := Auxiliary667.ode1 hz
      have hev : (fun z : ℝ => 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2) =ᶠ[𝓝 z] K₁ := by
        filter_upwards [Ioi_mem_nhds hz] with y hy using (e1 y hy).symm
      have := h.congr_of_eventuallyEq hev.symm
      refine this.congr_deriv ?_
      rw [show K₁ 0 = 1 from Auxiliary667.K10, e1 z hz]
  have n2 : Auxiliary667.Nrm 2 K₂ := by
    refine ⟨Auxiliary667.K20, ?_, fun z hz => ?_⟩
    · exact (Auxiliary667.cont0 (fun r => r) (by fun_prop)).const_smul (2 : ℝ)
    · have h := Auxiliary667.ode2 hz
      have hev : (fun z : ℝ => 2 * (z - Real.log (1 + z)) / z ^ 2) =ᶠ[𝓝 z] K₂ := by
        filter_upwards [Ioi_mem_nhds hz] with y hy using (e2 y hy).symm
      have := h.congr_of_eventuallyEq hev.symm
      refine this.congr_deriv ?_
      rw [show K₂ 0 = 1 from Auxiliary667.K20, e2 z hz]
  refine ⟨n1, n2, fun z hz => ⟨?_, ?_⟩, fun z hz => ⟨e1 z hz, e2 z hz⟩,
    fun F hF => Auxiliary667.uniq1 n1 hF, fun F hF => Auxiliary667.uniq2 n2 hF⟩
  · exact Auxiliary667.ii (fun r => 1 - r) (by fun_prop) hz
  · exact Auxiliary667.ii (fun r => r) continuous_id hz

end Z6
