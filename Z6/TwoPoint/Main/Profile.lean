module

public import Z6.TwoPoint.Gauss

/-!
# The derivative of the massive profile, and products of uniform limits
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

theorem integrable_tail {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (fun v : ℝ => v ^ 3 * kernelH v) (Ioi z) := by
  by_contra h
  have h1 := heatInverse.2.2.2.2.2.1 z hz
  have h2 : ∫ v in Ioi z, v ^ 3 * kernelH v = 0 := integral_undef h
  have h3 := heatInverse.2.2.1 z
  rw [h2] at h1
  linarith

theorem hasDerivAt_profileF {z : ℝ} (hz : 0 < z) :
    HasDerivAt profileF (-(2 * (z ^ 3 * kernelH z))) z := by
  have hH := heatInverse.2.2.2.2.2.2.1
  have hz2 : 0 < z / 2 := by positivity
  have hcont : ContinuousOn (fun v : ℝ => v ^ 3 * kernelH v) (Ioi 0) :=
    (continuous_pow 3).continuousOn.mul hH
  have hint : IntervalIntegrable (fun v : ℝ => v ^ 3 * kernelH v) volume (z / 2) z := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 ?_
    exact (integrable_tail hz2.le).mono_set Ioc_subset_Ioi_self
  have hmeas : StronglyMeasurableAtFilter (fun v : ℝ => v ^ 3 * kernelH v) (𝓝 z) volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioi z hz
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (Ioi_mem_nhds hz))
  have heq : profileF =ᶠ[𝓝 z] fun y => profileF (z / 2) - 2 * ∫ v in (z / 2)..y, v ^ 3 *
    kernelH v := by
    filter_upwards [lt_mem_nhds hz] with y hy
    have h1 := heatInverse.2.2.2.2.2.1 y hy.le
    have h2 := heatInverse.2.2.2.2.2.1 (z / 2) hz2.le
    have h3 := intervalIntegral.integral_interval_add_Ioi
      (integrable_tail hz2.le) (integrable_tail hy.le)
    rw [← h1, ← h2, ← h3]
    ring
  exact ((hd.const_mul 2).const_sub (profileF (z / 2))).congr_of_eventuallyEq heq

/-- The comparison function in the shifted time. -/
theorem hasDerivAt_profileF_exp (u : ℝ) :
    HasDerivAt (fun u : ℝ => profileF (Real.exp (-u / 2)))
      (Real.exp (-u / 2) ^ 4 * kernelH (Real.exp (-u / 2))) u := by
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
    (((hasDerivAt_id u).neg).div_const 2).exp
  refine ((hasDerivAt_profileF (Real.exp_pos (-u / 2))).comp u h1).congr_deriv ?_
  ring

theorem profileF_nonneg (z : ℝ) : 0 ≤ profileF z := (heatInverse.2.2.1 z).le

theorem profileF_anti {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) : profileF z ≤ profileF y :=
  heatInverse.2.2.2.1 hy (hy.trans h) h

/-! ### Limits along an arbitrary filter -/

variable {ι : Type*} {l : Filter ι}

theorem tendsto_mul_sub {X X' Y Y' : ι → ℝ} {M : ℝ}
    (hX : Tendsto (fun i => X i - X' i) l (𝓝 0)) (hY : Tendsto (fun i => Y i - Y' i) l (𝓝 0))
    (bX : ∀ᶠ i in l, |X' i| ≤ M) (bY : ∀ᶠ i in l, |Y' i| ≤ M) :
    Tendsto (fun i => X i * Y i - X' i * Y' i) l (𝓝 0) := by
  have h1 : Tendsto (fun i => (X i - X' i) * (Y i - Y' i)) l (𝓝 0) := by
    simpa using hX.mul hY
  have h2 : Tendsto (fun i => (X i - X' i) * Y' i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hX.abs.mul_const M)
    filter_upwards [bY] with i hi
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
  have h3 : Tendsto (fun i => X' i * (Y i - Y' i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hY.abs.const_mul M)
    filter_upwards [bX] with i hi
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
  have h4 := (h1.add h2).add h3
  simp only [add_zero] at h4
  refine h4.congr fun i => ?_
  ring

theorem tendsto_comp_sub {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    {ρ v : ι → ℝ} (h : Tendsto (fun i => ρ i - v i) l (𝓝 0))
    (hρ : ∀ᶠ i in l, ρ i ∈ Icc a b) (hv : ∀ᶠ i in l, v i ∈ Icc a b) :
    Tendsto (fun i => f (ρ i) - f (v i)) l (𝓝 0) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := huc ε hε
  filter_upwards [(Metric.tendsto_nhds.1 h) δ hδ, hρ, hv] with i h2 h3 h4
  have h5 := h1 _ h3 _ h4 (by simpa [Real.dist_eq] using h2)
  simpa [Real.dist_eq] using h5

end Z6.TwoPoint.Main
end
