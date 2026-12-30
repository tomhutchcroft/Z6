module

public import Z6.TwoPoint.Gauss.Heat

/-!
# The profile `F` and its inversion
Source: `tp:heat`.
-/

public section
open MeasureTheory Filter Set
open scoped Topology

namespace Z6.TwoPoint.Gauss

theorem profileF_integrand_pos {s : ℝ} (hs : 0 < s) (z : ℝ) :
    0 < heat s 1 * Real.exp (-(z^2) * s) := mul_pos (heat_pos hs 1) (Real.exp_pos _)

theorem profileF_integrand_le {s : ℝ} (hs : 0 < s) (z : ℝ) :
    heat s 1 * Real.exp (-(z^2) * s) ≤ heat s 1 := by
  refine mul_le_of_le_one_right (heat_pos hs 1).le (Real.exp_le_one_iff.mpr ?_)
  nlinarith [mul_nonneg (sq_nonneg z) hs.le]

theorem measurable_profileF_integrand (z : ℝ) :
    Measurable fun s => heat s 1 * Real.exp (-(z^2) * s) :=
  (measurable_heat_left 1).mul (by fun_prop)

theorem profileF_norm_le (z : ℝ) : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
    ‖heat s 1 * Real.exp (-(z^2) * s)‖ ≤ heat s 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (profileF_integrand_pos hs z).le]
  exact profileF_integrand_le hs z

theorem integrable_profileF (z : ℝ) :
    IntegrableOn (fun s => heat s 1 * Real.exp (-(z^2) * s)) (Ioi 0) :=
  Integrable.mono' (integrable_heat one_pos) (measurable_profileF_integrand z).aestronglyMeasurable
    (profileF_norm_le z)

theorem profileF_zero : profileF 0 = 3 / Real.pi ^ 3 := by
  have h := integral_heat one_pos
  simp only [one_pow, mul_one] at h
  rw [← h, profileF]
  simp

theorem profileF_pos (z : ℝ) : 0 < profileF z :=
  setIntegral_pos_Ioi (integrable_profileF z) fun _ hs => profileF_integrand_pos hs z

theorem continuous_profileF : Continuous profileF := by
  unfold profileF
  exact continuous_of_dominated (fun z => (measurable_profileF_integrand z).aestronglyMeasurable)
    profileF_norm_le (integrable_heat one_pos) (ae_of_all _ fun s => by fun_prop)

theorem antitoneOn_profileF : AntitoneOn profileF (Ici 0) := by
  intro a ha b hb hab
  refine setIntegral_mono_on (integrable_profileF b) (integrable_profileF a)
    measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (heat_pos hs' 1).le
  have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  nlinarith

theorem tendsto_profileF : Tendsto profileF atTop (𝓝 0) := by
  have h : Tendsto profileF atTop (𝓝 (∫ _s in Ioi (0 : ℝ), (0 : ℝ))) := by
    unfold profileF
    refine tendsto_integral_filter_of_dominated_convergence (fun s => heat s 1)
      (Eventually.of_forall fun z => (measurable_profileF_integrand z).aestronglyMeasurable)
      (Eventually.of_forall profileF_norm_le) (integrable_heat one_pos) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have h1 : Tendsto (fun z : ℝ => -(z ^ 2) * s) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_mul_const hs'
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (heat s 1)
  simpa using h

/-- Source: `tp:heat`: the scaling of `H`. -/
theorem kernelH_scale {v : ℝ} (hv : 0 < v) :
    v ^ 3 * kernelH v = ∫ l in Ioi (0 : ℝ), v * l * (heat l 1 * Real.exp (-(v ^ 2) * l)) := by
  have hv2 : 0 < v ^ 2 := by positivity
  have h := integral_comp_mul_left_Ioi (fun s => s * Real.exp (-s) * heat s v) 0 hv2
  rw [mul_zero, smul_eq_mul] at h
  have h2 : kernelH v = v ^ 2 * ∫ l in Ioi (0 : ℝ),
      v ^ 2 * l * Real.exp (-(v ^ 2 * l)) * heat (v ^ 2 * l) v := by
    rw [h, kernelH]; field_simp
  rw [h2, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  have hl' : 0 < l := hl
  have hp := Real.pi_pos
  simp only [heat]
  have e1 : -3 * v ^ 2 / (v ^ 2 * l) = -3 * 1 ^ 2 / l := by field_simp
  have e2 : -(v ^ 2 * l) = -(v ^ 2) * l := by ring
  rw [e1, e2]
  field_simp

theorem exp_sq_deriv (l v : ℝ) :
    HasDerivAt (fun v : ℝ => -Real.exp (-(v ^ 2) * l) / 2) (v * l * Real.exp (-(v ^ 2) * l)) v := by
  have h1 : HasDerivAt (fun v : ℝ => -(v ^ 2) * l) (-(2 * v) * l) v := by
    simpa using ((hasDerivAt_pow 2 v).neg.mul_const l)
  convert (h1.exp.neg.div_const 2) using 1
  ring

theorem exp_sq_tendsto {l : ℝ} (hl : 0 < l) :
    Tendsto (fun v : ℝ => -Real.exp (-(v ^ 2) * l) / 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => -(z ^ 2) * l) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_mul_const hl
  simpa using ((Real.tendsto_exp_atBot.comp h1).neg.div_const 2)

theorem integrable_v {z l : ℝ} (hz : 0 ≤ z) (hl : 0 < l) :
    IntegrableOn (fun v : ℝ => v * l * Real.exp (-(v ^ 2) * l)) (Ioi z) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun v _ => exp_sq_deriv l v)
    (fun v hv => by
      have : 0 < v := hz.trans_lt hv
      positivity) (exp_sq_tendsto hl)

theorem integral_v {z l : ℝ} (hz : 0 ≤ z) (hl : 0 < l) :
    ∫ v in Ioi z, v * l * Real.exp (-(v ^ 2) * l) = Real.exp (-(z ^ 2) * l) / 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun v _ => exp_sq_deriv l v)
    (fun v hv => by
      have : 0 < v := hz.trans_lt hv
      positivity) (exp_sq_tendsto hl)]
  ring

/-- Source: `tp:heat`: the inversion formula. -/
theorem inversion {z : ℝ} (hz : 0 ≤ z) : 2 * (∫ v in Ioi z, v^3 * kernelH v) = profileF z := by
  set f : ℝ → ℝ → ℝ := fun v l => v * l * (heat l 1 * Real.exp (-(v ^ 2) * l)) with hf
  have e : ∀ v l, f v l = heat l 1 * (v * l * Real.exp (-(v ^ 2) * l)) := fun v l => by
    simp only [hf]; ring
  have hmeas : Measurable (Function.uncurry f) := by
    simp only [hf, Function.uncurry_def]
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * p.2).mul
      (((measurable_heat_left 1).comp measurable_snd).mul (by fun_prop))
  have hml := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hmv := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := z))
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi z)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [hml] with l hl
      simp only [Function.uncurry, e]
      exact (integrable_v hz hl).const_mul _
    · refine ((integrable_profileF z).div_const 2).congr ?_
      filter_upwards [hml] with l hl
      have hl' : 0 < l := hl
      have h1 : ∫ v in Ioi z, ‖Function.uncurry f (v, l)‖ =
          ∫ v in Ioi z, heat l 1 * (v * l * Real.exp (-(v ^ 2) * l)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hv' : 0 < v := hz.trans_lt hv
        have hh := heat_pos hl' 1
        simp only [Function.uncurry, e]
        exact Real.norm_of_nonneg (by positivity)
      rw [h1, integral_const_mul, integral_v hz hl']
      ring
  have h2 : ∫ v in Ioi z, v ^ 3 * kernelH v = ∫ v in Ioi z, ∫ l in Ioi (0 : ℝ), f v l :=
    setIntegral_congr_fun measurableSet_Ioi fun v hv => kernelH_scale (hz.trans_lt hv)
  have h3 : ∫ l in Ioi (0 : ℝ), ∫ v in Ioi z, f v l = profileF z / 2 := by
    rw [profileF, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    simp only [e]
    rw [integral_const_mul, integral_v hz hl]
    ring
  rw [h2, integral_integral_swap hint, h3]
  ring

end Z6.TwoPoint.Gauss
