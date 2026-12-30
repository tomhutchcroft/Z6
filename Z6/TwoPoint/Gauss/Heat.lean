module

public import Z6.TwoPoint.Gauss.Formulas

/-!
# Bounds for `H` and its smoothing
Source: `tp:heat`.
-/

public section
open MeasureTheory Filter Set
open scoped Topology

namespace Z6.TwoPoint.Gauss

/-- Substitution of the inverse in a power times an exponential. -/
theorem integral_inv_exp (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), 1 / s ^ (m + 2) * Real.exp (-c / s) = m.factorial / c ^ (m + 1) := by
  rw [← integral_pow_exp m hc,
    ← integral_comp_rpow_Ioi (fun u : ℝ => u ^ m * Real.exp (-(c * u))) (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  have e1 : s ^ (-1 - 1 : ℝ) = 1 / s ^ 2 := by
    rw [show (-1 - 1 : ℝ) = -2 by norm_num, Real.rpow_neg hs'.le, one_div]; norm_cast
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul, e1, Real.rpow_neg_one]
  have e2 : -(c * s⁻¹) = -c / s := by ring
  rw [e2, inv_pow]
  field_simp
  ring

theorem integrable_inv_exp (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => 1 / s ^ (m + 2) * Real.exp (-c / s)) (Ioi 0) := by
  by_contra h
  have h1 := integral_inv_exp m hc
  rw [integral_undef h] at h1
  have : 0 < (m.factorial : ℝ) / c ^ (m + 1) := by positivity
  linarith

theorem setIntegral_pos_Ioi {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ s, 0 < s → 0 < f s) : 0 < ∫ s in Ioi (0 : ℝ), f s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hi]
  · have : Function.support f ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.mpr fun s hs => (hf s hs).ne'
    rw [this]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (hf s hs).le

theorem measurable_heat : Measurable fun p : ℝ × ℝ => heat p.1 p.2 := by
  unfold heat; fun_prop

theorem measurable_heat_left (r : ℝ) : Measurable fun s => heat s r := by
  unfold heat; fun_prop

theorem heat_eq {s : ℝ} (r : ℝ) :
    heat s r = 27 / Real.pi ^ 3 * (1 / s ^ 3 * Real.exp (-(3 * r ^ 2) / s)) := by
  have : -3 * r ^ 2 / s = -(3 * r ^ 2) / s := by ring
  rw [heat, this, div_pow, mul_pow]
  ring

theorem integrable_heat {r : ℝ} (hr : 0 < r) : IntegrableOn (fun s => heat s r) (Ioi 0) := by
  simp_rw [heat_eq]
  exact (integrable_inv_exp 1 (by positivity)).const_mul _

theorem integral_heat {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), heat s r = 3 / (Real.pi ^ 3 * r ^ 4) := by
  simp_rw [heat_eq]
  rw [integral_const_mul, integral_inv_exp 1 (by positivity)]
  have hp := Real.pi_pos
  simp only [Nat.factorial]
  field_simp
  ring

/-- Source: `tp:heat`: the exponent split in half. -/
theorem integrand_le {s r : ℝ} (hs : 0 < s) :
    s * Real.exp (-s) * heat s r ≤
      27 / Real.pi ^ 3 * Real.exp (-r) * (1 / s ^ 2 * Real.exp (-(3 * r ^ 2 / 2) / s)) := by
  rw [heat_eq]
  have h1 : s * Real.exp (-s) * (27 / Real.pi ^ 3 * (1 / s ^ 3 * Real.exp (-(3 * r ^ 2) / s))) =
      27 / Real.pi ^ 3 * (1 / s ^ 2) * (Real.exp (-s) * Real.exp (-(3 * r ^ 2) / s)) := by
    field_simp
  have h2 : Real.exp (-s) * Real.exp (-(3 * r ^ 2) / s) ≤
      Real.exp (-r) * Real.exp (-(3 * r ^ 2 / 2) / s) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h3 : 0 ≤ (2 * s ^ 2 + 3 * r ^ 2 - 2 * s * r) / (2 * s) := by
      apply div_nonneg _ (by positivity)
      nlinarith [sq_nonneg (s - r), sq_nonneg r, sq_nonneg s]
    have h4 : (2 * s ^ 2 + 3 * r ^ 2 - 2 * s * r) / (2 * s) =
        (-r + -(3 * r ^ 2 / 2) / s) - (-s + -(3 * r ^ 2) / s) := by
      field_simp; ring
    linarith
  rw [h1]
  calc _ ≤ 27 / Real.pi ^ 3 * (1 / s ^ 2) *
        (Real.exp (-r) * Real.exp (-(3 * r ^ 2 / 2) / s)) := by gcongr
    _ = _ := by ring

theorem integrand_pos {s r : ℝ} (hs : 0 < s) : 0 < s * Real.exp (-s) * heat s r :=
  mul_pos (by positivity) (heat_pos hs r)

theorem integrable_kernelH {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s => s * Real.exp (-s) * heat s r) (Ioi 0) := by
  refine Integrable.mono' ((integrable_inv_exp 0 (c := 3 * r ^ 2 / 2) (by positivity)).const_mul
    (27 / Real.pi ^ 3 * Real.exp (-r))) ?_ ?_
  · exact ((by fun_prop : Measurable fun s : ℝ => s * Real.exp (-s)).mul
      (measurable_heat_left r)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (integrand_pos hs).le]
    exact integrand_le hs

theorem kernelH_pos {r : ℝ} (hr : 0 < r) : 0 < kernelH r :=
  setIntegral_pos_Ioi (integrable_kernelH hr) fun _ hs => integrand_pos hs

theorem kernelH_le {r : ℝ} (hr : 0 < r) :
    kernelH r ≤ 18 / Real.pi ^ 3 / r ^ 2 * Real.exp (-1 * r) := by
  have h : kernelH r ≤ ∫ s in Ioi (0 : ℝ),
      27 / Real.pi ^ 3 * Real.exp (-r) * (1 / s ^ 2 * Real.exp (-(3 * r ^ 2 / 2) / s)) :=
    setIntegral_mono_on (integrable_kernelH hr)
      ((integrable_inv_exp 0 (c := 3 * r ^ 2 / 2) (by positivity)).const_mul _)
      measurableSet_Ioi fun s hs => integrand_le hs
  rw [integral_const_mul, integral_inv_exp 0 (by positivity)] at h
  refine h.trans_eq ?_
  rw [neg_one_mul]
  simp only [Nat.factorial]
  field_simp
  ring

theorem continuousOn_kernelH : ContinuousOn kernelH (Ioi 0) := by
  intro r0 hr0
  have hr0' : 0 < r0 := hr0
  refine ContinuousAt.continuousWithinAt ?_
  unfold kernelH
  refine continuousAt_of_dominated
    (bound := fun s => 27 / Real.pi ^ 3 * (1 / s ^ 2 * Real.exp (-(3 * (r0 / 2) ^ 2 / 2) / s)))
    ?_ ?_ ((integrable_inv_exp 0 (c := 3 * (r0 / 2) ^ 2 / 2) (by positivity)).const_mul _) ?_
  · exact Eventually.of_forall fun r =>
      ((by fun_prop : Measurable fun s : ℝ => s * Real.exp (-s)).mul
      (measurable_heat_left r)).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (half_lt_self hr0')] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have hr' : 0 < r := (half_pos hr0').trans hr
    rw [Real.norm_of_nonneg (integrand_pos hs).le]
    refine (integrand_le hs).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : Real.exp (-(3 * r ^ 2 / 2) / s) ≤ Real.exp (-(3 * (r0 / 2) ^ 2 / 2) / s) := by
      rw [Real.exp_le_exp]
      gcongr
    calc Real.exp (-r) * (1 / s ^ 2 * Real.exp (-(3 * r ^ 2 / 2) / s))
        ≤ 1 * (1 / s ^ 2 * Real.exp (-(3 * (r0 / 2) ^ 2 / 2) / s)) := by gcongr
      _ = _ := one_mul _
  · refine ae_of_all _ fun s => ?_
    unfold heat
    fun_prop

theorem smoothKernelH_shift (d r : ℝ) :
    smoothKernelH d r = ∫ u in Ioi (6 * d ^ 2), (u - 6 * d ^ 2) * Real.exp (-(u - 6 * d ^ 2)) *
      heat u r := by
  have h := (measurePreserving_add_right volume (6 * d ^ 2)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _)
    (fun u => (u - 6 * d ^ 2) * Real.exp (-(u - 6 * d ^ 2)) * heat u r) (Ioi (6 * d ^ 2))
  rw [preimage_add_const_Ioi, sub_self] at h
  rw [← h, smoothKernelH]
  simp

theorem integrable_shift (d : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u => (u - 6 * d ^ 2) * Real.exp (-(u - 6 * d ^ 2)) * heat u r)
      (Ioi (6 * d ^ 2)) := by
  have hsub : Ioi (6 * d ^ 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by positivity)
  refine Integrable.mono'
    (((integrable_kernelH hr).mono_set hsub).const_mul (Real.exp (6 * d ^ 2))) ?_ ?_
  · exact ((by fun_prop : Measurable fun u : ℝ => (u - 6 * d ^ 2) * Real.exp (-(u - 6 * d ^ 2))).mul
      (measurable_heat_left r)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 0 < u - 6 * d ^ 2 := sub_pos.mpr hu
    have hu0 : 0 < u := hsub hu
    have hh := heat_pos hu0 r
    rw [Real.norm_of_nonneg (by positivity), neg_sub, Real.exp_sub, Real.exp_neg]
    have : u - 6 * d ^ 2 ≤ u := by linarith [sq_nonneg d]
    calc (u - 6 * d ^ 2) * (Real.exp (6 * d ^ 2) / Real.exp u) * heat u r
        ≤ u * (Real.exp (6 * d ^ 2) / Real.exp u) * heat u r := by gcongr
      _ = _ := by ring

theorem smoothKernelH_pos (d : ℝ) {r : ℝ} (hr : 0 < r) : 0 < smoothKernelH d r := by
  have hi := integrable_shift d hr
  rw [← (measurePreserving_add_right volume (6 * d ^ 2)).integrableOn_comp_preimage
    (measurableEmbedding_addRight _), preimage_add_const_Ioi, sub_self] at hi
  refine setIntegral_pos_Ioi (f := fun s => s * Real.exp (-s) * heat (s + 6 * d ^ 2) r) ?_ ?_
  · refine hi.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp
  · intro s hs
    exact mul_pos (by positivity) (heat_pos (by positivity) r)

theorem smoothKernelH_le (d : ℝ) {r : ℝ} (hr : 0 < r) :
    smoothKernelH d r ≤ Real.exp (6 * d ^ 2) * kernelH r := by
  have hsub : Ioi (6 * d ^ 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by positivity)
  rw [smoothKernelH_shift, kernelH, ← integral_const_mul]
  have hi : IntegrableOn (fun u => Real.exp (6 * d ^ 2) * (u * Real.exp (-u) * heat u r)) (Ioi 0) :=
    (integrable_kernelH hr).const_mul _
  refine (setIntegral_mono_on (integrable_shift d hr) (hi.mono_set hsub) measurableSet_Ioi
    fun u hu => ?_).trans (setIntegral_mono_set hi ?_ (ae_of_all _ fun _ hx => hsub hx))
  · have hu0 : 0 < u := hsub hu
    have hh := heat_pos hu0 r
    rw [neg_sub, Real.exp_sub, Real.exp_neg]
    have : u - 6 * d ^ 2 ≤ u := by linarith [sq_nonneg d]
    calc (u - 6 * d ^ 2) * (Real.exp (6 * d ^ 2) / Real.exp u) * heat u r
        ≤ u * (Real.exp (6 * d ^ 2) / Real.exp u) * heat u r := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos _).le (integrand_pos hu).le

theorem le_smoothKernelH (d : ℝ) {r : ℝ} (hr : 0 < r) :
    kernelH r - 6 * d ^ 2 * (3 / (Real.pi ^ 3 * r ^ 4)) ≤ smoothKernelH d r := by
  have hsub : Ioi (6 * d ^ 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by positivity)
  have hd : 0 ≤ 6 * d ^ 2 := by positivity
  rw [← integral_heat hr, kernelH, ← integral_const_mul,
    ← integral_sub (integrable_kernelH hr) ((integrable_heat hr).const_mul _), smoothKernelH_shift]
  have hi : IntegrableOn (fun u => u * Real.exp (-u) * heat u r - 6 * d ^ 2 * heat u r) (Ioi 0) :=
    (integrable_kernelH hr).sub ((integrable_heat hr).const_mul _)
  have hu : Ioi (0 : ℝ) = Ioc 0 (6 * d ^ 2) ∪ Ioi (6 * d ^ 2) := (Ioc_union_Ioi_eq_Ioi hd).symm
  have hexp : ∀ u : ℝ, 0 < u → Real.exp (-u) ≤ 1 := fun u hu =>
    Real.exp_le_one_iff.mpr (by linarith)
  have h1 : ∫ u in Ioc 0 (6 * d ^ 2),
    (u * Real.exp (-u) * heat u r - 6 * d ^ 2 * heat u r) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun u hu => ?_
    have hh := heat_pos hu.1 r
    have : u * Real.exp (-u) ≤ 6 * d ^ 2 * 1 :=
      mul_le_mul hu.2 (hexp u hu.1) (Real.exp_pos _).le hd
    nlinarith
  have h2 : ∫ u in Ioi (6 * d ^ 2), (u * Real.exp (-u) * heat u r - 6 * d ^ 2 * heat u r) ≤
      ∫ u in Ioi (6 * d ^ 2), (u - 6 * d ^ 2) * Real.exp (-(u - 6 * d ^ 2)) * heat u r := by
    refine setIntegral_mono_on (hi.mono_set hsub) (integrable_shift d hr) measurableSet_Ioi
      fun u hu => ?_
    have hu0 : 0 < u := hsub hu
    have hu1 : 0 < u - 6 * d ^ 2 := sub_pos.mpr hu
    have hh := heat_pos hu0 r
    have h3 : Real.exp (-u) ≤ Real.exp (-(u - 6 * d ^ 2)) := by
      rw [Real.exp_le_exp]; linarith
    have h4 : u * Real.exp (-u) - 6 * d ^ 2 ≤ (u - 6 * d ^ 2) * Real.exp (-(u - 6 * d ^ 2)) := by
      nlinarith [hexp u hu0, mul_le_mul_of_nonneg_left h3 hu1.le,
        mul_le_mul_of_nonneg_left (hexp u hu0) hd]
    nlinarith
  calc _ = _ := by
        rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set hsub)]
    _ ≤ _ := by linarith

/-- Source: `tp:heat`: uniform convergence on annuli. -/
theorem tendstoUniformlyOn_smoothKernelH {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun d => smoothKernelH d) kernelH (𝓝[>] (0 : ℝ)) (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hp := Real.pi_pos
  set g : ℝ → ℝ := fun d => (Real.exp (6 * d ^ 2) - 1) * (18 / Real.pi ^ 3 / a ^ 2) +
    6 * d ^ 2 * (3 / (Real.pi ^ 3 * a ^ 4)) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : g 0 = 0 := by simp [hg]
  have hlim : ∀ᶠ d in 𝓝[>] (0 : ℝ), g d < ε :=
    ((hgc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by rwa [hg0]))
  filter_upwards [hlim] with d hd r hr
  have hr0 : 0 < r := ha.trans_le hr.1
  refine lt_of_le_of_lt ?_ hd
  have h1 := smoothKernelH_le d hr0
  have h2 := le_smoothKernelH d hr0
  have he : 1 ≤ Real.exp (6 * d ^ 2) := Real.one_le_exp (by positivity)
  have hH : kernelH r ≤ 18 / Real.pi ^ 3 / a ^ 2 := by
    refine (kernelH_le hr0).trans ?_
    have h3 : Real.exp (-1 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc 18 / Real.pi ^ 3 / r ^ 2 * Real.exp (-1 * r) ≤ 18 / Real.pi ^ 3 / a ^ 2 * 1 := by
          gcongr; exact hr.1
      _ = _ := mul_one _
  have h4 : (Real.exp (6 * d ^ 2) - 1) * kernelH r ≤
      (Real.exp (6 * d ^ 2) - 1) * (18 / Real.pi ^ 3 / a ^ 2) :=
    mul_le_mul_of_nonneg_left hH (by linarith)
  have h5 : 6 * d ^ 2 * (3 / (Real.pi ^ 3 * r ^ 4)) ≤ 6 * d ^ 2 * (3 / (Real.pi ^ 3 * a ^ 4)) := by
    gcongr; exact hr.1
  have h6 : 0 ≤ (Real.exp (6 * d ^ 2) - 1) * (18 / Real.pi ^ 3 / a ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have h7 : 0 ≤ 6 * d ^ 2 * (3 / (Real.pi ^ 3 * a ^ 4)) := by positivity
  rw [Real.dist_eq, abs_le]
  simp only [hg]
  constructor <;> linarith

end Z6.TwoPoint.Gauss
