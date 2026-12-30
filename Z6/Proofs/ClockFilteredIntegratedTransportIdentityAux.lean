module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Proofs.ClockJointVolumeAndClockDerivativeAux
import Z6.Proofs.ClockTransportIntegralsContDiffNearZero
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux

/-! # Differentiating the integrated clock transforms -/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Topology Pointwise ComplexConjugate

namespace Z6

namespace Auxiliary706

open Set Filter
noncomputable section

theorem real_iter {f : ℝ → ℝ} {F : ℂ → ℂ} {x : ℝ}
    (he : ∀ y : ℝ, f y = (F y).re) (hF : AnalyticAt ℂ F x) (n : ℕ) :
    iteratedDeriv n f x = (iteratedDeriv n F x).re := by
  induction n generalizing F f with
  | zero => simpa using he x
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have e : deriv f =ᶠ[𝓝 x] fun y : ℝ => (deriv F y).re := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually
        hF.eventually_analyticAt] with y hy
      exact (hy.differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq
        (Eventually.of_forall he)).deriv
    exact (e.iteratedDeriv n).eq_of_nhds.trans (ih (fun _ => rfl) hF.deriv)

private def D (n : ℕ) : ℝ := n.factorial * 2 / (1 / 16 : ℝ) ^ n

private def Regular (I : Set ℝ) (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ I, DifferentiableAt ℝ (iteratedDeriv n f) x ∧
    ‖iteratedDeriv n f x‖ ≤ D n * B

private theorem regular_lift {I : Set ℝ} {f : ℝ → ℝ} (F : ℂ → ℂ)
    (he : ∀ y : ℝ, f y = (F y).re)
    (hd : ∀ x ∈ I, ∀ z ∈ Metric.closedBall (x : ℂ) (1 / 16),
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ 2) : Regular I f 1 := by
  intro n x hx
  have ha : DifferentiableOn ℂ F (Metric.closedBall (x : ℂ) (1 / 16)) :=
    fun z hz => (hd x hx z hz).1.differentiableWithinAt
  have hf := ha.analyticAt (Metric.closedBall_mem_nhds (x : ℂ) (by norm_num))
  constructor
  · have hc : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) f x :=
      hf.contDiffAt.real_of_complex.congr_of_eventuallyEq (Eventually.of_forall he)
    have hh := (contDiffWithinAt_univ.mpr hc).differentiableWithinAt_iteratedDerivWithin (m := n) (by exact_mod_cast Nat.lt_succ_self n) (by simp)
    simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using hh
  · rw [real_iter he hf, mul_one, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans
      (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
        (by norm_num : (0 : ℝ) < 1 / 16) ?_ fun z hz =>
        (hd x hx z (Metric.sphere_subset_closedBall hz)).2)
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ (by norm_num)]

private theorem Regular.smooth {I : Set ℝ} {f : ℝ → ℝ} {B x : ℝ}
    (h : Regular I f B) (ho : IsOpen I) (hx : x ∈ I) (n : ℕ) :
    ContDiffAt ℝ n f x := by
  suffices ContDiffOn ℝ (n : ℕ∞) f I from this.contDiffAt (ho.mem_nhds hx)
  apply contDiffOn_of_differentiableOn_deriv
  intro k _
  exact (show DifferentiableOn ℝ (iteratedDeriv k f) I from
    fun y hy => (h k y hy).1.differentiableWithinAt).congr (iteratedDerivWithin_of_isOpen ho)

private theorem Regular.mul {I : Set ℝ} {f : ℝ → ℝ} {B : ℝ}
    (h : Regular I f B) (c : ℝ) : Regular I (fun x => c * f x) (‖c‖ * B) := by
  intro n x hx
  rw [show iteratedDeriv n (fun x => c * f x) = fun x => c * iteratedDeriv n f x from
    funext fun _ => iteratedDeriv_const_mul_field c f]
  refine ⟨(h n x hx).1.const_mul _, ?_⟩
  rw [norm_mul, mul_left_comm (D n)]
  exact mul_le_mul_of_nonneg_left (h n x hx).2 (norm_nonneg _)

private theorem integral_regular {α : Type} [MeasurableSpace α] {μ : Measure α}
    {I : Set ℝ} (ho : IsOpen I) (F : α → ℝ → ℝ) {B : α → ℝ}
    (hB : Integrable B μ) (h : ∀ᵐ a ∂μ, Regular I (F a) (B a))
    (hm : ∀ x ∈ I, AEStronglyMeasurable (fun a => F a x) μ) :
    Regular I (fun x => ∫ a, F a x ∂μ) (∫ a, B a ∂μ) ∧
    ∀ n : ℕ, ∀ x ∈ I, Integrable (fun a => iteratedDeriv n (F a) x) μ ∧
      iteratedDeriv n (fun x => ∫ a, F a x ∂μ) x = ∫ a, iteratedDeriv n (F a) x ∂μ := by
  let G := fun (n : ℕ) x a => iteratedDeriv n (F a) x
  have meas (n : ℕ) (x : ℝ) (hx : x ∈ I) : AEStronglyMeasurable (G n x) μ := by
    induction n generalizing x with
    | zero => simpa [G] using hm x hx
    | succ n ih =>
      let U (y : ℝ) := if y ∈ I then G n y else G n x
      have hu (y : ℝ) : AEStronglyMeasurable (U y) μ := by
        unfold U
        split
        · exact ih _ (by assumption)
        · exact ih _ hx
      refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] x)
        (f := fun y a => (y - x)⁻¹ * (U y a - G n x a))
        (fun y => ((hu y).sub (ih x hx)).const_mul _) ?_
      filter_upwards [h] with a ha
      simp only [G, iteratedDeriv_succ]
      apply (ha n x hx).1.hasDerivAt.tendsto_slope.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
      simp only [slope_def_field, U, ite_eq_left hy, G, div_eq_inv_mul]
  have bd (n : ℕ) : ∀ᵐ a ∂μ, ∀ x ∈ I, ‖G n x a‖ ≤ D n * B a :=
    h.mono fun _ ha x hx => (ha n x hx).2
  have hi (n : ℕ) x hx : Integrable (G n x) μ :=
    (hB.const_mul _).mono' (meas n x hx) ((bd n).mono fun _ ha => ha x hx)
  have hd (n : ℕ) x (hx : x ∈ I) : HasDerivAt (fun y => ∫ a, G n y a ∂μ)
      (∫ a, G (n+1) x a ∂μ) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G n) (F' := G (n+1))
      (ho.mem_nhds hx) (Filter.eventually_of_mem (ho.mem_nhds hx) (meas n))
      (hi n x hx) (meas _ x hx) (bd _) (hB.const_mul _) ?_).2
    filter_upwards [h] with a ha
    intro y hy
    simpa only [G, iteratedDeriv_succ] using (ha n y hy).1.hasDerivAt
  have eqn (n : ℕ) : EqOn (iteratedDeriv n (fun y => ∫ a, F a y ∂μ))
      (fun y => ∫ a, G n y a ∂μ) I := by
    induction n with
    | zero => simp [G, EqOn]
    | succ n ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      exact ((hd n x hx).congr_of_eventuallyEq (ih.eventuallyEq_of_mem (ho.mem_nhds hx))).deriv
  refine ⟨?_, fun n x hx => ⟨hi n x hx, eqn n hx⟩⟩
  intro n x hx
  refine ⟨((hd n x hx).congr_of_eventuallyEq
    ((eqn n).eventuallyEq_of_mem (ho.mem_nhds hx))).differentiableAt, ?_⟩
  rw [eqn n hx, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hB.const_mul _) ((bd n).mono fun _ ha => ha x hx)

private def J := Ioo (3 / 16 : ℝ) (5 / 16)
private def R := Ioo (-1 / 8 : ℝ) (5 / 8)

private lemma quarter : (1 / 4 : ℝ) ∈ J := by constructor <;> norm_num

private theorem regular_test {s : ℝ} (hs : 1 / 4 ≤ s) (N : ℕ) :
    Regular J (fun x => clockTest s x N) 1 := by
  apply regular_lift (fun z => clockTest s z N)
  · intro y
    have e : clockTest s (y : ℂ) N = ((clockTest s y N : ℝ) : ℂ) := by
      simp [clockTest]
    rw [e, Complex.ofReal_re]
  intro x hx z hz
  have hp : 0 < s := by linarith
  have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq : ‖z - 1/4‖ ≤ 1/8 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have eq : ‖(x : ℂ) - 1 / 4‖ = |x - 1/4| := by
      rw [show (x : ℂ) - 1/4 = ((x - 1/4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs]
    have h : |x - 1/4| ≤ 1/16 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (norm_sub_le_norm_sub_add_norm_sub z (x : ℂ) (1/4)).trans (by linarith)
  unfold clockTest
  change DifferentiableAt ℂ (fun z => (1 - z / (s : ℂ)) ^ N) z ∧ ‖(1 - z / (s : ℂ)) ^ N‖ ≤ 2
  rw [norm_pow]
  refine ⟨by fun_prop, le_trans (pow_le_one₀ (norm_nonneg _) ?_) (by norm_num)⟩
  rw [show 1 - z / (s : ℂ) = ((s : ℂ) - z)/s by rw [sub_div, div_self hn], norm_div,
    Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_one hp]
  have eq : ‖(s : ℂ) - 1 / 4‖ = s - 1/4 := by
    rw [show (s : ℂ) - 1/4 = ((s - 1/4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hs)]
  exact (norm_sub_le_norm_sub_add_norm_sub (s : ℂ) (1/4) z).trans
    (by rw [eq, norm_sub_rev (1/4 : ℂ) z]; linarith)

private theorem regular_kernel {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Regular R (fun x => clockRadialKernel x r) 1 := by
  apply regular_lift (fun z => clockRadialKernel z r)
  · intro y
    have e : clockRadialKernel (y : ℂ) r = ((clockRadialKernel y r : ℝ) : ℂ) := by
      simp [clockRadialKernel]
    rw [e, Complex.ofReal_re]
  intro x hx z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have ha := (Complex.abs_re_le_norm _).trans hz
  simp only [Complex.sub_re, Complex.ofReal_re] at ha
  have h : 1/2 ≤ ‖1 + z * (r : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [hr.1, hr.2, mul_nonneg (show 0 ≤ z.re + 1/2 by linarith [hx.1,
      (abs_le.mp ha).1]) hr.1.le]
  have hn : 0 < ‖1 + z * (r : ℂ)‖ := by linarith
  have he := norm_pos_iff.mp hn
  unfold clockRadialKernel
  change DifferentiableAt ℂ (fun z => (1 + z * (r : ℂ))⁻¹) z ∧ ‖(1 + z * (r : ℂ))⁻¹‖ ≤ 2
  refine ⟨by fun_prop, ?_⟩
  rw [norm_inv, ← one_div, div_le_iff₀ hn]
  linarith

theorem filter_add {m : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ m f (1/4)) (hg : ContDiffAt ℝ m g (1/4)) :
    clockFilter m (fun x => f x + g x) = clockFilter m f + clockFilter m g := by
  simp only [clockFilter, iteratedDeriv_fun_add hf hg, smul_add]

theorem filter_sub {m : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ m f (1/4)) (hg : ContDiffAt ℝ m g (1/4)) :
    clockFilter m (fun x => f x - g x) = clockFilter m f - clockFilter m g := by
  simp only [clockFilter, iteratedDeriv_fun_sub hf hg, smul_sub]

theorem filter_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    clockFilter m (fun x => c * f x) = c * clockFilter m f := by
  simp only [clockFilter, iteratedDeriv_const_mul_field, smul_eq_mul]
  ring

theorem smooth_deriv {m : ℕ} {f : ℝ → ℝ}
    (h : ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) f (1/4)) :
    ContDiffAt ℝ m (deriv f) (1/4) :=
  h.derivWithin (by simp)

private theorem transform_regular {s : ℝ} (hs : 1/4 ≤ s) (μ : Measure ℕ)
    (h : Integrable (clockTest s (0 : ℝ)) μ) :
    Regular J (fun x => ∫ N, clockTest s x N ∂μ) (∫ N, clockTest s (0 : ℝ) N ∂μ) := by
  apply (integral_regular (I := J) isOpen_Ioo (fun N x => clockTest s x N) h ?_ ?_).1
  · exact ae_of_all _ fun N => by simpa [clockTest] using regular_test hs N
  · exact fun _ _ => (measurable_of_countable _).aestronglyMeasurable

private theorem weighted_filter {μ : Measure ℝ} {w : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (h : ∀ᵐ b ∂μ, Regular J (F b) (F b 0))
    (hi : ∀ x ∈ Icc (0 : ℝ) (1/2), Integrable (fun b => w b * F b x) μ)
    (m : ℕ) :
    let G (x : ℝ) := ∫ b, w b * F b x ∂μ
    (∀ n : ℕ, ContDiffAt ℝ n G (1/4)) ∧
    (Integrable (fun b => w b * clockFilter m (F b)) μ ∧
      (∫ b, w b * clockFilter m (F b) ∂μ) = clockFilter m G) ∧
    (Integrable (fun b => w b * clockFilter m (deriv (F b))) μ ∧
      (∫ b, w b * clockFilter m (deriv (F b)) ∂μ) = clockFilter m (deriv G)) := by
  intro G
  have hi0 := (hi 0 (by constructor <;> norm_num)).norm
  have hh : ∀ᵐ b ∂μ, Regular J (fun x => w b * F b x) ‖w b * F b 0‖ := by
    filter_upwards [h] with b hb
    have hn : 0 ≤ F b 0 := by
      have hp : 0 < D 0 := by norm_num [D]
      exact nonneg_of_mul_nonneg_right
        ((norm_nonneg _).trans (hb 0 _ quarter).2) hp
    rw [norm_mul, Real.norm_of_nonneg hn]
    exact hb.mul _
  obtain ⟨hG, hiter⟩ := integral_regular (I := J) isOpen_Ioo
    (fun b x => w b * F b x) hi0 hh (fun x hx =>
      (hi x ⟨by linarith [hx.1], by linarith [hx.2]⟩).aestronglyMeasurable)
  have aux (n : ℕ) (c : ℝ) :
      Integrable (fun b => w b * (c * iteratedDeriv n (F b) (1/4))) μ ∧
      (∫ b, w b * (c * iteratedDeriv n (F b) (1/4)) ∂μ) = c * iteratedDeriv n G (1/4) := by
    obtain ⟨hu, hv⟩ := hiter n _ quarter
    simp only [iteratedDeriv_const_mul_field] at hu hv
    simp_rw [mul_left_comm (w _) c]
    exact ⟨hu.const_mul c, (integral_const_mul _ _).trans (congrArg (c * ·) hv.symm)⟩
  refine ⟨hG.smooth isOpen_Ioo quarter, aux m _, ?_⟩
  simpa only [clockFilter, smul_eq_mul, iteratedDeriv_succ'] using
    aux (m+1) (((-1 / 4 : ℝ) ^ m) / (m.factorial : ℝ))

theorem wti {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (f : ℝ≥0 → ℝ) :
    F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) f =
      ∫ b in (s : ℝ)..(t : ℝ), flowLambda L b * (flowG L b * chiReal L b) * f b.toNNReal := by
  rw [Auxiliary774.wti_eq_integral hL _ s.coe_nonneg (NNReal.coe_le_coe.mpr hst) (by simpa using ht)]
  exact intervalIntegral.integral_congr fun _ _ => by ring

theorem weight_int {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s) :
    0 < s ∧ 0 < flowLambda L s ∧
    IntervalIntegrable (fun b => flowLambda L b * (flowG L b * chiReal L b))
      volume (s : ℝ) (t : ℝ) := by
  have hs0 : 0 < s := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h, NNReal.coe_zero, Auxiliary774.flowTime_zero] at hs
    have hR := one_le_entryR hL
    unfold entryS0 at hs
    nlinarith
  have hst' := NNReal.coe_le_coe.mpr hst
  have htc : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  refine ⟨hs0, flowLambda_pos hL (NNReal.coe_pos.mpr hs0)
    ((ENNReal.ofReal_le_ofReal hst').trans_lt htc), ContinuousOn.intervalIntegrable ?_⟩
  rw [uIcc_of_le hst']
  exact fun b hb => (Auxiliary743.contAt_integrand hL ((NNReal.coe_pos.mpr hs0).trans_le hb.1)
    ((ENNReal.ofReal_le_ofReal hb.2).trans_lt htc)).continuousWithinAt

theorem transport {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s)
    (m : ℕ) :
    let w (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
    let H (b : ℝ≥0) := (clockHTransform L b : ℝ → ℝ)
    let M (b : ℝ≥0) := (clockMTransform L b : ℝ → ℝ)
    let U (b : ℝ≥0) (z : ℝ) := M b z + deriv (H b) z
    let G (z : ℝ) := ∫ b in (s : ℝ)..(t : ℝ), w b * H b.toNNReal z
    let V (z : ℝ) := ∫ b in (s : ℝ)..(t : ℝ), w b * M b.toNNReal z
    (∀ x ∈ Icc (0 : ℝ) (1/2),
      IntervalIntegrable (fun b => w b * (H b.toNNReal x - clockHProfile x)) volume (s : ℝ) (t : ℝ) ∧
      IntervalIntegrable (fun b => w b * (clockMCirc L b.toNNReal x - clockMCircProfile x))
        volume (s : ℝ) (t : ℝ)) →
    (∀ b ∈ Icc s t, ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) (H b) (1/4) ∧
      ContDiffAt ℝ m (U b) (1/4)) ∧
    (∀ n : ℕ, ContDiffAt ℝ n G (1/4) ∧ ContDiffAt ℝ n V (1/4)) ∧
    IntervalIntegrable (fun b => w b * clockFilter m (U b.toNNReal)) volume (s : ℝ) (t : ℝ) ∧
    (∫ b in (s : ℝ)..(t : ℝ), w b * clockFilter m (U b.toNNReal)) =
      clockFilter m V + clockFilter m (deriv G) ∧
    ∀ x ∈ Icc (0 : ℝ) (1/2),
      IntervalIntegrable (fun b => w b * H b.toNNReal x) volume (s : ℝ) (t : ℝ) ∧
      IntervalIntegrable (fun b => w b * M b.toNNReal x) volume (s : ℝ) (t : ℝ) := by
  intro w H M U G V hi
  obtain ⟨hs0, -, hw⟩ := weight_int hL hst ht hs
  obtain ⟨ε, hε, htst, -⟩ := clock_transport_integrals_contDiff_near_zero L hL s t hs0 hst ht
  have he : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have reg (b : ℝ≥0) (hb : b ∈ Icc s t) :
      Regular J (H b) (H b 0) ∧ Regular J (M b) (M b 0) := by
    have hbc := (ENNReal.coe_le_coe.mpr hb.2).trans_lt ht
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hbc
    have htime := hs.trans (Auxiliary774.flowTime_le_of_le hL s.coe_nonneg
      (NNReal.coe_le_coe.mpr hb.1) hb')
    have hχ : 2 ≤ chiReal L b := by
      rw [← exp_flowTime hb']
      have hR := one_le_entryR hL
      unfold entryS0 at htime
      nlinarith [Real.add_one_le_exp (flowTime L b)]
    have hn : 1 / 4 ≤ clockScale L b := by
      have hh := Auxiliary704.scale_lower hL (hs0.trans_le hb.1) hbc
      apply le_of_mul_le_mul_right _ (by linarith : 0 < chiReal L b)
      linarith
    obtain ⟨hH, hM⟩ := (htst b hb).2.2 0 he
    exact ⟨transform_regular hn _ hH, transform_regular hn _ hM⟩
  have cd (b : ℝ≥0) (hb : b ∈ Icc s t) :
      ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) (H b) (1/4) ∧ ContDiffAt ℝ m (M b) (1/4) :=
    ⟨(reg b hb).1.smooth isOpen_Ioo quarter (m+1), (reg b hb).2.smooth isOpen_Ioo quarter m⟩
  have int (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
      IntervalIntegrable (fun b => w b * H b.toNNReal x) volume (s : ℝ) (t : ℝ) ∧
      IntervalIntegrable (fun b => w b * M b.toNNReal x) volume (s : ℝ) (t : ℝ) := by
    obtain ⟨h1,h2⟩ := hi x hx
    have hH := h1.add (hw.mul_const (clockHProfile x))
    have hC := h2.add (hw.mul_const (clockMCircProfile x))
    simp only [w, ← mul_add, sub_add_cancel, clockMCirc] at hH hC
    exact ⟨hH, by simpa only [← mul_add, sub_add_cancel, H, M] using hC.add hH⟩
  have hst' := NNReal.coe_le_coe.mpr hst
  let μ := volume.restrict (Ioc (s : ℝ) (t : ℝ))
  have mem : ∀ᵐ b ∂μ, b.toNNReal ∈ Icc s t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    have hb₀ := Real.coe_toNNReal b (s.coe_nonneg.trans hb.1.le)
    exact ⟨NNReal.coe_le_coe.mp (by rw [hb₀]; exact hb.1.le),
      NNReal.coe_le_coe.mp (by rw [hb₀]; exact hb.2)⟩
  obtain ⟨hc, -, hd, hd'⟩ := weighted_filter (μ := μ) (w := w)
    (F := fun b => H b.toNNReal) (mem.mono fun b hb => (reg _ hb).1)
    (fun x hx => (intervalIntegrable_iff_integrableOn_Ioc_of_le hst').mp (int x hx).1) m
  obtain ⟨mc, ⟨mi, me⟩, -⟩ := weighted_filter (μ := μ) (w := w)
    (F := fun b => M b.toNNReal) (mem.mono fun b hb => (reg _ hb).2)
    (fun x hx => (intervalIntegrable_iff_integrableOn_Ioc_of_le hst').mp (int x hx).2) m
  have e : (fun b : ℝ => w b * clockFilter m (U b.toNNReal)) =ᵐ[μ]
      (fun b => w b * clockFilter m (M b.toNNReal)) +
      (fun b => w b * clockFilter m (deriv (H b.toNNReal))) := by
    filter_upwards [mem] with b hb
    obtain ⟨h1,h2⟩ := cd _ hb
    simp only [U, filter_add h2 (smooth_deriv h1), mul_add, Pi.add_apply]
  refine ⟨fun b hb => ⟨(cd b hb).1, (cd b hb).2.add (smooth_deriv (cd b hb).1)⟩, ?_,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst').mpr ((mi.add hd).congr e.symm), ?_, int⟩
  · simp only [G, V, intervalIntegral.integral_of_le hst']
    exact fun n => ⟨hc n, mc n⟩
  · simp only [G, V, intervalIntegral.integral_of_le hst']
    exact (integral_congr_ae e).trans ((integral_add mi hd).trans (congrArg₂ (· + ·) me hd'))

private theorem radial {μ : Measure ℝ} [IsFiniteMeasure μ] (hm : ∀ᵐ r ∂μ, r ∈ Ioc (0 : ℝ) 1)
    (w : ℝ → ℝ) (hw : Continuous w) :
    let G x := ∫ r, w r * clockRadialKernel x r ∂μ
    (∀ n : ℕ, ContDiffAt ℝ n G (1/4)) ∧
    (∀ x ∈ R, Integrable (fun r => w r * clockRadialKernel x r) μ ∧
      DifferentiableAt ℝ G x ∧
      Integrable (fun r => w r * deriv (fun y : ℝ => clockRadialKernel y r) x) μ ∧
      deriv G x = ∫ r, w r * deriv (fun y : ℝ => clockRadialKernel y r) x ∂μ) ∧
    ∀ m : ℕ, (∀ r ∈ Ioc (0 : ℝ) 1, clockFilter m (fun x : ℝ => clockRadialKernel x r) =
        clockFilterKernel m r) →
      Integrable (fun r => w r * clockFilterKernel m r) μ ∧
      clockFilter m G = ∫ r, w r * clockFilterKernel m r ∂μ := by
  intro G
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hw.continuousOn
  have hwi : Integrable (fun r => ‖w r‖ * 1) μ := by
    simp only [mul_one]
    exact (integrable_const C).mono' hw.norm.measurable.aestronglyMeasurable
      (hm.mono fun r hr => by simpa using hC r (Ioc_subset_Icc_self hr))
  obtain ⟨h, d⟩ := integral_regular (I := R) isOpen_Ioo
    (fun r x => w r * clockRadialKernel x r) hwi
    (hm.mono fun _ hr => (regular_kernel hr).mul _) (fun x _ => by
      simp only [clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
      exact (hw.measurable.mul (measurable_const.add (measurable_const.mul measurable_id)).inv
        ).aestronglyMeasurable)
  have hq : (1/4 : ℝ) ∈ R := by constructor <;> norm_num
  refine ⟨h.smooth isOpen_Ioo hq, fun x hx => ?_, fun m hf => ?_⟩
  · have h0 := (d 0 x hx).1
    have h1 := d 1 x hx
    have ha := (h 0 x hx).1
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_one, iteratedDeriv_zero] at h0 h1 ha
    exact ⟨h0, ha, h1⟩
  · obtain ⟨hi,he⟩ := d m _ hq
    let c := (-1 / 4 : ℝ) ^ m / (m.factorial : ℝ)
    have e : (fun r => c * iteratedDeriv m (fun x : ℝ => w r * clockRadialKernel x r) (1/4)) =ᵐ[μ]
        (fun r => w r * clockFilterKernel m r) := by
      filter_upwards [hm] with r hr
      rw [← hf r hr, ← filter_mul]
      rfl
    exact ⟨(hi.const_mul c).congr e, (congrArg (c * ·) he).trans
      ((integral_const_mul _ _).symm.trans (integral_congr_ae e))⟩

-- Radial support and finiteness as in ClockStationaryProfileEquations.
private theorem support : ∀ᵐ r ∂clockRadialMeasure, r ∈ Ioc (0 : ℝ) 1 := by
  unfold clockRadialMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr => ⟨hr.1, hr.2.le⟩)

private instance radial_fin : IsFiniteMeasure clockRadialMeasure := by
  unfold clockRadialMeasure
  apply isFiniteMeasure_withDensity_ofReal
  exact (((by fun_prop : Continuous fun r : ℝ => 3 * (1 - r) ^ 2).integrableOn_Icc
    (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self).hasFiniteIntegral

private theorem stationary {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    DifferentiableAt ℝ (clockHProfile : ℝ → ℝ) x ∧
    Integrable (fun r => (1 + 2 * r) * clockRadialKernel x r) clockRadialMeasure ∧
    clockHProfile x + clockMCircProfile x + deriv clockHProfile x =
      ∫ r, (1 + 2 * r) * clockRadialKernel x r ∂clockRadialMeasure := by
  have hx' : x ∈ R := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hi,hd,hj,he⟩ := (radial support (fun _ => 1) continuous_const).2.1 x hx'
  simp only [one_mul] at hi hd hj he
  have hw := ((radial support (fun r => 1 + 2*r) (by fun_prop)).2.1 x hx').1
  refine ⟨hd, hw, ?_⟩
  have e : (fun r => r * (2 * clockRadialKernel x r + clockRadialKernel x r ^ 2)) =ᵐ[clockRadialMeasure]
      fun r => (1 + 2*r) * clockRadialKernel x r - clockRadialKernel x r -
        deriv (fun y : ℝ => clockRadialKernel y r) x := by
    filter_upwards [support] with r hr
    have hn : 1 + x*r ≠ 0 := by nlinarith [mul_nonneg hx.1 hr.1.le]
    have hy : HasDerivAt (fun y : ℝ => 1 + y * r) r x := by
      simpa using ((hasDerivAt_id' x).mul_const r).const_add 1
    simp only [clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
    erw [(hy.inv hn).deriv]
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  unfold clockHProfile clockMCircProfile
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  erw [integral_congr_ae e, integral_sub (hw.sub hi) hj, integral_sub hw hi, he]
  ring

theorem profiles (m : ℕ) {C : ℝ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) 1, clockFilter m (fun x : ℝ => clockRadialKernel x r) =
      clockFilterKernel m r)
    (hi : Integrable (clockFilterKernel m) clockRadialMeasure)
    (hb : (∫ r, clockFilterKernel m r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ)^3) :
    let S (x : ℝ) := clockHProfile x + clockMCircProfile x + deriv clockHProfile x
    ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) (clockHProfile : ℝ → ℝ) (1/4) ∧
    ContDiffAt ℝ m (clockMCircProfile : ℝ → ℝ) (1/4) ∧ ContDiffAt ℝ m S (1/4) ∧
    (∀ x ∈ Icc (0 : ℝ) (1/2), DifferentiableAt ℝ (clockHProfile : ℝ → ℝ) x ∧
      Integrable (fun r => (1 + 2 * r) * clockRadialKernel x r) clockRadialMeasure ∧
      S x = ∫ r, (1 + 2 * r) * clockRadialKernel x r ∂clockRadialMeasure) ∧
    |clockFilter m S| ≤ 3 * C * clockFilterKernel m 1 / (m : ℝ)^3 := by
  intro S
  let A (x : ℝ) := ∫ r, (1 + 2 * r) * clockRadialKernel x r ∂clockRadialMeasure
  have e : S =ᶠ[𝓝 (1 / 4 : ℝ)] A := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1/4)
      (by norm_num : (1/4 : ℝ) < 1/2)] with x hx using (stationary hx).2.2
  have hh (n : ℕ) : ContDiffAt ℝ n (clockHProfile : ℝ → ℝ) (1/4) := by
    simpa only [one_mul, clockHProfile] using! (radial support (fun _ => 1) continuous_const).1 n
  obtain ⟨ha, -, hak⟩ := radial support (fun r => 1 + 2*r) (by fun_prop)
  have hs : ContDiffAt ℝ m S (1/4) := (ha m).congr_of_eventuallyEq e
  refine ⟨hh _, ?_, hs, fun _ hx => stationary hx, ?_⟩
  · apply ((hs.sub (smooth_deriv (hh (m+1)))).sub (hh m)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => by simp [S]
  · obtain ⟨-, hak'⟩ := hak m hf
    have he : clockFilter m S = clockFilter m A :=
      congrArg (((-1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) • ·) (e.iteratedDeriv m).eq_of_nhds
    rw [he, show clockFilter m A = _ from hak', ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul (3 : ℝ)) ?_).trans ?_
    · filter_upwards [support] with r hr
      have hr0 := hr.1
      have hp : 0 ≤ clockFilterKernel m r := by unfold clockFilterKernel; positivity
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) hp
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)

theorem boundary (m : ℕ)
    (hf : ∀ r ∈ Ioc (0 : ℝ) 1, clockFilter m (fun x : ℝ => clockRadialKernel x r) =
      clockFilterKernel m r) :
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) K₁ (1/4) ∧ ContDiffAt ℝ m K₂ (1/4) ∧
    clockFilter m K₂ = clockFilterKappa m := by
  intro K₁ K₂
  have hm : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1), r ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have h := radial hm (fun r => 1-r) (by fun_prop)
  have g := radial hm (fun r => r) continuous_id
  simp only [K₁, K₂, intervalIntegral.integral_of_le zero_le_one, clockFilterKappa]
  refine ⟨contDiffAt_const.mul (h.1 (m+1)), contDiffAt_const.mul (g.1 m), ?_⟩
  rw [filter_mul, (g.2.2 m hf).2]

theorem cast_H (L : ℕ) (b : ℝ≥0) (x : ℝ) :
    clockHTransform L b (x : ℂ) = (clockHTransform L b x : ℝ) := by
  rw [clockHTransform, clockHTransform, ← integral_complex_ofReal]
  simp [clockTest]

theorem cast_M (L : ℕ) (b : ℝ≥0) (x : ℝ) :
    clockMCirc L b (x : ℂ) = (clockMCirc L b x : ℝ) := by
  rw [clockMCirc, clockMCirc, cast_H, Complex.ofReal_sub, clockMTransform, clockMTransform,
    ← integral_complex_ofReal]
  simp [clockTest]

theorem cast_Hp (x : ℝ) : clockHProfile (x : ℂ) = (clockHProfile x : ℝ) := by
  rw [clockHProfile, clockHProfile, ← integral_complex_ofReal]
  simp [clockRadialKernel]

theorem cast_Mp (x : ℝ) : clockMCircProfile (x : ℂ) = (clockMCircProfile x : ℝ) := by
  rw [clockMCircProfile, clockMCircProfile, ← integral_complex_ofReal]
  simp [clockRadialKernel]

theorem cast_K (f : ℝ → ℝ) (x : ℝ) :
    2 * (∫ r in (0 : ℝ)..1, (f r : ℂ) * clockRadialKernel (x : ℂ) r) =
      ((2 * (∫ r in (0 : ℝ)..1, f r * clockRadialKernel x r) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp [clockRadialKernel]

theorem transfer {f : ℝ → ℝ} {F : ℂ → ℂ}
    (he : ∀ x : ℝ, F x = (f x : ℂ))
    (ha : AnalyticAt ℂ F (1/4)) (m : ℕ) :
    |clockFilter m f| ≤ ‖clockFilter m F‖ ∧
    |clockFilter m (deriv f)| ≤ ‖clockFilter m (deriv F)‖ := by
  have ha' : AnalyticAt ℂ F ((1/4 : ℝ) : ℂ) := by push_cast; exact ha
  have h (n : ℕ) : |iteratedDeriv n f (1/4)| ≤ ‖iteratedDeriv n F (1/4)‖ := by
    rw [real_iter (F := F) (fun x => by rw [he, Complex.ofReal_re]) ha']
    push_cast
    exact Complex.abs_re_le_norm _
  simp only [clockFilter, smul_eq_mul, ← iteratedDeriv_succ', abs_mul, norm_mul]
  have hc : |(-1/4 : ℝ)^m / (m.factorial : ℝ)| =
      ‖(-1/4 : ℂ)^m / (m.factorial : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [hc]
  exact ⟨mul_le_mul_of_nonneg_left (h m) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (h (m+1)) (norm_nonneg _)⟩

private theorem filter_deriv_sub {m : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) f (1/4))
    (hg : ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) g (1/4)) :
    clockFilter m (deriv (fun x => f x - g x)) =
      clockFilter m (deriv f) - clockFilter m (deriv g) := by
  simp only [clockFilter, ← iteratedDeriv_succ', iteratedDeriv_fun_sub hf hg, smul_sub]

private theorem filter_deriv_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    clockFilter m (deriv (fun x => c * f x)) = c * clockFilter m (deriv f) := by
  simp only [clockFilter, ← iteratedDeriv_succ', iteratedDeriv_const_mul_field, smul_eq_mul]
  ring

theorem assemble {m : ℕ} {G V H M A B : ℝ → ℝ} (l p q : ℝ)
    (hG : ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) G (1/4))
    (hV : ContDiffAt ℝ m V (1/4))
    (hH : ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) H (1/4))
    (hM : ContDiffAt ℝ m M (1/4))
    (hA : ContDiffAt ℝ (↑(m+1) : WithTop ℕ∞) A (1/4))
    (hB : ContDiffAt ℝ m B (1/4)) :
    let S (x : ℝ) := H x + M x + deriv H x
    let K (x : ℝ) := A x + deriv A x
    let E (x : ℝ) := G x - l * H x - p * A x
    let F (x : ℝ) := V x - G x - l * M x - q * B x
    ContDiffAt ℝ m K (1/4) ∧
    clockFilter m V + clockFilter m (deriv G) -
      (clockFilter m K * p + clockFilter m B * q + l * clockFilter m S) =
      clockFilter m E + clockFilter m F + clockFilter m (deriv E) := by
  intro S K E F
  have ha : ContDiffAt ℝ m A (1/4) := hA.of_le (by exact_mod_cast Nat.le_succ m)
  have hh : ContDiffAt ℝ m H (1/4) := hH.of_le (by exact_mod_cast Nat.le_succ m)
  have hg : ContDiffAt ℝ m G (1/4) := hG.of_le (by exact_mod_cast Nat.le_succ m)
  have c (n : WithTop ℕ∞) (u : ℝ) : ContDiffAt ℝ n (fun _ : ℝ => u) (1/4) := contDiffAt_const
  refine ⟨ha.add (smooth_deriv hA), ?_⟩
  unfold K S E F
  rw [filter_add ha (smooth_deriv hA), filter_add (hh.add hM) (smooth_deriv hH),
    filter_add hh hM, filter_sub (hg.sub ((c _ l).mul hh)) ((c _ p).mul ha),
    filter_sub hg ((c _ l).mul hh),
    filter_sub ((hV.sub hg).sub ((c _ l).mul hM)) ((c _ q).mul hB),
    filter_sub (hV.sub hg) ((c _ l).mul hM), filter_sub hV hg,
    filter_deriv_sub (hG.sub ((c _ l).mul hH)) ((c _ p).mul hA),
    filter_deriv_sub hG ((c _ l).mul hH)]
  simp only [filter_mul, filter_deriv_mul]
  ring

theorem bound_error {m : ℕ} (hm : 1 ≤ m) {r s t A B x c : ℝ}
    (hx : 0 < x) (hr : |r| ≤ 8^m * Real.sqrt (A * (B * x^c)))
    (hs : |s| ≤ 8^m * Real.sqrt (A * (B * x^c)))
    (ht : |t| ≤ 32 * ((m : ℝ)+1) * 8^m * Real.sqrt (A * (B * x^c))) :
    |r + s + t| ≤ 66 * Real.sqrt (A * B) * (m : ℝ) * 8^m * x ^ (c / 2) := by
  have he : Real.sqrt (A * (B * x^c)) = Real.sqrt (A * B) * x ^ (c / 2) := by
    rw [← mul_assoc, Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    ring_nf
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hr hs)) ht).trans ?_)
  rw [he]
  linarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 8^m * (Real.sqrt (A * B) * x ^ (c/2)) by positivity)]

theorem filter_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 (1/4 : ℝ)] g) (m : ℕ) :
    clockFilter m f = clockFilter m g :=
  congrArg (((-1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) • ·) (h.iteratedDeriv m).eq_of_nhds

theorem int_sub {a b : ℝ} {w f : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    (hf : IntervalIntegrable (fun v => w v * f v) volume a b) (p : ℝ) :
    (∫ v in a..b, w v * (f v - p)) =
      (∫ v in a..b, w v * f v) - (∫ v in a..b, w v) * p := by
  simp only [mul_sub, intervalIntegral.integral_sub hf (hw.mul_const p),
    intervalIntegral.integral_mul_const]

theorem int_sub₂ {a b : ℝ} {w f g : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    (hf : IntervalIntegrable (fun v => w v * f v) volume a b)
    (hg : IntervalIntegrable (fun v => w v * g v) volume a b) (p : ℝ) :
    (∫ v in a..b, w v * (f v - g v - p)) =
      (∫ v in a..b, w v * f v) - (∫ v in a..b, w v * g v) - (∫ v in a..b, w v) * p := by
  simp only [mul_sub, intervalIntegral.integral_sub (hf.sub hg) (hw.mul_const p),
    intervalIntegral.integral_sub hf hg, intervalIntegral.integral_mul_const]

end

end Auxiliary706
end Z6
