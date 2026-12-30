module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux
import Z6.Proofs.ClockFilteredExteriorVolumeAndDisplacement
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux

/-!
# Geometric clock correction on a stopped interval

The stopped masses control the analytic transform and give intensity regularity. The scale
consequences control the inverse scale and the decay of the coupling. We integrate signed error
terms using the power integral with absolute coefficients.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Topology

namespace Z6
namespace Auxiliary705
open Set

private lemma geom_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (N : ℕ) :
    N * r ^ (N - 1) * (1 - r) ≤ 1 := by
  have h : (N : ℝ) * r ^ (N - 1) ≤ ∑ k ∈ Finset.range N, r ^ k := by
    simpa using (Finset.sum_le_sum (s := Finset.range N)
      (f := fun _ => r ^ (N-1)) (g := fun k => r ^ k) fun k hk =>
        pow_le_pow_of_le_one hr hr' (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
  apply (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr')).trans
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hr _)

private lemma contraction {n : ℝ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (1/4 : ℂ) (3/16)) :
    ‖1 - z / (n : ℂ)‖ ≤ 1 - (1/16) / n := by
  have hn0 : 0 < n := by linarith
  have hh : 0 ≤ 1 - (1/4 : ℝ) / n := sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [show 1 - z / (n : ℂ) = ((1 - (1/4 : ℝ) / n : ℝ) : ℂ) - (z - 1/4) / n by
    push_cast; ring]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real, Real.norm_of_nonneg hh, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hn0.le]
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right hz.le hn0.le)).trans
  exact le_of_eq (by ring)

private lemma test_bound {n : ℝ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (1/4 : ℂ) (3/16)) (N : ℕ) :
    ((N : ℝ) / n) * ‖1 - z / (n : ℂ)‖ ^ (N-1) ≤ 16 := by
  let r := ‖1 - z / (n : ℂ)‖
  have hn0 : 0 < n := by linarith
  have hr : 0 ≤ r := norm_nonneg _
  have h : (1/16) / n ≤ 1 - r := by linarith only [contraction hn hz]
  have hr' : r ≤ 1 := by linarith [show 0 < (1/16) / n by positivity]
  have hi := (mul_le_mul_of_nonneg_left h
    (show 0 ≤ (N : ℝ) * r ^ (N-1) by positivity)).trans (geom_bound hr hr' N)
  calc
    _ = 16 * ((N : ℝ) * r ^ (N-1) * ((1/16) / n)) := by unfold r; ring
    _ ≤ 16 := by linarith only [hi]

private lemma transform {L : ℕ} {b : ℝ≥0} (hn : 1 ≤ clockScale L b)
    (hm : clockH L b univ < ⊤) {z : ℂ} (hz : z ∈ Metric.ball (1/4 : ℂ) (3/16)) :
    DifferentiableAt ℂ (clockHTransform L b) z ∧
    ‖deriv (clockHTransform L b) z‖ ≤ 16 * clockHTransform L b (0 : ℝ) := by
  let n := clockScale L b
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  let : IsFiniteMeasure (clockH L b) := ⟨hm⟩
  let D (w : ℂ) (N : ℕ) := (N : ℂ) * (1 - w / n) ^ (N-1) * (-(1 / (n : ℂ)))
  have hd (N : ℕ) (w : ℂ) : HasDerivAt (fun y => clockTest n y N) (D w N) w :=
    (((hasDerivAt_id' w).div_const (n : ℂ)).const_sub 1).pow N
  have hD (N : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (1/4 : ℂ) (3/16)) : ‖D w N‖ ≤ 16 := by
    unfold D
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_neg, norm_div, norm_one,
      Complex.norm_of_nonneg hn0.le]
    exact le_trans (le_of_eq (by change _ = (N : ℝ) / n * ‖1 - w / (n : ℂ)‖ ^ (N-1); ring))
      (test_bound hn hw N)
  have hi : Integrable (clockTest n z) (clockH L b) := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun N => ?_)
    simp only [clockTest, RCLike.ofReal_eq_complex_ofReal, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((contraction hn hz).trans
      (sub_le_self _ (div_nonneg (by norm_num) hn0.le)))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := clockTest n) (F' := D) (Metric.isOpen_ball.mem_nhds hz)
    (Eventually.of_forall fun w => (measurable_of_countable _).aestronglyMeasurable)
    hi (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ hD) (integrable_const (16 : ℝ)) (ae_of_all _ fun N w _ => hd N w)).2
  refine ⟨h.differentiableAt, ?_⟩
  change ‖deriv (fun w : ℂ => ∫ N, clockTest n w N ∂clockH L b) z‖ ≤ _
  rw [h.deriv]
  refine (norm_integral_le_of_norm_le (integrable_const (16 : ℝ))
    (ae_of_all _ fun N => hD N z hz)).trans_eq ?_
  simp [clockHTransform, clockTest, mul_comm]

private lemma inside {z : ℂ} (hz : z ∈ Metric.closedBall (1/4 : ℂ) (1/8)) :
    z ∈ Metric.ball (1/4 : ℂ) (3/16) :=
  Metric.closedBall_subset_ball (by norm_num : (1:ℝ)/8 < 3/16) hz

private lemma disk_bound {L : ℕ} {b : ℝ≥0} (hn : 1 ≤ clockScale L b)
    (hm : clockH L b univ < ⊤) {z : ℂ} (hz : z ∈ Metric.closedBall (1/4 : ℂ) (1/8)) :
    ‖z * deriv (clockHTransform L b) z‖ ≤ 16 * clockHTransform L b (0 : ℝ) := by
  have h1 : ‖z‖ ≤ 1 := by
    have : ‖(1/4 : ℂ)‖ = 1/4 := by simp
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (norm_le_norm_sub_add z (1/4)).trans (by linarith)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (transform hn hm (inside hz)).2

private lemma filter_bound {f : ℝ → ℝ} {F : ℂ → ℂ} {B : ℝ}
    (he : f =ᶠ[𝓝 (1/4 : ℝ)] fun y => (F y).re)
    (hd : DifferentiableOn ℂ F (Metric.ball (1/4 : ℂ) (3/16)))
    (hb : ∀ z ∈ Metric.closedBall (1/4 : ℂ) (1/8), ‖F z‖ ≤ B) (m : ℕ) :
    |clockFilter m f| ≤ B * 8 ^ m := by
  have ha : AnalyticAt ℂ F ((1/4 : ℝ) : ℂ) := by
    push_cast
    exact hd.analyticAt (Metric.ball_mem_nhds _ (by norm_num))
  have hc : DiffContOnCl ℂ F (Metric.ball (1/4 : ℂ) (1/32)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact hd.mono (Metric.closedBall_subset_ball (by norm_num))
  have hiter : |iteratedDeriv m f (1/4)| ≤ (m.factorial : ℝ) * B / (1/32)^m := by
    rw [(he.iteratedDeriv m).eq_of_nhds, Auxiliary706.real_iter (F := F) (fun _ => rfl) ha]
    push_cast
    refine (Complex.abs_re_le_norm _).trans
      (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by norm_num) hc ?_)
    exact fun z hz => hb z (Metric.closedBall_subset_closedBall (by norm_num)
      (Metric.sphere_subset_closedBall hz))
  rw [clockFilter, smul_eq_mul, abs_mul]
  apply (mul_le_mul_of_nonneg_left hiter (abs_nonneg _)).trans_eq
  have hfac : (0 : ℝ) < m.factorial := by positivity
  rw [abs_div, abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos hfac, one_div, one_div, inv_pow, inv_pow, div_inv_eq_mul,
    show (32:ℝ)^m = 4^m * 8^m by rw [← mul_pow]; norm_num]
  field_simp

private lemma geometric {L : ℕ} {b : ℝ≥0} (hn : 1 ≤ clockScale L b)
    (hm : clockH L b univ < ⊤) (h0 : clockHTransform L b (0 : ℝ) ≤ 3) (m : ℕ) :
    let g (x : ℝ) := (x / clockScale L b) * deriv (clockHTransform L b : ℝ → ℝ) x
    (∀ x ∈ Ioo (1/8 : ℝ) (3/8), ∀ k : ℕ, ContDiffAt ℝ k g x) ∧
      |clockFilter m g| ≤ 48 * (clockScale L b)⁻¹ * 8^m := by
  intro g
  let H := (clockHTransform L b : ℂ → ℂ)
  let F (z : ℂ) := z / (clockScale L b : ℂ) * deriv H z
  let U := Metric.ball (1/4 : ℂ) (3/16)
  have ha : AnalyticOnNhd ℂ H U := by
    have hd : DifferentiableOn ℂ H U := fun _ hz => (transform hn hm hz).1.differentiableWithinAt
    exact fun _ hz => hd.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hf : AnalyticOnNhd ℂ F U := fun z hz =>
    analyticAt_id.div_const.mul (ha z hz).deriv
  have hxU (x : ℝ) (hx : x ∈ Ioo (1/8 : ℝ) (3/8)) : (x : ℂ) ∈ U := by
    apply inside
    rw [Metric.mem_closedBall, dist_eq_norm,
      show (x : ℂ) - 1/4 = ((x - 1/4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have he (x : ℝ) (hx : x ∈ Ioo (1/8 : ℝ) (3/8)) :
      g =ᶠ[𝓝 x] fun y => (F y).re := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hd : deriv (clockHTransform L b : ℝ → ℝ) y = (deriv H y).re :=
      ((ha _ (hxU y hy)).differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq
        (Eventually.of_forall fun u => by simp [H, Auxiliary706.cast_H])).deriv
    unfold g F
    rw [hd, ← Complex.ofReal_div, Complex.re_ofReal_mul]
  constructor
  · exact fun x hx k => (hf _ (hxU x hx)).contDiffAt.real_of_complex.congr_of_eventuallyEq
      (he x hx)
  · refine filter_bound (he _ (by constructor <;> norm_num)) hf.differentiableOn ?_ m
    intro z hz
    have hn0 := zero_lt_one.trans_le hn
    rw [show F z = z * deriv H z * (clockScale L b : ℂ)⁻¹ by unfold F; ring,
      norm_mul, norm_inv, Complex.norm_of_nonneg hn0.le]
    exact mul_le_mul_of_nonneg_right ((disk_bound hn hm hz).trans (by linarith only [h0]))
      (inv_nonneg.mpr hn0.le)

private lemma meas_deriv {μ : Measure ℝ} {I : Set ℝ} (ho : IsOpen I) (F : ℝ → ℝ → ℝ)
    (h : ∀ y ∈ I, AEStronglyMeasurable (fun b => F b y) μ)
    {x : ℝ} (hx : x ∈ I) (hd : ∀ᵐ b ∂μ, DifferentiableAt ℝ (F b) x) :
    AEStronglyMeasurable (fun b => deriv (F b) x) μ := by
  classical
  let U (y : ℝ) := if y ∈ I then fun b => F b y else fun b => F b x
  have hu (y : ℝ) : AEStronglyMeasurable (U y) μ := by
    unfold U
    split
    · exact h _ (by assumption)
    · exact h _ hx
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] x)
    (f := fun y b => (y - x)⁻¹ * (U y b - F b x))
    (fun y => ((hu y).sub (h x hx)).const_mul _) ?_
  filter_upwards [hd] with b hb
  apply hb.hasDerivAt.tendsto_slope.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
  simp only [slope_def_field, U, ite_eq_left hy, div_eq_inv_mul]

private lemma meas_filter {μ : Measure ℝ} (F : ℝ → ℝ → ℝ)
    (h : ∀ y ∈ Ioo (1/8 : ℝ) (3/8), AEStronglyMeasurable (fun b => F b y) μ)
    (hc : ∀ᵐ b ∂μ, ∀ y ∈ Ioo (1/8 : ℝ) (3/8), ∀ k : ℕ, ContDiffAt ℝ k (F b) y)
    (m : ℕ) : AEStronglyMeasurable (fun b => clockFilter m (F b)) μ := by
  have hm (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (1/8 : ℝ) (3/8)) :
      AEStronglyMeasurable (fun b => iteratedDeriv k (F b) x) μ := by
    induction k generalizing x with
    | zero => simpa using h x hx
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      apply meas_deriv isOpen_Ioo (fun b => iteratedDeriv k (F b)) ih hx
      filter_upwards [hc] with b hb
      have hh := (contDiffWithinAt_univ.mpr (hb x hx (k+1))).differentiableWithinAt_iteratedDerivWithin
        (m := k) (by exact_mod_cast Nat.lt_succ_self k) (by simp)
      simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using hh
  exact (hm m (1/4) (by constructor <;> norm_num)).const_mul _

private lemma meas_geo {L : ℕ} {s t : ℝ≥0} (hs : 0 < s)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hd : ∀ b ∈ Icc s t, ∀ y ∈ Ioo (1/8 : ℝ) (3/8),
      DifferentiableAt ℝ (fun v : ℝ => clockHTransform L v.toNNReal y) b ∧
      DifferentiableAt ℝ (clockHTransform L b) y)
    (m : ℕ) :
    let g (b : ℝ≥0) (x : ℝ) := (x / clockScale L b) * deriv (clockHTransform L b : ℝ → ℝ) x
    (∀ b ∈ Icc s t, ∀ x ∈ Ioo (1/8 : ℝ) (3/8), ∀ k : ℕ, ContDiffAt ℝ k (g b) x) →
    AEStronglyMeasurable (fun v : ℝ => clockFilter m (g v.toNNReal))
      (volume.restrict (Ioc (s : ℝ) t)) := by
  intro g hc
  let μ := volume.restrict (Ioc (s : ℝ) t)
  have hmem (v : ℝ) (hv : v ∈ Ioc (s : ℝ) t) : v.toNNReal ∈ Icc s t := by
    simpa using And.intro (Real.toNNReal_le_toNNReal hv.1.le) (Real.toNNReal_le_toNNReal hv.2)
  have hv0 (v : ℝ) (hv : v ∈ Ioc (s : ℝ) t) : 0 < v := (NNReal.coe_pos.mpr hs).trans hv.1
  have hh (y : ℝ) (hy : y ∈ Ioo (1/8 : ℝ) (3/8)) :
      AEStronglyMeasurable (fun v : ℝ => clockHTransform L v.toNNReal y) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    intro v hv
    have q := (hd _ (hmem v hv) y hy).1
    rw [Real.coe_toNNReal _ (hv0 v hv).le] at q
    exact q.continuousAt.continuousWithinAt
  have hgc : ContinuousOn (fun v : ℝ => flowG L v.toNNReal * chiReal L v.toNNReal)
      (Ioc (s : ℝ) t) := by
    suffices h : ContinuousOn (fun v => flowG L v * chiReal L v) (Ioc (s : ℝ) t) from
      h.congr fun v hv => by rw [Real.coe_toNNReal _ (hv0 v hv).le]
    intro v hv
    have hv' : ENNReal.ofReal v < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hv.2).trans_lt (by simpa using ht)
    exact ((Auxiliary743.contAt_flowG (hv0 v hv) hv').mul
      (Auxiliary743.contAt_chi (hv0 v hv) hv')).continuousWithinAt
  have hn : AEMeasurable (fun v : ℝ => clockScale L v.toNNReal) μ := by
    have hsw : Measurable (fun v : ℝ => switchingFactor L v.toNNReal) := by
      unfold switchingFactor
      fun_prop
    exact (hgc.aestronglyMeasurable measurableSet_Ioc).aemeasurable.div hsw.aemeasurable
  refine meas_filter (μ := μ) (fun v : ℝ => g v.toNNReal) ?_ ?_ m
  · intro x hx
    have hD := meas_deriv isOpen_Ioo (fun v : ℝ => (clockHTransform L v.toNNReal : ℝ → ℝ))
      hh hx ((ae_restrict_mem measurableSet_Ioc).mono fun v hv => (hd _ (hmem v hv) x hx).2)
    exact (aemeasurable_const.div hn).aestronglyMeasurable.mul hD
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun v hv => hc _ (hmem v hv)

private lemma integrate_errors {a b : ℝ} {w l : ℝ → ℝ} (hab : a ≤ b)
    (hw : ∀ x ∈ Icc a b, 0 ≤ w x) (hl : ∀ x ∈ Icc a b, 0 < l x)
    (hp : ∀ e : ℝ, 0 < e →
      IntervalIntegrable (fun x => w x * l x ^ e) volume a b ∧
      (∫ x in a..b, w x * l x ^ e) ≤ l a ^ e / (10 * e))
    (E : List ClockErrorTerm) (m : ℕ) :
    IntervalIntegrable (fun x => w x * clockAdmissibleError E m (l x)) volume a b ∧
    (∫ x in a..b, w x * clockAdmissibleError E m (l x)) ≤
      clockAdmissibleError (E.map fun u =>
        { u with coefficient := |u.coefficient| / (10 * u.exponent.val) }) m (l a) := by
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons u E ih =>
    let e := u.exponent.val
    let p := (m : ℝ) ^ (u.power : ℝ)
    let r := u.base.val ^ m
    have he : 0 < e := u.exponent.property
    have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hr : 0 ≤ r := pow_nonneg (zero_le_one.trans u.base.property) m
    obtain ⟨hi, hbound⟩ := hp e he
    have hnonneg : 0 ≤ ∫ x in a..b, w x * l x ^ e :=
      intervalIntegral.integral_nonneg hab fun x hx =>
        mul_nonneg (hw x hx) (Real.rpow_nonneg (hl x hx).le _)
    have h1 := hi.const_mul (u.coefficient * p * r)
    have h2 := ih.1
    have hsplit : (fun x => w x * clockAdmissibleError (u :: E) m (l x)) =
        fun x => u.coefficient * p * r * (w x * l x ^ e) +
          w x * clockAdmissibleError E m (l x) := by
      funext x
      simp only [clockAdmissibleError, List.map_cons, List.sum_cons, p, r, e]
      ring
    rw [hsplit]
    refine ⟨h1.add h2, ?_⟩
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    simp only [clockAdmissibleError, List.map_cons, List.sum_cons]
    refine add_le_add ?_ ih.2
    calc
      _ ≤ |u.coefficient| * p * r * (l a ^ e / (10 * e)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hp0) hr)
          hbound hnonneg (by positivity)
      _ = _ := by unfold e p r; ring

private lemma errors {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hp : ∀ e : ℝ, 0 < e →
      IntervalIntegrable (fun x => flowLambda L x ^ (1+e) * (flowG L x * chiReal L x))
        volume (s : ℝ) t ∧
      F18.weightedTimeIntegral L (flowTime L s) (flowTime L t)
        (fun b => flowLambda L b ^ e) ≤ flowLambda L s ^ e / (10 * e))
    (E : List ClockErrorTerm) (m : ℕ) :
    let w (x : ℝ) := flowLambda L x * (flowG L x * chiReal L x)
    let err (b : ℝ≥0) := clockAdmissibleError E m (flowLambda L b)
    (∀ x ∈ Icc (s : ℝ) t, 0 ≤ w x) →
    (∀ x ∈ Icc (s : ℝ) t, 0 < flowLambda L x) →
    IntervalIntegrable (fun x => w x * err x.toNNReal) volume (s : ℝ) t ∧
    F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) err ≤
      clockAdmissibleError (E.map fun u =>
        { u with coefficient := |u.coefficient| / (10 * u.exponent.val) }) m (flowLambda L s) := by
  intro w err hw hl
  let l (x : ℝ) := flowLambda L x.toNNReal
  have hab : (s : ℝ) ≤ t := hst
  have hcoe (x : ℝ) (hx : x ∈ Icc (s : ℝ) t) : l x = flowLambda L x := by
    unfold l
    rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hx.1)]
  rw [Auxiliary706.wti hL hst ht, ← hcoe s (left_mem_Icc.mpr hab)]
  apply integrate_errors (l := l) hab hw (fun x hx => by rw [hcoe x hx]; exact hl x hx)
  intro e he
  obtain ⟨hi,hb⟩ := hp e he
  rw [Auxiliary706.wti hL hst ht] at hb
  refine ⟨hi.congr ?_, by rw [hcoe s (left_mem_Icc.mpr hab)]; exact hb⟩
  rw [uIoc_of_le hab]
  intro x hx
  have hx' := Ioc_subset_Icc_self hx
  dsimp only [w]
  rw [hcoe x hx', Real.rpow_add (hl x hx'), Real.rpow_one]
  ring

private lemma weighted_bound {a b B : ℝ} {w f : ℝ → ℝ} (hab : a ≤ b)
    (hw : IntervalIntegrable w volume a b)
    (hw0 : ∀ x ∈ Icc a b, 0 ≤ w x)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hb : ∀ x ∈ Icc a b, |f x| ≤ B) :
    IntervalIntegrable (fun x => w x * f x) volume a b ∧
    |∫ x in a..b, w x * f x| ≤ B * ∫ x in a..b, w x := by
  have h (x : ℝ) (hx : x ∈ Icc a b) : |w x * f x| ≤ B * w x := by
    rw [abs_mul, abs_of_nonneg (hw0 x hx), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb x hx) (hw0 x hx)
  have hi : IntervalIntegrable (fun x => w x * f x) volume a b := by
    apply (hw.const_mul B).mono_fun'
    · rw [uIoc_of_le hab]
      exact hw.aestronglyMeasurable.mul hf
    · rw [uIoc_of_le hab]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (Real.norm_eq_abs _).le.trans (h x (Ioc_subset_Icc_self hx))
  refine ⟨hi, (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab hi.abs (hw.const_mul B) h

private lemma geo_integral {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s)
    {ℓ₀ C A : ℝ} (hC : 48 * ℓ₀ ≤ C)
    (hℓ : F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) ≤ ℓ₀)
    (hn : ∀ b ∈ Icc s t, 1 ≤ clockScale L b ∧ (clockScale L b)⁻¹ ≤ A * flowLambda L s)
    (hm : ∀ b ∈ Icc s t, clockH L b univ < ⊤ ∧ clockHTransform L b (0 : ℝ) ≤ 3)
    (hd : ∀ b ∈ Icc s t, ∀ y ∈ Ioo (1/8 : ℝ) (3/8),
      DifferentiableAt ℝ (fun v : ℝ => clockHTransform L v.toNNReal y) b ∧
      DifferentiableAt ℝ (clockHTransform L b) y)
    (m : ℕ) :
    let w (x : ℝ) := flowLambda L x * (flowG L x * chiReal L x)
    let g (b : ℝ≥0) (x : ℝ) := (x / clockScale L b) * deriv (clockHTransform L b : ℝ → ℝ) x
    let f (b : ℝ≥0) := clockFilter m (g b)
    let S := range (fun b : Icc s t => (clockScale L b.val)⁻¹)
    (∀ x ∈ Icc (s : ℝ) t, 0 ≤ w x) →
    BddAbove S ∧ IntervalIntegrable w volume (s : ℝ) t ∧
    IntervalIntegrable (fun v => w v * f v.toNNReal) volume (s : ℝ) t ∧
    |F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) f| ≤ C * 8^m * sSup S ∧
    sSup S ≤ A * flowLambda L s := by
  intro w g f S hw0
  obtain ⟨hs0, -, hw⟩ := Auxiliary706.weight_int hL hst ht hs
  have hupper : A * flowLambda L s ∈ upperBounds S := by
    rintro _ ⟨b,rfl⟩
    exact (hn _ b.property).2
  have hbd : BddAbove S := ⟨_, hupper⟩
  have hmem (b : ℝ≥0) (hb : b ∈ Icc s t) : (clockScale L b)⁻¹ ∈ S := ⟨⟨b,hb⟩, rfl⟩
  have hstart := left_mem_Icc.mpr hst
  have hpos : 0 ≤ sSup S := (inv_nonneg.mpr (zero_le_one.trans (hn _ hstart).1)).trans
    (le_csSup hbd (hmem s hstart))
  have hgeo (b : ℝ≥0) (hb : b ∈ Icc s t) :=
    geometric (hn b hb).1 (hm b hb).1 (hm b hb).2 m
  have hmeas := meas_geo hs0 ht hd m (fun b hb => (hgeo b hb).1)
  have hbound (x : ℝ) (hx : x ∈ Icc (s : ℝ) t) :
      |f x.toNNReal| ≤ 48 * sSup S * 8^m := by
    have hxt : x.toNNReal ∈ Icc s t := by
      simpa using And.intro (Real.toNNReal_le_toNNReal hx.1) (Real.toNNReal_le_toNNReal hx.2)
    apply (hgeo _ hxt).2.trans
    have hi := le_csSup hbd (hmem _ hxt)
    gcongr
  obtain ⟨hi,habs⟩ := weighted_bound (NNReal.coe_le_coe.mpr hst) hw hw0 hmeas hbound
  refine ⟨hbd, hw, hi, ?_, csSup_le ⟨_, hmem s hstart⟩ hupper⟩
  rw [Auxiliary706.wti hL hst ht]
  simp only [Auxiliary706.wti hL hst ht, mul_one] at hℓ
  calc
    _ ≤ _ := habs
    _ ≤ 48 * sSup S * 8^m * ℓ₀ := mul_le_mul_of_nonneg_left hℓ (by positivity)
    _ = 48 * ℓ₀ * 8^m * sSup S := by ring
    _ ≤ _ := by gcongr

end Auxiliary705

/-- Conditional on the stopped mass, scale and power integral estimates. -/
theorem clock_geometric_derivative_and_integrated_correction_of_inputs
    (h_clock_stopped_masses_and_transport_errors : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
      ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 ∧
        (flowTime L β ≤ T - 1 →
          clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C ∧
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
              |ρ₁| ≤ C * lam ^ c ∧ |ρ₂| ≤ C * lam ^ c))
    (h_clock_stopped_scale_consequences : ∀
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_clock_stopped_coupling_power_integral : ∀
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ (ε : ℝ), 0 < ε → ∀ βs βt : ℝ≥0, βs ≤ βt →
        (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let f : ℝ → ℝ := fun b => flowLambda L b ^ (1 + ε) * (flowG L b * chiReal L b)
        IntervalIntegrable f volume (βs : ℝ) (βt : ℝ) ∧
        F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt)
          (fun b => flowLambda L b ^ ε) ≤ flowLambda L βs ^ ε / (10 * ε))
    (Cb CopAbs : ℝ) (δ M_B c₀ ℓ₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ Eg : List ClockErrorTerm,
      ∀ E : List ClockErrorTerm, ∃ E' : List ClockErrorTerm,
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let ℓ := F18.weightedTimeIntegral L s t (fun _ => 1)
        ℓ ≤ ℓ₀ →
        ∀ m ≥ 3 * q + 10,
          let geo (b : ℝ≥0) (z : ℝ) :=
            (z / clockScale L b) * deriv (clockHTransform L b : ℝ → ℝ) z
          let geoF (b : ℝ≥0) := clockFilter m (geo b)
          let err (b : ℝ≥0) := clockAdmissibleError E m (flowLambda L b)
          let S := Set.range (fun b : Set.Icc βs βt => (clockScale L b.val)⁻¹)
          (∀ b ∈ Set.Icc βs βt,
            let n := clockScale L b
            let H : ℂ → ℂ := clockHTransform L b
            1 ≤ n ∧ clockH L b Set.univ < ⊤ ∧
            ContDiffAt ℝ (m : ℕ) (geo b) (1 / 4) ∧
            ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8),
              DifferentiableAt ℂ H z ∧
              (∀ N : ℕ, ((N : ℝ) / n) * ‖1 - z / (n : ℂ)‖ ^ (N - 1) ≤ C) ∧
              ‖z * deriv H z‖ ≤ C * clockHTransform L b (0 : ℝ)) ∧
          BddAbove S ∧
          IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * geoF b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * err b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          |F18.weightedTimeIntegral L s t geoF| ≤ C * 8 ^ m * sSup S ∧
          C * 8 ^ m * sSup S ≤ clockAdmissibleError Eg m (flowLambda L βs) ∧
          F18.weightedTimeIntegral L s t err ≤ clockAdmissibleError E' m (flowLambda L βs) := by
  -- The geometric and error estimates hold at every filter order.
  obtain ⟨-, -, -⟩ := hq
  obtain ⟨_, _, τ₀, hτ₀, hMass⟩ := h_clock_stopped_masses_and_transport_errors
    Cb CopAbs δ M_B c₀ Ce K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, _, _, hscale⟩ :=
    h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨A, hA, Ls, hScale⟩ := hscale 1
  obtain ⟨Lp, hPow⟩ := h_clock_stopped_coupling_power_integral δ M_B c₀ K K' hc₀ hc₀₁
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, Lm, hMass⟩ := hMass τe hτe hτ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  let C := max 16 (48 * ℓ₀)
  have hC : 16 ≤ C := le_max_left _ _
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hC
  let u : ClockErrorTerm := ⟨C * A, 0, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩⟩
  refine ⟨C, hC0, [u], fun E =>
    ⟨E.map (fun a => { a with coefficient := |a.coefficient| / (10 * a.exponent.val) }),
      max 1 (max ⌈c₀⁻¹ * (A + 1)⌉₊ (max Lm (max Ls Lp))), ?_⟩⟩
  intro L hL T he hstop hv βs βt hst ht hs hT s t weight ℓ hℓ m _hm geo geoF err S
  obtain ⟨hL1, hlarge, hLm, hLs, hLp⟩ :
      1 ≤ L ∧ ⌈c₀⁻¹ * (A + 1)⌉₊ ≤ L ∧ Lm ≤ L ∧ Ls ≤ L ∧ Lp ≤ L := by
    simpa only [max_le_iff] using hL
  have ht' : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using ht
  have hab : (βs : ℝ) ≤ βt := hst
  have window (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) :
      (b : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L ≤ flowTime L b ∧ flowTime L b ≤ T - 1 := by
    have hc := (ENNReal.coe_le_coe.mpr hb.2).trans_lt ht
    exact ⟨hc, hs.trans (Auxiliary774.flowTime_le_of_le hL1 βs.coe_nonneg
      (NNReal.coe_le_coe.mpr hb.1) (by simpa using hc)),
      (Auxiliary774.flowTime_le_of_le hL1 b.coe_nonneg (NNReal.coe_le_coe.mpr hb.2) ht').trans hT⟩
  have point (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) :
      1 ≤ clockScale L b ∧ (clockScale L b)⁻¹ ≤ A * flowLambda L b ∧
      0 < flowLambda L b ∧ 10 * flowLambda L b ^ 2 ≤ -timeDeriv L (flowLambda L) b := by
    obtain ⟨hc, h1, h2⟩ := window b hb
    have h3 := h2.trans (sub_le_self _ zero_le_one)
    obtain ⟨-, -, -, -, hl, hn, hr, -, hd, -, -, hi⟩ := hScale L hLs T he.1 hstop b hc h1 h3
    refine ⟨(Auxiliary698.scales hL1 hA hlarge he.1 hc h1 h3 hl hn hr hi).2, ?_, hl, hd⟩
    rw [Real.rpow_one] at hi
    exact (le_add_of_nonneg_right (inv_nonneg.mpr hr.le)).trans hi
  have realpoint (x : ℝ) (hx : x ∈ Set.Icc (βs : ℝ) βt) :
      0 < flowLambda L x ∧ 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    have hxt : x.toNNReal ∈ Set.Icc βs βt := by
      simpa using And.intro (Real.toNNReal_le_toNNReal hx.1) (Real.toNNReal_le_toNNReal hx.2)
    have h := (point x.toNNReal hxt).2.2
    rwa [Real.coe_toNNReal _ (βs.coe_nonneg.trans hx.1)] at h
  have hanti := (Auxiliary774.lam_window hL1 βs.coe_nonneg hab ht'
    (fun x hx => (realpoint x hx).1) (fun x hx => (realpoint x hx).2)).1.antitoneOn
  have hw0 (x : ℝ) (hx : x ∈ Set.Icc (βs : ℝ) βt) : 0 ≤ weight x := by
    have hc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'
    exact (mul_pos (realpoint x hx).1
      (mul_pos (Auxiliary774.flowG_pos' hL1 (βs.coe_nonneg.trans hx.1) hc) (chiReal_pos hc))).le
  have mass (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) :=
    hMass L hLm T he hstop hv b (window b hb).1 (window b hb).2.1
      ((window b hb).2.2.trans (sub_le_self _ zero_le_one))
  obtain ⟨hbd, hw, hgi, hg, hS⟩ := Auxiliary705.geo_integral hL1 hst ht hs
    (C := C) (A := A) (le_max_right _ _) hℓ (fun b hb =>
      ⟨(point b hb).1, (point b hb).2.1.trans (mul_le_mul_of_nonneg_left
        (hanti (Set.left_mem_Icc.mpr hab) ⟨hb.1, hb.2⟩ hb.1) hA.le)⟩)
    (fun b hb => ⟨(mass b hb).1, (mass b hb).2.1⟩) (by
      intro b hb y hy
      have h := ((mass b hb).2.2 (window b hb).2.2).2.2 y
        (by linarith only [hy.1]) (by linarith only [hy.2])
      exact ⟨h.1, by simpa only [Real.toNNReal_coe] using h.2.2.1⟩) m hw0
  obtain ⟨hei, herr⟩ := Auxiliary705.errors hL1 hst ht
    (fun e he' => hPow L hLp T he.1 hstop e he' βs βt hst ht hs
      (hT.trans (sub_le_self _ zero_le_one))) E m hw0 (fun x hx => (realpoint x hx).1)
  refine ⟨?_, hbd, hw, hgi, hei, hg, ?_, herr⟩
  · intro b hb n H
    have hn := (point b hb).1
    obtain ⟨hm,h0,-⟩ := mass b hb
    refine ⟨hn, hm, (Auxiliary705.geometric hn hm h0 m).1 _ (by constructor <;> norm_num) m, ?_⟩
    intro z hz
    have hz' := Auxiliary705.inside hz
    have hz0 : 0 ≤ clockHTransform L b (0 : ℝ) :=
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (Auxiliary705.transform hn hm hz').2)
        (by norm_num : (0 : ℝ) < 16)
    exact ⟨(Auxiliary705.transform hn hm hz').1, fun N => (Auxiliary705.test_bound hn hz' N).trans hC,
      (Auxiliary705.disk_bound hn hm hz).trans (mul_le_mul_of_nonneg_right hC hz0)⟩
  · refine (mul_le_mul_of_nonneg_left hS (show 0 ≤ C * 8^m by positivity)).trans_eq ?_
    simp [clockAdmissibleError, u]
    ring

end Z6
