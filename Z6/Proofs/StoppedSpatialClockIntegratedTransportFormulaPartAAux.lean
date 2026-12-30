module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Assembly.GForcingIdentity
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import all Z6.Proofs.StoppedSpatialClockExactForcing
import all Z6.Proofs.ClockScalarForcingExpansions
import all Z6.Proofs.ClockIntegratedTransportOdeErrorAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux

/-!
# Integrating spatial discrepancies

Convexity of each positive transform bounds its derivative on compact interior intervals.
-/

public section

open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology Interval

namespace Z6.Auxiliary2968

open Z6.TreeWitnesses (Site)

private abbrev Labels := (Finset Site × Finset Bond) × ℕ × Site × Site

private theorem zero_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hu : 0 < cycleUnitU L β 2)
    (hs : Integrable (fun p : Labels => ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 *
      clockTest (clockScale L β) (0 : ℝ) p.2.1) (clockLabelledMeasure L β)) :
    clockX L β (0 : ℝ) - 3 / 20 = spatialClockDiscrepancy L β := by
  have hi := (g_forcing_identity hL hb).2.2.2.1
  have hn := Auxiliary47.lossQDisp_nonneg L β
  have he := Auxiliary750.labelled_test hb hi (fun z => ENNReal.ofReal (‖latticeEuclid z‖ ^ 2))
  simp only [clockTest, zero_div, sub_zero, one_pow, mul_one] at hs
  have hf := hs.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)] at hf
  simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)] at he
  have hq := ENNReal.summable_toReal (he.symm.trans_lt hf).ne
  simp only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (hn _))] at hq
  rw [clockX, (Auxiliary750.sigma_zero hb hi hn hq).2, Auxiliary732.mass_H hb hi hu]
  rfl

private theorem geometric {α : Type} [MeasurableSpace α] {μ : Measure α} {n d : ℝ} (hn : 1 ≤ n) (hd : 0 < d)
    (w : α → ℝ) (N : α → ℕ) (hw : ∀ p, 0 ≤ w p)
    (hi : ∀ z ∈ Icc (0 : ℝ) (1 / 2), Integrable (fun p => w p * clockTest n z (N p)) μ) :
    let F := fun z : ℝ => (∫ p, w p * clockTest n z (N p) ∂μ) / d
    ConvexOn ℝ (Icc 0 (1 / 2)) F ∧
    ∀ z ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ F z ∧ F z ≤ F 0 := by
  intro F
  have hc : ConvexOn ℝ (Icc 0 (1 / 2)) (fun z : ℝ => 1 - z / n) := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination -hab
  have hp (N : ℕ) : ConvexOn ℝ (Icc 0 (1 / 2)) (fun z : ℝ => clockTest n z N) :=
    hc.pow (fun _ hx => sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hn)).2
      (hx.2.trans (by linarith)))) N
  constructor
  · refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hm := hc.1 hx hy ha hb hab
    have h := integral_mono (hi _ hm) (((hi x hx).const_mul a).add ((hi y hy).const_mul b))
      (fun p => by
        have h := mul_le_mul_of_nonneg_left ((hp (N p)).2 hx hy ha hb hab) (hw p)
        simp only [smul_eq_mul, Pi.add_apply, mul_add] at h ⊢
        linarith only [h])
    simp only [Pi.add_apply] at h
    rw [integral_add ((hi x hx).const_mul a) ((hi y hy).const_mul b),
      integral_const_mul, integral_const_mul] at h
    simp only [F, smul_eq_mul, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right h hd.le
  · intro z hz
    have hb := Auxiliary669.clockTest_bounds hn (show z ∈ Ico (0 : ℝ) 1 from ⟨hz.1, by linarith [hz.2]⟩)
    refine ⟨div_nonneg (integral_nonneg fun p => mul_nonneg (hw p) (hb _).1) hd.le,
      div_le_div_of_nonneg_right (integral_mono (hi z hz) (hi 0 (by simp)) ?_) hd.le⟩
    intro p
    exact mul_le_mul_of_nonneg_left (by simpa [clockTest] using (hb (N p)).2) (hw p)

private theorem slope_bound {F : ℝ → ℝ} {r y : ℝ}
    (hc : ConvexOn ℝ (Icc 0 (1 / 2)) F)
    (hm : ∀ z ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ F z ∧ F z ≤ F 0)
    (hr : 0 < r) (hy : y ∈ Ioo r (1 / 2 - r)) (hd : DifferentiableAt ℝ F y) :
    |deriv F y| ≤ F 0 / r := by
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / 2) := by simp
  have h1 : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) := by simp
  have hl := hr.trans hy.1
  have hu : y < 1 / 2 := by linarith [hy.2]
  have h : y ∈ Icc (0 : ℝ) (1 / 2) := ⟨hl.le, hu.le⟩
  refine abs_le.mpr ⟨le_trans ?_ (hc.slope_le_deriv h0 h hl hd),
    (hc.deriv_le_slope h h1 hu hd).trans ?_⟩
  · rw [slope_def_field, sub_zero, ← neg_div]
    refine le_trans (neg_le_neg (div_le_div_of_nonneg_left (hm 0 h0).1 hr hy.1.le)
      |>.trans' (by rw [neg_div])) ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [(hm y h).1]) hl.le
  · rw [slope_def_field]
    exact (div_le_div_of_nonneg_right (by linarith [(hm y h).1, (hm _ h1).2])
      (sub_nonneg.mpr hu.le)).trans (div_le_div_of_nonneg_left (hm 0 h0).1 hr (by linarith [hy.2]))

theorem spatial_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hu : 0 < cycleUnitU L β 2)
    (hx : 0 < xiSqReal L β) (hn : 1 ≤ clockScale L β)
    {M : ℝ} (hs : clockSigma L β (0 : ℝ) ≤ M) (hX : |clockX L β (0 : ℝ)| ≤ M)
    (hi : ∀ z ∈ Icc (0 : ℝ) (1 / 2),
      Integrable (clockTest (clockScale L β) z) (clockH L β) ∧
      Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
        ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 * clockTest (clockScale L β) z p.2.1)
        (clockLabelledMeasure L β))
    (hd : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), DifferentiableAt ℝ (clockSigma L β) z ∧
      DifferentiableAt ℝ (clockHTransform L β) z) :
    clockX L β (0 : ℝ) - 3 / 20 = spatialClockDiscrepancy L β ∧
    (∀ z ∈ Icc (0 : ℝ) (1 / 2), |clockX L β z| ≤ 3 * M) ∧
    ∀ r > (0 : ℝ), ∀ z ∈ Ioo r (1 / 2 - r), |deriv (clockX L β) z| ≤ 3 * M / r := by
  have hS := geometric hn (mul_pos hu hx)
    (fun p : Labels => ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2) (fun p => p.2.1)
    (fun _ => sq_nonneg _) (fun z hz => (hi z hz).2)
  have hH := geometric hn zero_lt_one (μ := clockH L β) (fun _ => 1) id
    (fun _ => zero_le_one) (fun z hz => by simpa using (hi z hz).1)
  simp only [id_eq, one_mul, div_one] at hH
  let S := fun z : ℝ => clockSigma L β z
  let H := fun z : ℝ => clockHTransform L β z
  change ConvexOn ℝ (Icc 0 (1 / 2)) S ∧ ∀ z ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ S z ∧ S z ≤ S 0 at hS
  change S 0 ≤ M at hs
  change |S 0 - 2 * H 0| ≤ M at hX
  have hm : S 0 + 2 * H 0 ≤ 3 * M := by linarith [(abs_le.mp hX).1]
  refine ⟨zero_eq hL hb hu (hi 0 (by simp)).2, ?_, ?_⟩
  · intro z hz
    change |S z - 2 * H z| ≤ _
    have hh : 0 ≤ H z ∧ H z ≤ H 0 := hH.2 z hz
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hS.2 z hz).1, abs_of_nonneg (mul_nonneg zero_le_two hh.1)]
      linarith [(hS.2 z hz).2, hh.2])
  · intro r hr z hz
    obtain ⟨ds, dh⟩ := hd z ⟨hr.trans hz.1, by linarith [hz.2]⟩
    change |deriv (fun z => S z - 2 * H z) z| ≤ _
    have hdX : deriv (fun z => S z - 2 * H z) z = deriv S z - 2 * deriv H z :=
      (ds.hasDerivAt.sub (dh.hasDerivAt.const_mul 2)).deriv
    rw [hdX]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (add_le_add (slope_bound hS.1 hS.2 hr hz ds)
      (mul_le_mul_of_nonneg_left (slope_bound hH.1 hH.2 hr hz dh) zero_le_two)).trans ?_
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hm hr.le

private theorem integrate_deriv {a b z : ℝ} (hab : a ≤ b) (hz : z ∈ Ioo (0 : ℝ) (1 / 2))
    {F G : ℝ → ℝ → ℝ} {D : ℝ → ℝ}
    (hi : ∀ y ∈ Icc (0 : ℝ) (1 / 2), IntervalIntegrable (F y) volume a b)
    (hd : ∀ t ∈ Icc a b, ∀ y ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun y => F y t) (G y t) y)
    (hD : IntervalIntegrable D volume a b)
    (hB : ∀ r > (0 : ℝ), ∀ t ∈ Icc a b, ∀ y ∈ Ioo r (1 / 2 - r), ‖G y t‖ ≤ D t / r) :
    IntervalIntegrable (G z) volume a b ∧
    HasDerivAt (fun y => ∫ t in a..b, F y t) (∫ t in a..b, G z t) z := by
  let r := min z (1 / 2 - z) / 2
  have hr : 0 < r := half_pos (lt_min hz.1 (sub_pos.mpr hz.2))
  have hzr : z ∈ Ioo r (1 / 2 - r) := by
    have h := half_lt_self (lt_min hz.1 (sub_pos.mpr hz.2))
    exact ⟨h.trans_le (min_le_left _ _), by
      have h' : r < 1 / 2 - z := h.trans_le (min_le_right _ _)
      linarith⟩
  have hm (y) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
      AEStronglyMeasurable (F y) (volume.restrict (Ι a b)) :=
    (intervalIntegrable_iff.mp (hi y hy)).aestronglyMeasurable
  have hu (t) (ht : t ∈ Ι a b) : t ∈ Icc a b :=
    Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab] using ht)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (isOpen_Ioo.mem_nhds hzr)
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz) fun y hy => hm y (Ioo_subset_Icc_self hy))
    (hi z (Ioo_subset_Icc_self hz)) ?_
    (ae_of_all _ fun t ht => hB r hr t (hu t ht)) (hD.div_const r)
    (ae_of_all _ fun t ht y hy => hd t (hu t ht) y ⟨hr.trans hy.1, by linarith [hy.2]⟩)
  let q (y t : ℝ) := if y ∈ Ioo (0 : ℝ) (1 / 2) then slope (fun u => F u t) z y else 0
  refine aestronglyMeasurable_of_tendsto_ae (f := q) (𝓝[≠] z) ?_ ?_
  · intro y
    by_cases hy : y ∈ Ioo (0 : ℝ) (1 / 2)
    · simp only [q, hy, slope_def_field]
      exact (intervalIntegrable_iff.mp (((hi y (Ioo_subset_Icc_self hy)).sub
        (hi z (Ioo_subset_Icc_self hz))).div_const _)).aestronglyMeasurable
    · simp only [q, hy]
      exact aestronglyMeasurable_const
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    refine (hd t (hu t ht) z hz).tendsto_slope.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz)] with y hy
    simp only [q, hy, ite_true]

open Auxiliary669

-- Here only separate regularity is available. The derivative majorant comes from convexity.
theorem estimate {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {c : ℝ}
    (hc₁ : c ≤ 1) {B A E M : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E)
    {F : ℝ≥0 → ℝ → ℝ} {P : ℝ → ℝ}
    (hF : ∀ x ∈ Icc (s : ℝ) t, ∀ y ∈ Icc (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (fun u : ℝ => F u.toNNReal y) x ∧ DifferentiableAt ℝ (F x.toNNReal) y)
    (hbound : ∀ x ∈ Icc (s : ℝ) t, ∀ r > (0 : ℝ), ∀ z ∈ Ioo r (1 / 2 - r),
      |deriv (F x.toNNReal) z| ≤ M / r)
    (hP : ∀ y ∈ Icc (0 : ℝ) (1 / 2), DifferentiableAt ℝ P y)
    (hlam : ∀ x ∈ Icc (s : ℝ) t, DifferentiableAt ℝ (flowLambda L) x ∧
      0 < flowLambda L x ∧ flowLambda L x ≤ 1 ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x ∧
      -timeDeriv L (flowLambda L) x ≤ A * flowLambda L x ^ 2)
    (hPow : IntervalIntegrable (fun x => flowLambda L x ^ (1 + c) * (flowG L x * chiReal L x))
      volume (s : ℝ) t)
    (hPowBd : F18.weightedTimeIntegral L (flowTime L s) (flowTime L t)
      (fun x => flowLambda L x ^ c) ≤ flowLambda L s ^ c / (10 * c)) :
    let d := fun (x y : ℝ) => F x.toNNReal y - P y
    let w := fun x => flowLambda L x * (flowG L x * chiReal L x)
    let J := fun y => F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun x => F x y - P y)
    (∀ x ∈ Icc (s : ℝ) t, ∀ z ∈ Icc (0 : ℝ) (1 / 2), |d x z| ≤ B) →
    (∀ z ∈ Ioo (0 : ℝ) (1 / 2), ∀ x ∈ Icc (s : ℝ) t,
      |timeDeriv L (fun y => d y z) x + (1 + z) * (deriv (F x.toNNReal) z - deriv P z) +
        (2 + 2 / z) * d x z - 2 * d x 0 / z| ≤ E * flowLambda L x ^ c) →
    IntervalIntegrable w volume (s : ℝ) t ∧
    (∀ z ∈ Icc (0 : ℝ) (1 / 2), IntervalIntegrable (fun x => w x * d x z) volume (s : ℝ) t) ∧
    ContinuousOn J (Icc 0 (1 / 2)) ∧
    ∀ z ∈ Ioo (0 : ℝ) (1 / 2), DifferentiableAt ℝ J z ∧
      |(1 + z) * deriv J z + (2 + 2 / z) * J z - 2 * J 0 / z| ≤
        (2 * B + (B * A + E) / (10 * c)) * flowLambda L s ^ c := by
  intro d w J mass transport
  let a : ℝ := s
  let b : ℝ := t
  let lam := flowLambda L
  let j := fun x => flowG L x * chiReal L x
  have ht' : ENNReal.ofReal b < criticalIntensity L := by simpa [b] using ht
  have hab : a ≤ b := NNReal.coe_le_coe.mpr hst
  have ha : 0 < a := NNReal.coe_pos.mpr hs
  have hcrit (x : ℝ) (hx : x ∈ Icc a b) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'
  have hj (x : ℝ) (hx : x ∈ Icc a b) : 0 < j x :=
    mul_pos (Auxiliary774.flowG_pos' hL (ha.le.trans hx.1) (hcrit x hx)) (chiReal_pos (hcrit x hx))
  have hw : ContinuousOn w (Icc a b) := fun x hx =>
    (Auxiliary743.contAt_integrand hL (ha.trans_le hx.1) (hcrit x hx)).continuousWithinAt
  have hJ (y : ℝ) : J y = ∫ x in a..b, w x * d x y := by
    rw [show J y = _ from Auxiliary774.wti_eq_integral hL (fun x => F x y - P y) ha.le hab ht']
    exact intervalIntegral.integral_congr fun x _ => by dsimp [w, d]; ring
  have hwi : IntervalIntegrable w volume a b := hw.intervalIntegrable_of_Icc hab
  have hfi (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
      IntervalIntegrable (fun x => w x * F x.toNNReal y) volume a b :=
    (hw.mul (show ContinuousOn (fun x : ℝ => F x.toNNReal y) (Icc a b) from
      fun x hx => (hF x hx y hy).1.continuousAt.continuousWithinAt)).intervalIntegrable_of_Icc hab
  have hi (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
      IntervalIntegrable (fun x => w x * d x y) volume a b := by
    simpa only [d, mul_sub] using (hfi y hy).sub (hwi.mul_const (P y))
  refine ⟨hwi, hi, ?_, ?_⟩
  · have hu (x) (hx : x ∈ Ι a b) : x ∈ Icc a b :=
      Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab] using hx)
    rw [funext hJ]
    intro y hy
    apply intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound_integrable := hwi.norm.mul_const B)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (intervalIntegrable_iff.mp (hi z hz)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ae_of_all _ fun x hx => by
        rw [norm_mul, Real.norm_eq_abs (d x z)]
        exact mul_le_mul_of_nonneg_left (mass x (hu x hx) z hz) (norm_nonneg _)
    · exact ae_of_all _ fun x hx => continuousWithinAt_const.mul
        (((hF x (hu x hx) y hy).2.sub (hP y hy)).continuousAt.continuousWithinAt)
  intro z hz
  have hz' := Ioo_subset_Icc_self hz
  have hmass (x) (hx : x ∈ Icc a b) := mass x hx z hz'
  have htransport (x) (hx : x ∈ Icc a b) := And.intro
    (show DifferentiableAt ℝ (fun y => d y z) x from
      (hF x hx z hz').1.sub (differentiableAt_const _)) (transport z hz x hx)
  obtain ⟨hdi₀, hDJ⟩ := integrate_deriv hab hz
    (G := fun y x => w x * deriv (F x.toNNReal) y) hfi
    (fun x hx y hy => (hF x hx y (Ioo_subset_Icc_self hy)).2.hasDerivAt.const_mul _)
    (hwi.norm.mul_const M) (fun r hr x hx y hy => by
      rw [norm_mul, Real.norm_eq_abs (deriv _ _), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hbound x hx r hr y hy) (norm_nonneg _))
  have hdi : IntervalIntegrable (fun x => w x * (deriv (F x.toNNReal) z - deriv P z))
      volume a b := by
    simpa only [mul_sub] using hdi₀.sub (hwi.mul_const (deriv P z))
  have hJd : HasDerivAt J (∫ x in a..b, w x * (deriv (F x.toNNReal) z - deriv P z)) z := by
    simp only [mul_sub, intervalIntegral.integral_sub hdi₀ (hwi.mul_const (deriv P z)),
      intervalIntegral.integral_mul_const]
    refine (hDJ.sub ((hP z hz').hasDerivAt.const_mul (∫ x in a..b, w x))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    simp only [Pi.sub_apply, hJ, d, mul_sub, intervalIntegral.integral_sub
      (hfi y (Ioo_subset_Icc_self hy)) (hwi.mul_const (P y)), intervalIntegral.integral_mul_const]
  have hiz := hi z hz'
  have hi0 := hi 0 (by simp)
  let D := fun x => (1 + z) * (w x * (deriv (F x.toNNReal) z - deriv P z)) +
    (2 + 2 / z) * (w x * d x z) - (2 / z) * (w x * d x 0)
  let power := fun x => lam x ^ (1 + c) * j x
  let R := fun x => (B * A + E) * power x
  have hDi : IntervalIntegrable D volume a b :=
    ((hdi.const_mul (1 + z)).add (hiz.const_mul (2 + 2 / z))).sub (hi0.const_mul (2 / z))
  have hR : IntervalIntegrable R volume a b := hPow.const_mul _
  have hode : (1 + z) * deriv J z + (2 + 2 / z) * J z - 2 * J 0 / z =
      ∫ x in a..b, D x := by
    rw [hJd.deriv, hJ z, hJ 0]
    unfold D
    rw [intervalIntegral.integral_sub
      ((hdi.const_mul (1 + z)).add (hiz.const_mul (2 + 2 / z))) (hi0.const_mul (2 / z)),
      intervalIntegral.integral_add (hdi.const_mul (1 + z)) (hiz.const_mul (2 + 2 / z))]
    simp only [intervalIntegral.integral_const_mul]
    ring
  refine ⟨hJd.differentiableAt, ?_⟩
  rw [hode]
  let u := fun x => lam x * d x z
  let u' := fun x => deriv lam x * d x z + lam x * deriv (fun y => d y z) x
  have huc : ContinuousOn u (Icc a b) := fun x hx =>
    ((hlam x hx).1.continuousAt.mul (htransport x hx).1.continuousAt).continuousWithinAt
  have hud (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt u (u' x) x :=
    (hlam x (Ioo_subset_Icc_self hx)).1.hasDerivAt.mul
      (htransport x (Ioo_subset_Icc_self hx)).1.hasDerivAt
  have hbound (x : ℝ) (hx : x ∈ Ioo a b) : |u' x + D x| ≤ R x := by
    have hx' := Ioo_subset_Icc_self hx
    have hl := (hlam x hx').2.1
    have htd : |timeDeriv L lam x| ≤ A * lam x ^ 2 := by
      have hneg := Auxiliary774.timeDeriv_neg_of_window hl (hlam x hx').2.2.2.1
      rw [abs_of_neg hneg]
      exact (hlam x hx').2.2.2.2
    let err := timeDeriv L (fun y => d y z) x + (1 + z) * (deriv (F x.toNNReal) z - deriv P z) +
      (2 + 2 / z) * d x z - 2 * d x 0 / z
    have herr : |err| ≤ E * lam x ^ c := (htransport x hx').2
    have he : u' x + D x = timeDeriv L lam x * d x z * j x + w x * err := by
      dsimp only [u', D, err, w]
      rw [deriv_eq_timeDeriv_mul hL lam (ha.trans hx.1) (hcrit x hx'),
        deriv_eq_timeDeriv_mul hL (fun y => d y z) (ha.trans hx.1) (hcrit x hx')]
      dsimp only [lam, j]
      ring
    have hpow : lam x * lam x ^ c = lam x ^ (1 + c) := by
      rw [Real.rpow_add hl, Real.rpow_one]
    have hpow₂ : lam x ^ 2 ≤ lam x ^ (1 + c) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hl (hlam x hx').2.2.1 (by norm_num; linarith)
    have hja := (hj x hx').le
    have hw0 : 0 ≤ w x := mul_nonneg hl.le hja
    rw [he]
    calc
      _ ≤ |timeDeriv L lam x * d x z * j x| + |w x * err| := abs_add_le _ _
      _ ≤ (A * lam x ^ 2 * B) * j x + w x * (E * lam x ^ c) := by
        simp only [abs_mul, abs_of_nonneg hja, abs_of_nonneg hw0]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul htd (hmass x hx') (abs_nonneg _) (by positivity)) hja)
          (mul_le_mul_of_nonneg_left herr hw0)
      _ ≤ R x := by
        dsimp only [R, power]
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₂ hA) hB) hja
        have h2 : w x * (E * lam x ^ c) = E * (lam x ^ (1 + c) * j x) := by
          change lam x * j x * (E * lam x ^ c) = _
          rw [← hpow]
          ring
        rw [h2]
        linarith only [h1]
  have huv := abs_integral_le hab huc hud hDi hR hbound
  have hm := (Auxiliary774.lam_window hL ha.le hab ht' (fun x hx => (hlam x hx).2.1)
    (fun x hx => (hlam x hx).2.2.2.1)).1.antitoneOn
  have hSa := left_mem_Icc.mpr hab
  have hTb := right_mem_Icc.mpr hab
  have hlab := hm hSa hTb hab
  have hll : lam a ≤ lam a ^ c := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (hlam a hSa).2.1 (hlam a hSa).2.2.1 hc₁
  have huB (x : ℝ) (hx : x ∈ Icc a b) (hx' : lam x ≤ lam a) : |u x| ≤ B * lam a ^ c := by
    rw [show u x = lam x * d x z from rfl, abs_mul, abs_of_pos (hlam x hx).2.1]
    simpa only [mul_comm] using
      mul_le_mul (hx'.trans hll) (hmass x hx) (abs_nonneg _) ((hlam a hSa).2.1.le.trans hll)
  have hpower : (∫ x in a..b, power x) ≤ lam a ^ c / (10 * c) := by
    refine le_trans (le_of_eq ?_) hPowBd
    rw [Auxiliary774.wti_eq_integral hL _ ha.le hab ht']
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp only [power, lam, j]
    rw [Real.coe_toNNReal _ (ha.le.trans hx.1), Real.rpow_add (hlam x hx).2.1, Real.rpow_one]
  have hRi : (∫ x in a..b, R x) ≤ (B * A + E) * (lam a ^ c / (10 * c)) := by
    rw [show (∫ x in a..b, R x) = (B * A + E) * ∫ x in a..b, power x from
      intervalIntegral.integral_const_mul _ _]
    exact mul_le_mul_of_nonneg_left hpower (by positivity)
  refine huv.trans ?_
  calc
    _ ≤ B * lam a ^ c + B * lam a ^ c + (B * A + E) * (lam a ^ c / (10 * c)) :=
      add_le_add (add_le_add (huB b hTb hlab) (huB a hSa le_rfl)) hRi
    _ = _ := by ring

/-- Apply the mean value theorem after multiplying the error by the integrating factor. -/
theorem compare {J K : ℝ → ℝ} {E : ℝ}
    (hK : K 0 = 1 ∧ ContinuousWithinAt K (Ici 0) 0 ∧
      ∀ x > 0, HasDerivAt K ((2 * (K 0 - K x) / x - 2 * K x) / (1 + x)) x)
    (hc : ContinuousOn J (Icc 0 (1 / 2)))
    (hd : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), DifferentiableAt ℝ J x ∧
      |(1 + x) * deriv J x + (2 + 2 / x) * J x - 2 * J 0 / x| ≤ E)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :
    |J z - K z * J 0| ≤ E * z := by
  rcases hz.1.eq_or_lt with hz0 | hz0
  · simp [← hz0, hK.1]
  let d (x : ℝ) := J x - K x * J 0
  let g (x : ℝ) := x ^ 2 * d x
  let R (x : ℝ) := (1 + x) * deriv J x + (2 + 2 / x) * J x - 2 * J 0 / x
  have hkc : ContinuousOn K (Icc 0 z) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x; exact hK.2.1.mono Icc_subset_Ici_self
    · exact (hK.2.2 x h).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 z) := (continuousOn_id.pow 2).mul
    ((hc.mono (Icc_subset_Icc_right hz.2)).sub (hkc.mul continuousOn_const))
  have hg (x) (hx : x ∈ Ioo 0 z) : HasDerivAt g (x ^ 2 / (1 + x) * R x) x := by
    have hp := hx.1
    have hs : 0 < 1 + x := by positivity
    have hJ := (hd x ⟨hp, hx.2.trans_le hz.2⟩).1.hasDerivAt
    refine (((hasDerivAt_id' x).pow 2).mul
      (hJ.sub ((hK.2.2 x hp).mul_const (J 0)))).congr_deriv ?_
    simp only [R, hK.1, Pi.pow_apply, Pi.sub_apply]
    field_simp
    ring
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g _ hz0 hgc hg
  have hp := hx.1
  have hr : |R x| ≤ E := (hd x ⟨hp, hx.2.trans_le hz.2⟩).2
  have hb : x ^ 2 / (1 + x) ≤ z ^ 2 :=
    (div_le_self (sq_nonneg _) (by linarith)).trans (pow_le_pow_left₀ hp.le hx.2.le 2)
  have he' : x ^ 2 / (1 + x) * R x = z * d z := by
    rw [he]
    simp only [g, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
    field_simp
  have h := mul_le_mul hb hr (abs_nonneg _) (sq_nonneg z)
  rw [← abs_of_nonneg (show 0 ≤ x ^ 2 / (1 + x) by positivity), ← abs_mul,
    he', abs_mul, abs_of_pos hz0] at h
  apply (mul_le_mul_iff_right₀ hz0).mp
  exact h.trans_eq (by ring)

/-- The profile bound can be chosen before the window supplying differentiability. -/
theorem profile_bound (P : ℝ → ℝ) :
    ∃ B > (0 : ℝ), (∀ y ∈ Icc (0 : ℝ) (1 / 2), DifferentiableAt ℝ P y) →
      ∀ y ∈ Icc (0 : ℝ) (1 / 2), |P y| ≤ B := by
  by_cases h : ∀ y ∈ Icc (0 : ℝ) (1 / 2), DifferentiableAt ℝ P y
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (show ContinuousOn P (Icc 0 (1 / 2)) from
        fun y hy => (h y hy).continuousAt.continuousWithinAt)
    exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), fun _ y hy =>
      (hB y hy).trans (le_max_right _ _)⟩
  · exact ⟨1, zero_lt_one, fun H => (h H).elim⟩

theorem window {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {e c : ℝ}
    (hc₁ : c ≤ 1) (hce : c ≤ e) {B A E M : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E) (hM : 0 ≤ M)
    {P Q K : ℝ → ℝ}
    (hK : K 0 = 1 ∧ ContinuousWithinAt K (Ici 0) 0 ∧
      ∀ x > 0, HasDerivAt K ((2 * (K 0 - K x) / x - 2 * K x) / (1 + x)) x)
    (hP0 : P 0 = 3 / 20)
    (hP : ∀ y ∈ Icc (0 : ℝ) (1 / 2), DifferentiableAt ℝ P y)
    (hPB : ∀ y ∈ Icc (0 : ℝ) (1 / 2), |P y| ≤ B)
    (hQ : ∀ z ∈ Ioo (0 : ℝ) (1 / 2),
      (1 + z) * deriv P z + 2 * P z = 2 * ((P 0 - P z) / z) + Q z)
    (hmass : ∀ x ∈ Icc (s : ℝ) t,
      clockX L x.toNNReal (0 : ℝ) - 3 / 20 = spatialClockDiscrepancy L x.toNNReal ∧
      (∀ z ∈ Icc (0 : ℝ) (1 / 2), |clockX L x.toNNReal z| ≤ 3 * M) ∧
      ∀ r > (0 : ℝ), ∀ z ∈ Ioo r (1 / 2 - r), |deriv (clockX L x.toNNReal) z| ≤ 3 * M / r)
    (hF : ∀ x ∈ Icc (s : ℝ) t, ∀ z ∈ Icc (0 : ℝ) (1 / 2),
      DifferentiableWithinAt ℝ (fun u : ℝ => clockX L u.toNNReal z) (Ici 0) x ∧
      DifferentiableAt ℝ (clockX L x.toNNReal) z ∧
      |timeDeriv L (fun u => clockX L u.toNNReal z) x + (1 + z) * deriv (clockX L x.toNNReal) z +
        2 * clockX L x.toNNReal z - 2 *
          (if z = 0 then -deriv (clockX L x.toNNReal) 0
            else (clockX L x.toNNReal 0 - clockX L x.toNNReal z) / z) - Q z| ≤ E * flowLambda L x ^ e)
    (hlam : ∀ x ∈ Icc (s : ℝ) t, DifferentiableAt ℝ (flowLambda L) x ∧
      0 < flowLambda L x ∧ flowLambda L x ≤ 1 ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x ∧
      -timeDeriv L (flowLambda L) x ≤ A * flowLambda L x ^ 2)
    (hPow : IntervalIntegrable (fun x => flowLambda L x ^ (1 + c) * (flowG L x * chiReal L x))
      volume (s : ℝ) t)
    (hPowBd : F18.weightedTimeIntegral L (flowTime L s) (flowTime L t)
      (fun x => flowLambda L x ^ c) ≤ flowLambda L s ^ c / (10 * c)) :
    let d (z : ℝ) (β : ℝ≥0) := clockX L β z - P z
    let w := fun x => flowLambda L x * (flowG L x * chiReal L x)
    let J := fun z => F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (d z)
    let C := 2 * (3 * M + B) + ((3 * M + B) * A + E) / (10 * c)
    IntervalIntegrable w volume (s : ℝ) t ∧
    IntervalIntegrable (fun x => w x * spatialClockDiscrepancy L x.toNNReal) volume (s : ℝ) t ∧
    J 0 = F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (spatialClockDiscrepancy L) ∧
    ∀ z ∈ Icc (0 : ℝ) (1 / 2), IntervalIntegrable (fun x => w x * d z x.toNNReal) volume (s : ℝ) t ∧
      |J z - K z * J 0| ≤ C * z * flowLambda L s ^ c := by
  intro d w J C
  have h0 : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hD (x) (hx : x ∈ Icc (s : ℝ) t) (z) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :=
    And.intro ((hF x hx z hz).1.differentiableAt (Ici_mem_nhds (h0.trans_le hx.1)))
      (hF x hx z hz).2.1
  obtain ⟨hw, hi, hj, ho⟩ := estimate hL hs hst ht hc₁ (B := 3 * M + B) (by positivity) hA hE
    (F := clockX L) hD (fun x hx => (hmass x hx).2.2) hP hlam hPow hPowBd
    (fun x hx z hz => (abs_sub _ _).trans (add_le_add ((hmass x hx).2.1 z hz) (hPB z hz)))
    (by
      intro z hz x hx
      have h := (hF x hx z (Ioo_subset_Icc_self hz)).2.2
      simp only [hz.1.ne', ite_false] at h
      have hp := Real.rpow_le_rpow_of_exponent_ge (hlam x hx).2.1 (hlam x hx).2.2.1 hce
      refine le_trans (le_of_eq (congrArg abs ?_))
        (h.trans (mul_le_mul_of_nonneg_left hp hE))
      simp only [timeDeriv, derivWithin_sub_const]
      linear_combination -(hQ z hz))
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have he (x) (hx : x ∈ Icc (s : ℝ) t) :
      d 0 x.toNNReal = spatialClockDiscrepancy L x.toNNReal := by
    simp only [d, hP0, (hmass x hx).1]
  refine ⟨hw, (hi 0 (by simp)).congr ?_, ?_, fun z hz => ⟨hi z hz, ?_⟩⟩
  · intro x hx
    rw [uIoc_of_le hst'] at hx
    exact congrArg (w x * ·) (he x (Ioc_subset_Icc_self hx))
  · have htc : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
    unfold J
    rw [Auxiliary774.wti_eq_integral hL _ h0.le hst' htc, Auxiliary774.wti_eq_integral hL _ h0.le hst' htc]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hst'] at hx
    rw [he x hx]
  · exact (compare hK hj ho z hz).trans_eq (by dsimp only [C]; ring)

end Z6.Auxiliary2968
