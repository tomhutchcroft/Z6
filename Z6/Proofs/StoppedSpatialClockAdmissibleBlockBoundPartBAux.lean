module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import all Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux
import all Z6.Proofs.StoppedSpatialClockMassEquationAux
import all Z6.Proofs.ClockCoupledIntegratedDiscrepancyBoundAux
import all Z6.Proofs.ClockFilterRadialChangeOfVariables
import Z6.Proofs.ClockExteriorDisplacementCapAndTail
import Z6.Proofs.ClockTransportIntegralsContDiffNearZero
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Filtering the integrated spatial clock

Combine the labelled second moment and scalar mass to dominate the derivatives before passing the
filter through the intensity integral.
-/

public section

open Filter MeasureTheory Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff

namespace Z6.Auxiliary2970
open Auxiliary706

noncomputable section

private theorem sub_reg {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Regular J f A) (hg : Regular J g B) :
    Regular J (fun x => f x - g x) (A + B) := by
  intro n x hx
  have eq : iteratedDeriv n (fun y => f y - g y) =ᶠ[𝓝 x]
      fun y => iteratedDeriv n f y - iteratedDeriv n g y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact iteratedDeriv_fun_sub (hf.smooth isOpen_Ioo hy n) (hg.smooth isOpen_Ioo hy n)
  refine ⟨((hf n x hx).1.sub (hg n x hx).1).congr_of_eventuallyEq eq, ?_⟩
  rw [eq.eq_of_nhds, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (hf n x hx).2 (hg n x hx).2)

private abbrev Label := (Finset Site × Finset Bond) × ℕ × Site × Site

private theorem sigma_eq (L : ℕ) (b : ℝ≥0) (z : ℝ) :
    clockSigma L b z = (cycleUnitU L b 2)⁻¹ *
      ∫ p : Label, ‖clockDisplacement L b p.2.2.1 p.2.2.2‖ ^ 2 *
        clockTest (clockScale L b) z p.2.1 ∂clockLabelledMeasure L b := by
  simp only [clockSigma, clockLabelledH, RCLike.ofReal_real_eq_id, id_eq,
    clockDisplacement, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    corrLength_sq, mul_assoc, integral_const_mul, div_eq_inv_mul, mul_inv]

private theorem slice {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb0 : 0 < b)
    (hn : 1 ≤ clockScale L b) (hu : 0 < cycleUnitU L b 2)
    (hi : Integrable (clockTest (clockScale L b) (0 : ℝ)) (clockH L b)) (m : ℕ) :
    let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L b) z N)
    let Y (p : Label) := ‖clockDisplacement L b p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
    let X := (clockX L b : ℝ → ℝ)
    Regular J X (clockSigma L b (0 : ℝ) + 2 * clockHTransform L b (0 : ℝ)) ∧
    |clockFilter m X| ≤ (∫ N, W N ∂clockK L b) +
      (∫ p, Y p ∂clockLabelledMeasure L b) / cycleUnitU L b 2 + 2 * (∫ N, W N ∂clockH L b) := by
  intro W Y X
  let a (p : Label) := ‖clockDisplacement L b p.2.2.1 p.2.2.2‖ ^ 2
  let S (z : ℝ) := ∫ p, a p * clockTest (clockScale L b) z p.2.1 ∂clockLabelledMeasure L b
  let H := (clockHTransform L b : ℝ → ℝ)
  let u := (cycleUnitU L b 2)⁻¹
  have ha : Integrable a (clockLabelledMeasure L b) := by
    simpa only [a, clockDisplacement, norm_smul, mul_pow, Auxiliary783.displacement] using
      ((Auxiliary783.path_moment hL hb (NNReal.coe_pos.mpr hb0)).1.const_mul (‖(corrLength L b)⁻¹‖^2))
  have hn' : 1/4 ≤ clockScale L b := by linarith
  have hs : Regular J S (∫ p, a p ∂clockLabelledMeasure L b) := by
    refine (integral_regular (I := J) isOpen_Ioo
      (fun p z => a p * clockTest (clockScale L b) z p.2.1) ha ?_ ?_).1
    · exact ae_of_all _ fun p => by
        simpa only [Real.norm_of_nonneg (show 0 ≤ a p from sq_nonneg _), mul_one] using
          (regular_test hn' p.2.1).mul (a p)
    · exact fun _ _ => (measurable_of_countable _).aestronglyMeasurable
  have hh : Regular J H (H 0) := transform_regular hn' _ hi
  have he : X = fun z => u * S z - 2 * H z :=
    funext fun z => congrArg (· - 2 * H z) (sigma_eq L b z)
  rw [he]
  constructor
  · simpa only [sigma_eq, clockTest, zero_div, sub_zero, one_pow, mul_one,
      Real.norm_of_nonneg (show 0 ≤ u from inv_nonneg.mpr hu.le),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), a, u, H, S] using
      sub_reg (hs.mul u) (hh.mul 2)
  have es : clockFilter m S = ∫ p, Y p ∂clockLabelledMeasure L b :=
    (Auxiliary708.filter_integral hn m a (fun p => p.2.1) ha).2
  have eh : clockFilter m H = ∫ N, W N ∂clockH L b := by
    have h1 : Integrable (fun _ => (1 : ℝ)) (clockH L b) := by
      exact hi.congr (ae_of_all _ fun N => by simp [clockTest])
    simpa only [one_mul] using!
      (Auxiliary708.filter_integral hn m _ (fun N => N) h1).2
  rw [filter_sub ((hs.mul u).smooth isOpen_Ioo quarter m)
    ((hh.mul 2).smooth isOpen_Ioo quarter m), filter_mul, filter_mul, es, eh]
  have hw (N) : 0 ≤ W N := Auxiliary708.filter_nonneg hn m N
  have hy : 0 ≤ ∫ p, Y p ∂clockLabelledMeasure L b :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (hw _)
  have ht : 0 ≤ ∫ N, W N ∂clockH L b := integral_nonneg hw
  have hk : 0 ≤ ∫ N, W N ∂clockK L b := integral_nonneg hw
  rw [div_eq_inv_mul]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hu.le) hy), abs_of_nonneg (by positivity)]
  exact add_le_add_left (le_add_of_nonneg_left hk) _

private theorem stationary_bound {m : ℕ} {A : ℝ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) 1, clockFilter m (fun x : ℝ => clockRadialKernel x r) =
      clockFilterKernel m r)
    (hi : Integrable (clockFilterKernel m) clockRadialMeasure)
    (hb : (∫ r, clockFilterKernel m r ∂clockRadialMeasure) ≤ A) :
    ∃ S : ℝ → ℝ, (∀ z (hz : F22.IsRadialClockParameter z),
      S z = stationarySpatialClockProfile z hz) ∧
      ContDiffAt ℝ m S (1/4) ∧ |clockFilter m S| ≤ A := by
  let v (r : ℝ) := r * (1 + 2*r) / 3
  let : IsFiniteMeasure clockRadialMeasure := Auxiliary706.radial_fin
  obtain ⟨hd, -, he⟩ := Auxiliary706.radial Auxiliary706.support v (by unfold v; fun_prop)
  refine ⟨_, ?_, hd m, ?_⟩
  · intro z hz
    rw [Auxiliary677.radial_integral, stationarySpatialClockProfile, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [v, clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
    ring
  · rw [(he m hf).2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi ?_).trans hb
    filter_upwards [Auxiliary706.support] with r hr
    have hr0 := hr.1
    have hp : 0 ≤ clockFilterKernel m r := by unfold clockFilterKernel; positivity
    have hv : 0 ≤ v r := by unfold v; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hv hp)]
    exact mul_le_of_le_one_left hp (by unfold v; nlinarith [hr.2])

private theorem integrate_filter {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) (hw0 : ∀ y ∈ Icc a b, 0 ≤ w y)
    (hB : IntervalIntegrable (fun y => w y * B y) volume a b)
    (hX : ∀ z ∈ Icc (0 : ℝ) (1/2), IntervalIntegrable (fun y => w y * X y z) volume a b)
    (hr : ∀ y ∈ Icc a b, Regular J (X y) (B y))
    {m : ℕ} {A : ℝ} (hA : ∀ y ∈ Icc a b, |clockFilter m (X y)| ≤ A) :
    let G (z : ℝ) := ∫ y in a..b, w y * X y z
    ContDiffAt ℝ m G (1/4) ∧ |clockFilter m G| ≤ (∫ y in a..b, w y) * A := by
  intro G
  let μ := volume.restrict (Ioc a b)
  have reg : ∀ᵐ y ∂μ, Regular J (fun z => w y * X y z) (w y * B y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy' := Ioc_subset_Icc_self hy
    simpa only [Real.norm_of_nonneg (hw0 y hy')] using (hr y hy').mul (w y)
  obtain ⟨hg, he⟩ := integral_regular (I := J) isOpen_Ioo (fun y z => w y * X y z)
    hB.1 reg (fun z hz => (hX z ⟨by linarith [hz.1], by linarith [hz.2]⟩).1.aestronglyMeasurable)
  simp only [G, intervalIntegral.integral_of_le hab]
  refine ⟨hg.smooth isOpen_Ioo quarter m, ?_⟩
  rw [clockFilter, smul_eq_mul, (he m _ quarter).2, ← integral_const_mul,
    ← integral_mul_const, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hw.1.mul_const A)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy' := Ioc_subset_Icc_self hy
  rw [iteratedDeriv_const_mul_field, mul_left_comm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hw0 y hy')]
  exact mul_le_mul_of_nonneg_left (hA y hy') (hw0 y hy')

/-- Uniform cost of division by the boundary coefficient on a single error term. -/
@[expose] def liftShape (p : ℝ≥0 × Ici (1 : ℝ) × Ioi (0 : ℝ)) :
    ℝ≥0 × Ici (1 : ℝ) × Ioi (0 : ℝ) :=
  (p.1 + 1, ⟨5 * (p.2.1 : ℝ), show (1 : ℝ) ≤ 5 * (p.2.1 : ℝ) from
    le_trans (by norm_num : (1:ℝ) ≤ 5) (le_mul_of_one_le_right (by norm_num) p.2.1.property)⟩, p.2.2)

@[expose] def liftTerm (D : ℝ) (e : ClockErrorTerm) : ClockErrorTerm :=
  let p := liftShape (e.power, e.base, e.exponent)
  ⟨3 * D * e.coefficient, p.1, p.2.1, p.2.2⟩

private theorem lift_eval (D : ℝ) (E : List ClockErrorTerm) (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    clockAdmissibleError (E.map (liftTerm D)) m x =
      3 * (m : ℝ) * 5 ^ m * (D * clockAdmissibleError E m x) := by
  have hp : (m : ℝ) ≠ 0 := by positivity
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons e E ih =>
    simp only [List.map_cons, clockAdmissibleError, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [liftTerm, liftShape, NNReal.coe_add, NNReal.coe_one, Real.rpow_add_one hp, mul_pow]
    ring

theorem err_mono {E : List ClockErrorTerm} (hE : ∀ e ∈ E, 0 ≤ e.coefficient)
    (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    0 ≤ clockAdmissibleError E m x ∧
      clockAdmissibleError E m x ≤ clockAdmissibleError E m y := by
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons e E ih =>
    obtain ⟨ha,hb⟩ := ih (fun a h => hE a (List.mem_cons_of_mem e h))
    have he := hE e (by simp)
    have hp : 0 ≤ (e.base : ℝ) := zero_le_one.trans e.base.property
    simp only [clockAdmissibleError, List.map_cons, List.sum_cons] at ha hb ⊢
    exact ⟨add_nonneg (by positivity) ha, add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hy (le_of_lt e.exponent.property)) (by positivity)) hb⟩

theorem window {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s)
    {δ M T : ℝ} (htT : flowTime L t ≤ T) (hstop : ClockStoppedBounds L δ M (entryS0 L) T) :
    ∀ b ∈ Icc s t, (b : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L ≤ flowTime L b ∧
      flowTime L b ≤ T ∧ flowLambda L b ≤ flowLambda L s := by
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hs0 := NNReal.coe_pos.mpr (weight_int hL hst ht hs).1
  have hI (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      ENNReal.ofReal x < criticalIntensity L ∧ entryS0 L ≤ flowTime L x ∧
      flowTime L x ≤ T ∧ 0 < flowLambda L x := by
    have hc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'
    have hp := hs0.trans_le hx.1
    exact ⟨hc, hs.trans (Auxiliary774.flowTime_le_of_le hL hs0.le hx.1 hc),
      (Auxiliary774.flowTime_le_of_le hL hp.le hx.2 ht').trans htT, flowLambda_pos hL hp hc⟩
  have hd (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    obtain ⟨hc, h1, h2, hp⟩ := hI x hx
    have hb := (hstop.1.2.2.2 x (hs0.le.trans hx.1) hc h1 h2).2.2.1
    have h3 : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 ≤ -10 := by
      linarith [(abs_le.mp hb).2, hstop.1.2.1]
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  have le := NNReal.coe_le_coe.mpr hst
  have ha := (Auxiliary774.lam_window hL hs0.le le ht' (fun x hx => (hI x hx).2.2.2) hd).1
  intro b hb
  have hr : (b : ℝ) ∈ Icc (s : ℝ) (t : ℝ) :=
    ⟨NNReal.coe_le_coe.mpr hb.1, NNReal.coe_le_coe.mpr hb.2⟩
  obtain ⟨hc,h1,h2,-⟩ := hI b hr
  exact ⟨by simpa using hc, h1, h2, ha.antitoneOn (left_mem_Icc.mpr le) hr hr.1⟩

private theorem divide {m : ℕ} (hm : 1 ≤ m) {κ F A R d : ℝ}
    (hF : F = 4/5 * (1/5)^m) (hk : 8*F / (5*((m:ℝ)+2)) ≤ κ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hd : |κ*d| ≤ A*F/(m:ℝ)^3 + R) :
    |d| ≤ 3 * A * (m:ℝ)^(-(2:ℤ)) + 3 * (m:ℝ) * 5^m * R := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hf : 0 < F := by rw [hF]; positivity
  have hl : F / (2*(m:ℝ)) ≤ κ := by
    apply le_trans _ hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hf.le]
  have hk0 : 0 < κ := lt_of_lt_of_le (by positivity) hl
  rw [abs_mul, abs_of_pos hk0] at hd
  have he : 1 / F = 5 / 4 * 5^m := by
    rw [hF, one_div, mul_inv, ← inv_pow]
    norm_num
  calc
    _ ≤ (A*F/(m:ℝ)^3 + R) / (F/(2*(m:ℝ))) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hd
    _ = 2 * A * (m:ℝ)^(-(2:ℤ)) + 2 * (m:ℝ) * (1 / F) * R := by
      rw [zpow_neg, zpow_ofNat]
      field_simp
    _ ≤ _ := by
      rw [he, zpow_neg, zpow_ofNat]
      exact add_le_add (by gcongr; norm_num) (by
        rw [show 2 * (m:ℝ) * (5 / 4 * 5 ^ m) = 5/2 * (m:ℝ) * 5^m by ring]
        gcongr
        norm_num)

/-- Filtering the weighted integral, including the subtraction of the stationary law. -/
theorem integrated {L m : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s)
    {E : ℂ → ℂ} {d A R : ℝ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) 1, clockFilter m (fun x : ℝ => clockRadialKernel x r) =
      clockFilterKernel m r)
    (hi : Integrable (clockFilterKernel m) clockRadialMeasure)
    (hb : (∫ r, clockFilterKernel m r ∂clockRadialMeasure) ≤ R)
    (hpoint : ∀ b ∈ Icc s t, 1 ≤ clockScale L b ∧ 0 < cycleUnitU L b 2 ∧
      let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L b) z N)
      let Y (p : (Finset Site × Finset Bond) × ℕ × Site × Site) :=
        ‖clockDisplacement L b p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
      (∫ N, W N ∂clockK L b) + (∫ p, Y p ∂clockLabelledMeasure L b) / cycleUnitU L b 2 +
        2 * (∫ N, W N ∂clockH L b) ≤ A) :
    let w (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
    let K (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let ell := F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1)
    (∀ z ∈ Icc (0 : ℝ) (1/2), ∃ hz : F22.IsRadialClockParameter z,
      let f (b : ℝ≥0) := clockX L b z - stationarySpatialClockProfile z hz
      IntervalIntegrable (fun b => w b * f b.toNNReal) volume (s : ℝ) (t : ℝ) ∧
      (E z).re = F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) f - K z * d) →
    ContDiffAt ℝ m K (1/4) → clockFilterKappa m = clockFilter m K →
    0 ≤ ell ∧ |clockFilterKappa m * d| ≤ ell * (A + R) +
      |clockFilter m (fun z : ℝ => (E z).re)| := by
  intro w K ell hreal hK hκ
  obtain ⟨S, hS, hSd, hSf⟩ := stationary_bound hf hi hb
  obtain ⟨hs0, -, hw⟩ := weight_int hL hst ht hs
  have le := NNReal.coe_le_coe.mpr hst
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have he : ell = ∫ b in (s : ℝ)..(t : ℝ), w b :=
    Auxiliary774.wti_one_eq_integral hL s.coe_nonneg le ht'
  have hw0 (b : ℝ) (hb : b ∈ Icc (s : ℝ) (t : ℝ)) : 0 ≤ w b := by
    have hc := (ENNReal.ofReal_le_ofReal hb.2).trans_lt ht'
    exact mul_nonneg (flowLambda_pos hL ((NNReal.coe_pos.mpr hs0).trans_le hb.1) hc).le
      (mul_nonneg (flowG_nonneg hc) (chiReal_pos hc).le)
  have hell : 0 ≤ ell := by rw [he]; exact intervalIntegral.integral_nonneg le hw0
  let X (b z : ℝ) := clockX L b.toNNReal z
  let B (b : ℝ) := clockSigma L b.toNNReal (0 : ℝ) + 2 * clockHTransform L b.toNNReal (0 : ℝ)
  let G (z : ℝ) := ∫ b in (s : ℝ)..(t : ℝ), w b * X b z
  have hx (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1/2)) :
      IntervalIntegrable (fun b => w b * X b z) volume (s : ℝ) (t : ℝ) := by
    obtain ⟨h, hi, -⟩ := hreal z hz
    simpa only [mul_sub, sub_add_cancel, X, w] using
      hi.add (hw.mul_const (stationarySpatialClockProfile z h))
  obtain ⟨ε,hε,htest,-,-,hH,-⟩ := clock_transport_integrals_contDiff_near_zero L hL s t hs0 hst ht
  have h0 : (0:ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hB : IntervalIntegrable (fun b => w b * B b) volume (s : ℝ) (t : ℝ) := by
    have hHi : IntervalIntegrable (fun b => w b * clockHTransform L b.toNNReal (0 : ℝ))
        volume (s : ℝ) (t : ℝ) := by
      simpa only [mul_sub, sub_add_cancel, w] using
        (hH 0 h0).1.add (hw.mul_const (clockHProfile (0 : ℝ)))
    apply ((hx 0 (by constructor <;> norm_num)).add (hHi.const_mul 4)).congr_ae
    exact ae_of_all _ fun b => by simp only [B, X, clockX]; ring
  have hslice (b : ℝ) (hb : b ∈ Icc (s : ℝ) (t : ℝ)) :
      Regular J (X b) (B b) ∧ |clockFilter m (X b)| ≤ A := by
    have hmem : b.toNNReal ∈ Icc s t := by
      simpa using And.intro (Real.toNNReal_le_toNNReal hb.1) (Real.toNNReal_le_toNNReal hb.2)
    obtain ⟨hn,hu,hbnd⟩ := hpoint _ hmem
    obtain ⟨hr, hval⟩ := slice hL ((ENNReal.coe_le_coe.mpr hmem.2).trans_lt ht)
      (hs0.trans_le hmem.1) hn hu ((htest _ hmem).2.2 0 h0).1 m
    exact ⟨hr, hval.trans hbnd⟩
  obtain ⟨hg, hg'⟩ := integrate_filter le hw hw0 hB hx
    (fun b h => (hslice b h).1) (fun b h => (hslice b h).2)
  change |clockFilter m G| ≤ _ at hg'
  rw [← he] at hg'
  have eq : (fun z : ℝ => (E z).re) =ᶠ[𝓝 (1/4 : ℝ)]
      fun z => G z - ell * S z - d * K z := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1/4)
      (by norm_num : (1/4 : ℝ) < 1/2)] with z hz
    obtain ⟨h, -, heq⟩ := hreal z hz
    rw [heq, wti hL hst ht, hS z h, he, mul_comm d]
    exact congrArg (· - K z * d) (int_sub hw (hx z hz) (stationarySpatialClockProfile z h))
  refine ⟨hell, ?_⟩
  have hS' : ContDiffAt ℝ m (fun z => ell * S z) (1/4) := contDiffAt_const.mul hSd
  have hK' : ContDiffAt ℝ m (fun z => d * K z) (1/4) := contDiffAt_const.mul hK
  change ContDiffAt ℝ m G (1/4) at hg
  rw [filter_congr eq m, filter_sub (hg.sub hS') hK',
    filter_sub hg hS', filter_mul, filter_mul, ← hκ, mul_comm d]
  have h1 := (abs_sub (clockFilter m G) (ell * clockFilter m S)).trans
    (add_le_add hg' (show |ell * clockFilter m S| ≤ ell * R by
      rw [abs_mul, abs_of_nonneg hell]; exact mul_le_mul_of_nonneg_left hSf hell))
  rw [mul_add]
  have h2 := abs_sub (clockFilter m G - ell * clockFilter m S)
    (clockFilter m G - ell * clockFilter m S - clockFilterKappa m * d)
  rw [sub_sub_cancel] at h2
  exact h2.trans (add_le_add h1 le_rfl)

@[expose] def analyticTerm (C ℓ₀ c : ℝ) (hc : 0 < c) : ClockErrorTerm :=
  ⟨Real.sqrt (C * ℓ₀ * C), 0, ⟨8, by norm_num⟩, ⟨c/2, half_pos hc⟩⟩

theorem analytic_bound {E : ℂ → ℂ} {m : ℕ} {x c C ℓ₀ : ℝ} (hx : 0 < x)
    (hc : 0 < c) (hC : 0 < C) (hl : 0 < ℓ₀) (hm : 1 ≤ m) :
    let D := Metric.closedBall (1/4 : ℂ) (1/8)
    AnalyticOnNhd ℂ E D → (∀ z ∈ D, ‖E z‖ ≤ C * ℓ₀) →
    (∀ z ∈ Icc (0 : ℝ) (1/2), ‖E z‖ ≤ C * z * x ^ c) →
    (∀ (F : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ F D →
      (∀ z ∈ D, ‖F z‖ ≤ M) →
      (∀ y ∈ Icc (1/8 : ℝ) (3/8), ‖F y‖ ≤ ε) →
      ∀ n : ℕ, 1 ≤ n →
      ‖clockFilter n F‖ ≤ 8^n * Real.sqrt (M*ε) ∧
      ‖clockFilter n (deriv F)‖ ≤ 32 * ((n : ℝ)+1) * 8^n * Real.sqrt (M*ε)) →
    |clockFilter m (fun z : ℝ => (E z).re)| ≤
      clockAdmissibleError [analyticTerm C ℓ₀ c hc] m x := by
  intro D ha hd hr tr
  have hh (z : ℝ) (hz : z ∈ Icc (1/8 : ℝ) (3/8)) : ‖E z‖ ≤ C * x^c := by
    apply (hr z ⟨by linarith [hz.1], by linarith [hz.2]⟩).trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le (by linarith [hz.2]))
      (by positivity)
  have h := (tr E _ _ ha hd hh m hm).1
  have ht : AnalyticAt ℂ E ((1/4 : ℝ) : ℂ) := by
    push_cast
    exact ha _ (Metric.mem_closedBall_self (by norm_num))
  have hu : |clockFilter m (fun z : ℝ => (E z).re)| ≤ ‖clockFilter m E‖ := by
    simp only [clockFilter, smul_eq_mul, abs_mul, norm_mul]
    rw [real_iter (F := E) (fun _ => rfl) ht]
    have he : |(-1/4 : ℝ)^m / (m.factorial : ℝ)| =
        ‖(-1/4 : ℂ)^m / (m.factorial : ℂ)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    rw [he]
    push_cast
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
  refine (hu.trans h).trans_eq ?_
  simp only [clockAdmissibleError, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, analyticTerm, NNReal.coe_zero, Real.rpow_zero, mul_one]
  rw [← mul_assoc (C * ℓ₀), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ c),
    ← Real.rpow_mul hx.le, show c * (1/2) = c/2 by ring]
  ring

theorem conclude {m : ℕ} (hm : 1 ≤ m) {x ell ℓ₀ C R d : ℝ} (hC : 0 < C)
    {Q : List ClockErrorTerm} {a : ClockErrorTerm}
    (hk : 8 * clockFilterKernel m 1 / (5 * ((m : ℝ) + 2)) ≤ clockFilterKappa m)
    (hQ : 0 ≤ clockAdmissibleError Q m x) (ha : 0 ≤ clockAdmissibleError [a] m x)
    (h0 : 0 ≤ ell) (hl : ell ≤ ℓ₀)
    (hd : |clockFilterKappa m * d| ≤ ell * (R + clockAdmissibleError Q m x) +
      clockAdmissibleError [a] m x)
    (he : R = C * clockFilterKernel m 1 / (m:ℝ)^3) :
    |d| ≤ 3 * C * ell * (m:ℝ)^(-(2:ℤ)) +
      clockAdmissibleError (liftTerm 1 a :: Q.map (liftTerm ℓ₀)) m x := by
  have hu : 0 ≤ ℓ₀ := h0.trans hl
  have hd' : |clockFilterKappa m * d| ≤ C * ell * clockFilterKernel m 1 / (m:ℝ)^3 +
      (ℓ₀ * clockAdmissibleError Q m x + clockAdmissibleError [a] m x) := by
    rw [he, mul_add] at hd
    rw [← add_assoc, show C * ell * clockFilterKernel m 1 / (m:ℝ)^3 =
        ell * (C * clockFilterKernel m 1 / (m:ℝ)^3) by ring]
    exact hd.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl hQ)) le_rfl)
  refine (divide hm (clockFilterKernel_one m) hk (mul_nonneg hC.le h0)
    (add_nonneg (mul_nonneg hu hQ) ha) hd').trans_eq ?_
  change _ = _ + clockAdmissibleError (([a].map (liftTerm 1)) ++ Q.map (liftTerm ℓ₀)) m x
  rw [Auxiliary708.error_append, lift_eval _ _ _ hm, lift_eval _ _ _ hm]
  ring

end
end Z6.Auxiliary2970
