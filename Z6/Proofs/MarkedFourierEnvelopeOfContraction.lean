module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Proofs.MarkedFourierEnvelopeOfContractionAux
import Z6.Assembly.FlowGFlowVBounds
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2

/-!
# The conditional marked Fourier envelope

Write d for the terminal coupling and e for the contraction tolerance. Cutting the volume at U =
d^(-e) bounds both the forcing and the value at a threshold crossing. Above the resulting constant
floor F, the marked transform decays at rate 2 - 7e. A weighted maximum on the capped history
gives the last-interval estimate without needing a choice of crossing time.
-/
public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary1002

/-- A weighted maximum above the floor and initial value is impossible, since
its left derivative would be strictly negative. -/
private theorem compare {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0}
    (ha : 0 < (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {Q : ℝ → ℝ} {F r : ℝ} (hF : 0 ≤ F) (hr : 0 ≤ r) (hstart : Q a ≤ 1)
    (h : ∀ x : ℝ≥0, a ≤ x → x ≤ b → DifferentiableAt ℝ Q x ∧
      (F < Q x → timeDeriv L Q x + r * Q x < 0)) :
    Q b ≤ Real.exp (-r * (flowTime L b - flowTime L a)) + F := by
  let w (x : ℝ) := Real.exp (r * (flowTime L x - flowTime L b))
  let Y (x : ℝ) := w x * Q x
  have hy (x : ℝ) (hx : x ∈ Icc (a : ℝ) b) :
      DifferentiableAt ℝ Y x ∧ (F < Q x → deriv Y x < 0) := by
    have hx0 : 0 < x := ha.trans_le hx.1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hb)
    have hx' := h x.toNNReal (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0.le]; exact hx.1)
      (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0.le]; exact hx.2)
    rw [Real.coe_toNNReal _ hx0.le] at hx'
    have ht := Auxiliary616.hasDerivAt_flowTime hx0 hxc
    have hY := (((ht.sub_const (flowTime L b)).const_mul r).exp).mul hx'.1.hasDerivAt
    refine ⟨hY.differentiableAt, fun hq => ?_⟩
    have hs := hx'.2 hq
    rw [timeDeriv_eq _ hx0.le hxc, derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at hs
    have hg : 0 < flowG L x := by
      simpa only [Real.coe_toNNReal _ hx0.le] using
        (flowG_flowV_bounds hL (β := x.toNNReal) hxc).1
    have ht0 := mul_pos hg (chiReal_pos hxc)
    have hneg := (div_lt_iff₀ ht0).mp (show deriv Q x / (flowG L x * chiReal L x) <
      -(r * Q x) by linarith only [hs])
    rw [show deriv Y x = _ from hY.deriv]
    change w x * (r * (flowG L x * chiReal L x)) * Q x + w x * deriv Q x < 0
    linarith only [mul_lt_mul_of_pos_left hneg (show 0 < w x from Real.exp_pos _)]
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (a : ℝ) ≤ b from hab))
    (show ContinuousOn Y (Icc (a : ℝ) b) from fun x hx => (hy x hx).1.continuousAt.continuousWithinAt)
  have hyb : Q b ≤ Y x := by simpa [Y, w] using hmax (right_mem_Icc.mpr (show (a : ℝ) ≤ b from hab))
  rcases eq_or_lt_of_le hx.1 with heq | hax
  · rw [← heq] at hyb
    refine hyb.trans (le_add_of_le_of_nonneg ?_ hF)
    rw [show -r * (flowTime L b - flowTime L a) = r * (flowTime L a - flowTime L b) by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hstart
  by_cases hf : Q x ≤ F
  · have hw : w x ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr
      (sub_nonpos.mpr (Auxiliary269.flowTime_mono_real (ha.le.trans hx.1) hx.2 (by simpa using hb))))
    exact hyb.trans ((mul_le_mul_of_nonneg_left hf (show 0 ≤ w x from (Real.exp_pos _).le)).trans
      ((mul_le_of_le_one_left hF hw).trans (le_add_of_nonneg_left (Real.exp_pos _).le)))
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp (hy x hx).1.hasDerivAt).1
  have hm : 0 ≤ deriv Y x := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hs
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hax), self_mem_nhdsWithin] with y hay hyx
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨le_of_lt hay, (le_of_lt hyx).trans hx.2⟩))
      (sub_nonpos.mpr (le_of_lt hyx))
  exact False.elim (hm.not_gt ((hy x hx).2 (lt_of_not_ge hf)))

private theorem small_window {e Ct : ℝ} (he : 0 < e) (ht : 0 < Ct) (Cw : ℝ) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ d : ℝ, 0 < d → entryS0 L ≤ Ct / d →
      d ≤ 1 ∧ 14*d ≤ e ∧ Cw * d * Real.log (1/d) ≤ 1/2 := by
  have hlog : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  have hgood : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ 1 ∧ 14*d ≤ e ∧ Cw*d*Real.log (1/d) ≤ 1/2 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < min 1 (e/14)),
      hlog.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with d hd hh
    obtain ⟨h1, h2⟩ := lt_min_iff.mp hd.2
    exact ⟨h1.le, by linarith, hh⟩
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hgood
  obtain ⟨N, hN⟩ := Auxiliary2967.eventually_entry_large (Ct / η)
  refine ⟨N, fun L hL d hd h => hs (show d ∈ Ioc 0 η from ⟨hd, ?_⟩)⟩
  have hle : Ct / η ≤ Ct / d := by linarith [hN L hL, div_pos ht hη]
  exact (div_le_div_iff_of_pos_left ht hη hd).mp hle

private theorem floor_bound {ε e B κ a d : ℝ} {n : ℕ}
    (he : 0 < e) (heε : e ≤ ε) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hn : 1 ≤ e * n) (hd : 0 < d) (hd1 : d ≤ 1) :
    let U := d ^ (-e)
    B / U ^ n + U * (a * (2*d)^κ) + 4*U*d / e^2 ≤
      (B + a * 2^κ + 4/e^2) * d ^ (min κ 1 - ε) := by
  intro U
  have h1 : B / U ^ n = B * d ^ (e * n) := by
    rw [div_eq_mul_inv, Real.rpow_mul_natCast hd.le]
    simp only [U, Real.rpow_neg hd.le, inv_pow, inv_inv]
  have h2 : U * (a * (2*d)^κ) = a * 2^κ * d ^ (κ-e) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le, sub_eq_add_neg, Real.rpow_add hd]
    dsimp [U]
    ring
  have h3 : 4*U*d / e^2 = 4/e^2 * d ^ (1-e) := by
    rw [sub_eq_add_neg, Real.rpow_add hd, Real.rpow_one]
    dsimp [U]
    ring
  rw [h1, h2, h3, add_mul, add_mul]
  have hm := min_le_right κ (1 : ℝ)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) hB)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by linarith [min_le_left κ (1 : ℝ)])) (by positivity)))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by linarith)) (by positivity))

private theorem discount_bound {ε r κ A d x : ℝ} (hr : 0 ≤ r) (he : 4 - 2*r ≤ ε)
    (he' : 0 ≤ ε) (hA : 1 ≤ A) (hd : 0 < d) (hd1 : d ≤ 1) (hx : 0 ≤ x) :
    let m := max 1 (min x (d ^ (-1/4 : ℝ)) / A)
    Real.exp (-r * (2*Real.log m)) ≤
      (1+A) ^ (2*r) * ((1+x) ^ (-4+ε) + d ^ (min κ 1 - ε)) := by
  intro m
  have hm : 1 ≤ m := le_max_left _ _
  have hm0 := zero_lt_one.trans_le hm
  have ha := zero_lt_one.trans_le hA
  have hz : min x (d ^ (-1/4 : ℝ)) ≤ m * A := (div_le_iff₀ ha).mp (le_max_right _ _)
  have hscale : Real.exp (-r * (2*Real.log m)) =
      (1+A) ^ (2*r) * ((1+A)*m) ^ (-(2*r)) := by
    rw [Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) hm0.le,
      mul_inv, mul_inv_cancel_left₀ (by positivity : (1+A) ^ (2*r) ≠ 0), ← Real.rpow_neg hm0.le,
      Real.rpow_def_of_pos hm0]
    congr 1
    ring
  rw [hscale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x (d ^ (-1/4 : ℝ)) with h | h
  · rw [min_eq_left h] at hz
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+x) (by linarith)
      (by linarith : -(2*r) ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  · rw [min_eq_right h] at hz
    apply le_add_of_nonneg_of_le (by positivity)
    apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd (-1/4))
      (by linarith) (by linarith : -(2*r) ≤ 0)).trans
    rw [← Real.rpow_mul hd.le]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith [min_le_right κ (1 : ℝ)])

private theorem exterior {R m k X Y h : ℝ}
    (hm : 0 < m) (hk : 0 ≤ k) (hR : 0 < R) (hx : 2*R*m ≤ k * Real.sqrt X)
    (hh : h ≤ 2 * Real.log m) (hξ : |Y / (X * Real.exp (-h)) - 1| ≤ 1/2) :
    R ≤ k * Real.sqrt Y := by
  have hX : 0 < X := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero] at hx
    exact (not_lt_of_ge hx) (by positivity)
  have hY : X * Real.exp (-h) / 2 ≤ Y := by
    have he : 1 / 2 ≤ Y / (X * Real.exp (-h)) := by linarith [(abs_le.mp hξ).1]
    linarith only [(le_div_iff₀ (by positivity)).mp he]
  have hroot : Real.sqrt X * Real.exp (-h / 2) / 2 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, Real.sq_sqrt hX.le, sq (Real.exp _), ← Real.exp_add,
      show -h / 2 + -h / 2 = -h by ring]
    exact le_trans (by have := Real.exp_pos (-h); gcongr; norm_num) hY
  have he : m⁻¹ ≤ Real.exp (-h / 2) := by
    rw [← Real.exp_log hm, ← Real.exp_neg, Real.exp_le_exp]
    linarith
  calc
    R = 2*R*m * m⁻¹ / 2 := by field_simp
    _ ≤ k * Real.sqrt X * Real.exp (-h / 2) / 2 := by gcongr
    _ = k * (Real.sqrt X * Real.exp (-h / 2) / 2) := by ring
    _ ≤ k * Real.sqrt Y := mul_le_mul_of_nonneg_left hroot hk

private theorem intermediate_time {L : ℕ} {a b : ℝ≥0} (ha : 0 < (a : ℝ))
    (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) {s : ℝ}
    (hs : flowTime L a ≤ s) (ht : s ≤ flowTime L b) :
    ∃ x : ℝ≥0, a ≤ x ∧ x ≤ b ∧ flowTime L x = s := by
  have hc : ContinuousOn (flowTime L) (Icc (a : ℝ) b) := by
    intro x hx
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hb)
    exact (Auxiliary616.hasDerivAt_flowTime (ha.trans_le hx.1) hxc).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hsx⟩ := intermediate_value_Icc (show (a : ℝ) ≤ b from hab) hc
    (show s ∈ Icc (flowTime L a) (flowTime L b) from ⟨hs, ht⟩)
  exact ⟨⟨x, ha.le.trans hx.1⟩, hx.1, hx.2, hsx⟩

/-- The radius 1 + 2R shortens the history enough to keep the frequency
outside the original ball. If the history has length zero, use Q ≤ 1. -/
private theorem lookback {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {R k r d F : ℝ} (hR : 0 < R) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hd : 0 < d) (hd1 : d ≤ 1) (hF : 0 ≤ F)
    (hw : ∃ s : ℝ≥0, s ≤ b ∧ entryS0 L / 2 ≤ flowTime L s ∧
      flowTime L s = flowTime L b - 1 * Real.log (1/d))
    (hw0 : ∀ s : ℝ≥0, s ≤ b → entryS0 L / 2 ≤ flowTime L s → 0 < (s : ℝ))
    (hscale : ∀ s : ℝ≥0, s ≤ b → flowTime L b - flowTime L s ≤ Real.log (1/d) →
      flowLambda L s ≤ 2*d ∧
        |xiSqReal L s / (xiSqReal L b * Real.exp (-(flowTime L b - flowTime L s))) - 1| ≤ 1/2)
    (Q : ℝ → ℝ) (hle : ∀ s : ℝ≥0, s ≤ b → Q s ≤ 1)
    (hder : ∀ s : ℝ≥0, s ≤ b → entryS0 L / 2 ≤ flowTime L s →
      flowTime L b - 2 * Real.log
        (max 1 (min (k * corrLength L b) (d ^ (-1/4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ k * corrLength L s → flowLambda L s ≤ 2*d →
      DifferentiableAt ℝ Q s ∧ (F < Q s → timeDeriv L Q s + r * Q s < 0)) :
    Q b ≤ Real.exp (-r * (2 * Real.log
      (max 1 (min (k * corrLength L b) (d ^ (-1/4 : ℝ)) / (1+2*R))))) + F := by
  let z := min (k * corrLength L b) (d ^ (-1/4 : ℝ))
  let A := 1+2*R
  let m := max 1 (z/A)
  have hm : 1 ≤ m := le_max_left _ _
  have hm0 := zero_lt_one.trans_le hm
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA0 := zero_lt_one.trans_le hA
  rcases hm.eq_or_lt with heq | hlt
  · change Q b ≤ Real.exp (-r * (2 * Real.log m)) + F
    rw [← heq, Real.log_one, mul_zero, mul_zero, Real.exp_zero]
    exact (hle b le_rfl).trans (le_add_of_nonneg_right hF)
  have hmz : m = z/A := max_eq_right (by
    by_contra! h
    exact hlt.not_ge (max_le le_rfl h.le))
  have hz : 0 < z := (div_pos_iff_of_pos_right hA0).mp (hmz ▸ hm0)
  have hma : m * A = z := by rw [hmz, div_mul_cancel₀ _ hA0.ne']
  have hcap : m ≤ d ^ (-1/4 : ℝ) :=
    (le_mul_of_one_le_right hm0.le hA).trans (hma.le.trans (min_le_right _ _))
  have htime : 2 * Real.log m ≤ Real.log (1/d) := by
    have hlog := Real.log_le_log hm0 hcap
    rw [Real.log_rpow hd] at hlog
    rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos hd.le hd1]
  have hball : m ≤ max 1 (z/R) := by
    rw [hmz]
    exact (div_le_div_of_nonneg_left hz.le hR (by dsimp [A]; linarith)).trans (le_max_right _ _)
  obtain ⟨w, hwb, hwtime, heq⟩ := hw
  have hwpos := hw0 w hwb hwtime
  obtain ⟨a, hwa, hab, hat⟩ := intermediate_time hwpos hwb hb
    (s := flowTime L b - 2 * Real.log m) (by linarith) (by linarith [Real.log_nonneg hm])
  have ht : flowTime L b - flowTime L a = 2 * Real.log m := by linarith
  change Q b ≤ Real.exp (-r * (2 * Real.log m)) + F
  rw [← ht]
  refine compare hL (hwpos.trans_le (show (w : ℝ) ≤ a from hwa)) hab hb hF hr (hle a hab) ?_
  intro s has hsb
  have hs := (ENNReal.coe_le_coe.mpr hsb).trans_lt hb
  have hws := Auxiliary269.time_mono (hwa.trans has) (susceptibility_lt_top hs).ne
  have hsa := Auxiliary269.time_mono has (susceptibility_lt_top hs).ne
  have hdiff : flowTime L b - flowTime L s ≤ 2 * Real.log m := by linarith
  obtain ⟨hl, hξ⟩ := hscale s hsb (hdiff.trans htime)
  refine hder s hsb (hwtime.trans hws) ?_ ?_ hl
  · have := Real.log_le_log hm0 hball
    change flowTime L b - 2 * Real.log (max 1 (z/R)) ≤ _
    linarith
  · apply exterior hm0 hk hR _ hdiff hξ
    calc
      2 * R * m ≤ m * A := by dsimp [A]; nlinarith
      _ = z := hma
      _ ≤ k * corrLength L b := min_le_left _ _

private theorem finish_bound {ε e B κ R a d x q : ℝ} {n : ℕ}
    (he : 0 < e) (heε : 14*e ≤ ε) (he1 : 14*e ≤ 1)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hR : 0 < R)
    (hn : 1 ≤ e * n) (hd : 0 < d) (hd1 : d ≤ 1) (hx : 0 ≤ x)
    (h : q ≤ Real.exp (-(2 - 7*e) * (2 * Real.log
      (max 1 (min x (d ^ (-1/4 : ℝ)) / (1+2*R))))) +
      (B / (d ^ (-e)) ^ n + d ^ (-e) * (a * (2*d)^κ) + 4*d ^ (-e)*d / e^2)) :
    q ≤ ((1+(1+2*R)) ^ (2*(2-7*e)) + (B + a * 2^κ + 4/e^2)) *
      ((1+x) ^ (-4+ε) + d ^ (min κ 1 - ε)) := by
  have hfloor := floor_bound he (by linarith : e ≤ ε) hB ha hn hd hd1 (κ := κ)
  have hdecay := discount_bound (κ := κ) (by linarith : 0 ≤ 2-7*e)
    (by linarith : 4 - 2*(2-7*e) ≤ ε) (by linarith) (by linarith : 1 ≤ 1+2*R) hd hd1 hx
  rw [add_mul]
  exact h.trans (add_le_add hdecay (hfloor.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))))

end Auxiliary1002
open Auxiliary1002

set_option linter.unusedVariables false in
/-- The radius in the convergence bound may be enlarged by the fixed scale-comparison factor. -/
theorem marked_fourier_envelope_of_contraction_of_inputs
    (h_marked_kernel_flow_identity : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
      let Q := fun b : ℝ => (markedKernelHat L b.toNNReal θ).re
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      DifferentiableAt ℝ Q β ∧
      timeDeriv L Q β + (2 + vRate L β - 2 * (markRayleigh L β θ).re) * Q β =
        2 * (volumeBiasedComplex L β (fun _ A =>
          ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)).re + c θ ∧
      timeDeriv L Q β = -(2 + vRate L β) * Q β + c θ + 2 * b θ)
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_mark_residual_and_kernel_identities : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let card : Set (Fin 6 → ℤ) → ℝ := fun A => (A.encard : ℝ≥0∞).toReal
    let X := fourierMark θ
    let N := markResidual L β θ
    let μ := percolationMeasure L β
    Integrable (fun ω => (card (cluster ω 0) : ℂ) * (conj (N (cluster ω 0)) * X (cluster ω 0))) μ ∧
    volumeBiasedComplex L β (fun _ A => conj (N A) * X A) = 0 ∧
    markVariance L β 0 = eta1 L β ∧
    Integrable (fun ω => card (cluster ω 0) *
      (normalizedVolume L β (cluster ω 0) * ‖X (cluster ω 0)‖ ^ 2)) μ ∧
    markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) ∧
    Summable (normalizedTwoPoint L β) ∧ Summable (markedKernel L β) ∧
    Summable (fun x => (markedKernel L β x : ℂ) • mFourier x θ) ∧
    Integrable (fun k => (markedKernelHat L β k).re ^ 2) (nuMeasure L β) ∧
    (∑' x, normalizedTwoPoint L β x) = 1 ∧ (∑' x, markedKernel L β x) = 1)
    (h_fourier_mark_norm : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)),
    volumeBiasedReal L β (fun A =>
        ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
      phi L β θ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      (markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε)) := by
  intro ε hε
  let e := min (ε/14) (1/14)
  have he : 0 < e := by unfold e; positivity
  have heε : 14*e ≤ ε := by unfold e; linarith only [min_le_left (ε/14) (1/14)]
  have he1 : 14*e ≤ 1 := by unfold e; linarith only [min_le_right (ε/14) (1/14)]
  refine ⟨e, he, ?_⟩
  intro κ R a hκ hR ha
  obtain ⟨n, hn'⟩ := exists_nat_gt (1/e)
  have hn : 1 ≤ e * n := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hn').le
  obtain ⟨B₀, hB₀, N₁, hm⟩ := h_stopped_normalized_volume_moments
    (n+2+1) δ M c₀ K K' hc₀ hc₀1
  -- Use a common moment bound on the two pieces of the history.
  let B := max B₀ (K' (n+2+1))
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  obtain ⟨N₂, hf⟩ := h_marked_kernel_flow_identity δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, Ct, ht, Cw, _, _, _, N₃, hw⟩ :=
    h_stopped_scale_window 1 1 zero_le_one zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨N₄, hsml⟩ := small_window he ht Cw
  refine ⟨(1+(1+2*R)) ^ (2*(2-7*e)) + (B + a * 2^κ + 4/e^2), by positivity,
    max 1 (max N₁ (max N₂ (max N₃ N₄))), ?_⟩
  intro L hL T H τ _ hτ hcontract b hb hb0 hbt θ
  simp only [max_le_iff] at hL
  obtain ⟨hL, h1, h2, h3, h4⟩ := hL
  specialize hm L h1 T H
  specialize hf L h2 T H
  obtain ⟨_, hw, hall⟩ := hw L h3 T H
  have hsub (s : ℝ≥0) (hs : s ≤ b) : (s : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hs).trans_lt hb
  have htime (s : ℝ≥0) (hs : s ≤ b) : flowTime L s ≤ T :=
    (Auxiliary269.time_mono hs (susceptibility_lt_top hb).ne).trans hbt
  have hpos (s : ℝ≥0) (hs : s ≤ b) (hs₀ : entryS0 L / 2 ≤ flowTime L s) : 0 < (s : ℝ) :=
    lt_of_lt_of_le (by norm_num) (hall s (hsub s hs) hs₀ (htime s hs)).1
  have hbhalf : entryS0 L / 2 ≤ flowTime L b := by linarith only [hb0, Auxiliary269.one_le_entryS0 hL]
  let d := flowLambda L b
  have hd : 0 < d := flowLambda_pos hL (hpos b le_rfl hbhalf) (by simpa using hb)
  obtain ⟨hd1, hde, hwerr⟩ := hsml L h4 d hd (hb0.trans (hall b hb hbhalf hbt).2.2.1)
  have hk : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  refine finish_bound he heε he1 hB.le ha.le hR hn hd hd1
    (mul_nonneg hk (corrLength_nonneg L b)) ?_
  let Q := fun x : ℝ => (markedKernelHat L x.toNNReal θ).re
  let U := d ^ (-e)
  have hU : 1 ≤ U := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr he.le)
  -- The terms pay for the volume tail, the contraction threshold and the forcing.
  let F := B / U ^ n + U * (a * (2*d)^κ) + 4*U*d / e^2
  have hF : 0 ≤ F := by unfold F U; positivity
  obtain ⟨_, _, _, hscale, hback⟩ := hw b hb hb0 hbt
  have hid (s : ℝ≥0) (hs : (s : ℝ≥0∞) < criticalIntensity L) :=
    (h_mark_residual_and_kernel_identities L hL s hs θ).2.2.2.2.1
  rw [show (markedKernelHat L b θ).re = Q b by simp [Q]]
  refine lookback hL hb hR hk (by linarith only [he1] : 0 ≤ 2-7*e) hd hd1 hF
    hback hpos ?_ Q ?_ ?_
  · intro s hs hdiff
    have hsc := hscale s hs (by rwa [one_mul])
    exact ⟨hsc.1, hsc.2.2.1.trans hwerr⟩
  · intro s hs
    simpa only [Q, Real.toNNReal_coe] using q_le_one (hsub s hs) θ (hid s (hsub s hs))
  intro s hs hs₀ hlook hout hl
  have hc := hsub s hs
  have ht' := htime s hs
  have hi := (h_mark_residual_and_kernel_identities L hL s hc θ).2.2.2.1
  have hm' : volumeBiased L s (fun A => ENNReal.ofReal (normalizedVolume L s A) ^ (n+2)) ≤
      ENNReal.ofReal B := by
    rcases le_total (entryS0 L) (flowTime L s) with h | h
    · obtain ⟨_, hle, heq⟩ := hm s hc h ht' (n+2+1) (Nat.succ_pos _) le_rfl
      exact heq.le.trans (ENNReal.ofReal_le_ofReal (hle.trans (le_max_left _ _)))
    · rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hc]
      exact ENNReal.ofReal_le_ofReal ((Auxiliary2967.entry_volume_moment_le H hc hs₀ h
        (n+2+1) (Nat.succ_pos _)).trans (le_max_right _ _))
  have hr := fun h => (hcontract b hb hb0 hbt θ s hs hs₀ hlook hout h).trans hτ
  have hdamp := damping hL hc θ H hs₀ ht' (hpos s hs hs₀) hU hB.le hd he ha hκ
    hde hl hm' (hid s hc) hi (h_fourier_mark_norm L s hc θ) hr
  rcases le_total (entryS0 L) (flowTime L s) with h | _
  · have hflow := hf s hc h ht' θ
    exact ⟨hflow.1, hdamp (by simpa only [normalizedVolume, Complex.ofReal_div] using hflow.2.1)⟩
  · have hflow := early_flow hL hc (hpos s hs hs₀) θ hid hi
    exact ⟨hflow.1, hdamp (by simpa only [normalizedVolume, Complex.ofReal_div] using hflow.2)⟩

end Z6
