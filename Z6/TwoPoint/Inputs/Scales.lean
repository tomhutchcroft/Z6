module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Inputs.Clock
import Z6.TwoPoint.Model

/-!
# The scale and its inverse
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Inputs

variable {L : ℕ}

/-- Source: `tp:clock`: the slope of the logarithm of the length, from the provisional
bounds on the rates of `V` and `λ`. -/
theorem slope (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t)
    (hv : |vRate L (intAt L t) / flowLambda L (intAt L t) + 6| ≤ 1e-8)
    (hl : |timeDeriv L (flowLambda L) (intAt L t) / flowLambda L (intAt L t) ^ 2 + 21 / 2| ≤ 1e-8)
    (hs : flowLambda L (intAt L t) ≤ 1 / 24) :
    ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t := by
  obtain ⟨hsub, he⟩ := intAt_spec hL ht.le
  have hb' : (0 : ℝ) < intAt L t := NNReal.coe_pos.2 (intAt_pos hL ht)
  obtain ⟨-, hS, hV, -⟩ := (modelLimits L hL).2.2.2 _ hb' (by simpa using hsub)
  have hSd := hS.differentiableAt one_ne_zero
  have hVd := hV.differentiableAt one_ne_zero
  have hS0 := S_pos hL ht
  have hV0 := flowV_pos (ofReal_lt_critical hsub)
  have hl0 : 0 < flowLambda L (intAt L t) := flowLambda_pos hL hb' (ofReal_lt_critical hsub)
  have hld : DifferentiableAt ℝ (flowLambda L) (intAt L t) :=
    ((hVd.pow 2).div (hSd.pow 3) (pow_pos hS0 3).ne').const_mul continuumC4
  have d1 : HasDerivAt (fun s => Real.log (flowV L (intAt L s))) (vRate L (intAt L t)) t :=
    hasDerivAt_comp_intAt hL (f := fun b => Real.log (flowV L b)) ht (hVd.log hV0.ne')
  have d2 := (hasDerivAt_comp_intAt hL ht hld).log hl0.ne'
  set lam := flowLambda L (intAt L t) with hlam
  set a := vRate L (intAt L t) with ha
  set b := timeDeriv L (flowLambda L) (intAt L t) with hb
  have d3 : HasDerivAt (fun s => ((Real.log continuumC4 + 2 * Real.log (flowV L (intAt L s)) -
      Real.log (flowLambda L (intAt L s))) / 3 + s) / 2) (((2 * a - b / lam) / 3 + 1) / 2) t := by
    have := ((((d1.const_mul 2).const_add (Real.log continuumC4)).sub d2).div_const 3).add
      (hasDerivAt_id t)
    exact this.div_const 2
  refine ⟨((2 * a - b / lam) / 3 + 1) / 2, ?_, d3.congr_of_eventuallyEq ?_⟩
  · have h1 := abs_le.1 hv
    have h2 := abs_le.1 hl
    have e1 : a = lam * (a / lam) := by field_simp
    have e2 : b / lam = lam * (b / lam ^ 2) := by field_simp
    rw [e1, e2]
    set p := a / lam
    set q := b / lam ^ 2
    have hp1 : -(7:ℝ) ≤ p := by linarith [h1.1]
    have hp2 : p ≤ -5 := by linarith [h1.2]
    have hq1 : -(11:ℝ) ≤ q := by linarith [h2.1]
    have hq2 : q ≤ -10 := by linarith [h2.2]
    constructor
    · nlinarith [mul_nonneg hl0.le (by linarith : 0 ≤ p + 7),
        mul_nonneg hl0.le (by linarith : 0 ≤ -10 - q)]
    · nlinarith [mul_nonneg hl0.le (by linarith : 0 ≤ -5 - p),
        mul_nonneg hl0.le (by linarith : 0 ≤ q + 11)]
  · filter_upwards [eventually_gt_nhds ht] with s hs
    have h1 := S_pos hL hs
    have h2 := flowV_pos (ofReal_lt_critical (intAt_spec hL hs.le).1)
    have hC : 0 < continuumC4 := by unfold continuumC4; positivity
    rw [log_len hL hs, flowLambda, Real.log_mul hC.ne' (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring

/-- Growth of the length after a time from which the slope is at least one third. -/
theorem growth {t₀ : ℝ}
    (h : ∀ t, t₀ ≤ t → ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t) :
    ∀ s t, t₀ ≤ s → s ≤ t → Real.log (len L s) + (t - s) / 3 ≤ Real.log (len L t) := by
  have hd (x : ℝ) (hx : t₀ ≤ x) : ∃ u : ℝ, 0 ≤ u ∧
      HasDerivAt (fun s => Real.log (len L s) - s / 3) u x := by
    obtain ⟨u, hu, hu'⟩ := h x hx
    exact ⟨u - 1 / 3, by linarith [hu.1], hu'.sub ((hasDerivAt_id x).div_const 3)⟩
  have hm : MonotoneOn (fun s => Real.log (len L s) - s / 3) (Ici t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_)
    · obtain ⟨u, -, hu⟩ := hd x hx
      exact hu.continuousAt.continuousWithinAt
    · obtain ⟨u, -, hu⟩ := hd x (interior_subset hx)
      exact hu.differentiableAt.differentiableWithinAt
    · obtain ⟨u, hu0, hu⟩ := hd x (interior_subset hx)
      rw [hu.deriv]; exact hu0
  intro s t hs hst
  have := hm hs (hs.trans hst : t₀ ≤ t) hst
  simp only at this
  linarith

/-- For large `r` the length takes the value `r` exactly once, and late.
Source: `tp:clock`. -/
theorem unique_time (hL : 1 ≤ L)
    (h : ∀ᶠ t : ℝ in atTop,
      ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t) :
    (∀ᶠ r : ℝ in atTop, ∃! t : ℝ, 0 < t ∧ len L t = r) ∧
    ∀ A : ℝ, ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, 0 < t → len L t = r → A < t := by
  have late (A : ℝ) : ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, 0 < t → len L t = r → A < t := by
    obtain ⟨M, hM⟩ := len_bounded hL (lt_max_of_lt_right one_pos : (0 : ℝ) < max A 1)
    filter_upwards [eventually_gt_atTop M] with r hr t ht he
    by_contra hA
    have := hM t ht ((not_lt.1 hA).trans (le_max_left _ _))
    linarith
  refine ⟨?_, late⟩
  obtain ⟨t₀, h0⟩ := eventually_atTop.1 h
  set t₁ := max t₀ 1
  have ht₁ : 0 < t₁ := lt_max_of_lt_right one_pos
  have hg := growth (t₀ := t₁) fun t ht => h0 t ((le_max_left _ _).trans ht)
  filter_upwards [late t₁, eventually_ge_atTop (len L t₁)] with r hr hr1
  have hr0 : 0 < r := (len_pos hL ht₁).trans_le hr1
  have hlog : Real.log (len L t₁) ≤ Real.log r := Real.log_le_log (len_pos hL ht₁) hr1
  set t₂ := t₁ + 3 * (Real.log r - Real.log (len L t₁))
  have h12 : t₁ ≤ t₂ := by simp only [t₂]; linarith
  have hr2 : r ≤ len L t₂ := by
    refine (Real.log_le_log_iff hr0 (len_pos hL (ht₁.trans_le h12))).1 ?_
    have := hg t₁ t₂ le_rfl h12
    simp only [t₂] at this ⊢; linarith
  have hcont : ContinuousOn (len L) (Icc t₁ t₂) := fun x hx =>
    (contDiffAt_len hL (ht₁.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc h12 hcont ⟨hr1, hr2⟩
  refine ⟨t, ⟨ht₁.trans_le ht.1, he⟩, fun s hs => ?_⟩
  have hs1 := (hr s hs.1 hs.2).le
  have e : Real.log (len L s) = Real.log (len L t) := by rw [hs.2, he]
  rcases le_total s t with hst | hst
  · have := hg s t hs1 hst; linarith
  · have := hg t s ht.1 hst; linarith

/-- Source: `tp:clock`. -/
theorem log_len_ratio (hL : 1 ≤ L) {cS : ℝ} (hcS : 0 < cS)
    (hS : Tendsto (fun t => flowS L (intAt L t) * t ^ (1 / 21 : ℝ)) atTop (𝓝 cS)) :
    Tendsto (fun t => 2 * Real.log (len L t) / t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t => Real.log (flowS L (intAt L t) * t ^ (1 / 21 : ℝ)) / t) atTop (𝓝 0) :=
    ((Real.continuousAt_log hcS.ne').tendsto.comp hS).div_atTop tendsto_id
  have h2 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 := (h1.sub (h2.const_mul (1 / 21))).add_const 1
  simp only [mul_zero, sub_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [log_len hL ht, Real.log_mul (S_pos hL ht).ne' (by positivity), Real.log_rpow ht]
  field_simp; ring

theorem hitTime_limits (hL : 1 ≤ L) {cS : ℝ} (hcS : 0 < cS)
    (hS : Tendsto (fun t => flowS L (intAt L t) * t ^ (1 / 21 : ℝ)) atTop (𝓝 cS))
    (hu : ∀ᶠ r : ℝ in atTop, ∃! t : ℝ, 0 < t ∧ len L t = r)
    (hlate : ∀ A : ℝ, ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, 0 < t → len L t = r → A < t) :
    Tendsto (fun r : ℝ => hitTime L r / (2 * Real.log r)) atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ => runS L r * (2 * Real.log r) ^ (1/21 : ℝ)) atTop (𝓝 cS) := by
  have hT : Tendsto (hitTime L) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [hu, hlate A] with r h1 h2
    exact (h2 _ (hitTime_spec h1).1 (hitTime_spec h1).2).le
  have h1 := (log_len_ratio hL hcS hS).comp hT
  have h1' : Tendsto (fun r => 2 * Real.log r / hitTime L r) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [hu] with r h
    simp only [Function.comp_apply, (hitTime_spec h).2]
  constructor
  · have := h1'.inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using this
  · have h2 := (hS.comp hT).mul (h1'.rpow_const (p := (1 / 21 : ℝ)) (Or.inl one_ne_zero))
    rw [Real.one_rpow, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [hu, eventually_ge_atTop 1] with r h hr
    have h0 := (hitTime_spec h).1
    simp only [Function.comp_apply]
    rw [Real.div_rpow (by have := Real.log_nonneg hr; positivity) h0.le, runS]
    have : 0 < hitTime L r ^ (1 / 21 : ℝ) := by positivity
    field_simp

end Z6.TwoPoint.Inputs
end
