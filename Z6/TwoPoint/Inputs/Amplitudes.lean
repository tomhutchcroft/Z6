module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Inputs.Clock

/-!
# Amplitudes at late times
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Inputs

variable {L : ℕ}

theorem tendsto_of_equiv {f : ℝ → ℝ} {c p : ℝ}
    (h : f ~[atTop] fun t => c * t ^ (-p)) :
    Tendsto (fun t => f t * t ^ p) atTop (𝓝 c) := by
  have h1 := h.mul (IsEquivalent.refl (u := fun t : ℝ => t ^ p) (l := atTop))
  refine IsEquivalent.tendsto_const (h1.congr_right ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Pi.mul_apply, Function.const_apply]
  rw [mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]

theorem equiv_comp (hL : 1 ≤ L) {βc : ℝ≥0} (hc : criticalIntensity L = βc)
    {f : ℝ≥0 → ℝ} {c p : ℝ}
    (h : f ~[𝓝[<] βc] fun β => c * flowTime L β ^ (-p)) :
    Tendsto (fun t => f (intAt L t) * t ^ p) atTop (𝓝 c) := by
  refine tendsto_of_equiv ((h.comp_tendsto (tendsto_intAt hL hc)).congr_right ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Function.comp_apply, (intAt_spec hL ht).2]

/-- Source: `eq:tp-amplitudes`. -/
theorem amplitudes : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
    ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧ continuumC4 * (cV ^ 2 / cS ^ 3) = 2 / 21 ∧
      Tendsto (fun t => flowG L (intAt L t) * t ^ (2 / 7 : ℝ)) atTop (𝓝 cG) ∧
      Tendsto (fun t => flowV L (intAt L t) * t ^ (4 / 7 : ℝ)) atTop (𝓝 cV) ∧
      Tendsto (fun t => flowS L (intAt L t) * t ^ (1 / 21 : ℝ)) atTop (𝓝 cS) := by
  obtain ⟨L₀, h⟩ := logarithmic_corrections
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1] with L hL hL1
  obtain ⟨βc, hc, hp, cG, cV, cS, hG, hV, hS, hrel, -, -, -, h1, h2, h3⟩ := h L hL
  refine ⟨hL1, βc, hc, hp, cG, cV, cS, hG, hV, hS, hrel,
    equiv_comp (f := fun β : ℝ≥0 => flowG L β) hL1 hc ?_,
    equiv_comp (f := fun β : ℝ≥0 => flowV L β) hL1 hc ?_,
    equiv_comp (f := fun β : ℝ≥0 => flowS L β) hL1 hc ?_⟩
  · refine (h1.congr_left ?_).congr_right
      (Eventually.of_forall fun β => by simp only [flowTime_coe])
    filter_upwards [Ioo_mem_nhdsLT hp] with β hβ
    exact (flowG_coe L hβ.1).symm
  · exact (h2.congr_left (Eventually.of_forall fun β => (flowV_coe L β).symm)).congr_right
      (Eventually.of_forall fun β => by simp only [flowTime_coe])
  · exact (h3.congr_left (Eventually.of_forall fun β => (flowS_coe L β).symm)).congr_right
      (Eventually.of_forall fun β => by simp only [flowTime_coe])

/-- Source: `eq:tp-amplitudes`. -/
theorem lambda_limit {cV cS : ℝ} (hcS : 0 < cS) (hrel : continuumC4 * (cV ^ 2 / cS ^ 3) = 2 / 21)
    (hV : Tendsto (fun t => flowV L (intAt L t) * t ^ (4 / 7 : ℝ)) atTop (𝓝 cV))
    (hS : Tendsto (fun t => flowS L (intAt L t) * t ^ (1 / 21 : ℝ)) atTop (𝓝 cS)) :
    Tendsto (fun t : ℝ => t * flowLambda L (intAt L t)) atTop (𝓝 (2 / 21)) := by
  have h := ((hV.pow 2).div (hS.pow 3) (pow_pos hcS 3).ne').const_mul continuumC4
  rw [hrel] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e1 : (t ^ (4 / 7 : ℝ)) ^ 2 = t * (t ^ (1 / 21 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    nth_rewrite 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; norm_num
  have e2 : (t ^ (1 / 21 : ℝ)) ^ 3 ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [flowLambda, mul_pow, mul_pow, e1]
  by_cases h0 : flowS L (intAt L t) = 0
  · simp [h0]
  · field_simp

/-- The coupling at late times lies between `1 / (11 t)` and `1 / t`. -/
theorem lambda_bounds (h : Tendsto (fun t : ℝ => t * flowLambda L (intAt L t)) atTop (𝓝 (2 / 21))) :
    ∀ᶠ t : ℝ in atTop, 1 / (11 * t) ≤ flowLambda L (intAt L t) ∧
      flowLambda L (intAt L t) ≤ 1 / t := by
  filter_upwards [h.eventually_const_le (by norm_num : (1 / 11 : ℝ) < 2 / 21),
    h.eventually_le_const (by norm_num : (2 / 21 : ℝ) < 1), eventually_gt_atTop 0] with t h1 h2 ht
  constructor
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ ht]; linarith

theorem contactMult_eq (hL : 1 ≤ L) {b : ℝ≥0} (hb0 : 0 < b) (hb : Subcritical L b) :
    contactMult L b = continuumC4 / flowLambda L b := by
  have h1 := chiReal_pos (ofReal_lt_critical hb)
  have h2 := flowS_pos hL (NNReal.coe_pos.2 hb0) (ofReal_lt_critical hb)
  have h3 := flowV_pos (ofReal_lt_critical hb)
  have hz : zetaReal L b = flowV L b * chiReal L b ^ 2 := by rw [flowV]; field_simp
  have hx : corrLength L b ^ 6 = (flowS L b * chiReal L b) ^ 3 := by
    rw [← xiSq_eq hb, ← corrLength_sq]; ring
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  rw [contactMult, hz, hx, flowLambda]
  field_simp

/-- Source: `eq:tp-amplitudes`. -/
theorem cut_bounds (hL : 1 ≤ L) {βc : ℝ≥0} (hc : criticalIntensity L = βc) (hp : 0 < βc)
    {cG cV : ℝ} (hcG : 0 < cG) (hcV : 0 < cV)
    (hG : Tendsto (fun t => flowG L (intAt L t) * t ^ (2 / 7 : ℝ)) atTop (𝓝 cG))
    (hV : Tendsto (fun t => flowV L (intAt L t) * t ^ (4 / 7 : ℝ)) atTop (𝓝 cV)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      c * Real.sqrt (zetaReal L (intAt L t)) ≤ nCut L (intAt L t) ∧
      nCut L (intAt L t) ≤ C * Real.sqrt (zetaReal L (intAt L t)) := by
  have hj : 0 < entryJ L := entryJ_pos hL
  have hb : Tendsto (fun t => (intAt L t : ℝ)) atTop (𝓝 (βc : ℝ)) :=
    (NNReal.continuous_coe.tendsto βc).comp ((tendsto_intAt hL hc).mono_right nhdsWithin_le_nhds)
  have hE : 0 < Real.exp (βc * entryJ L) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos (NNReal.coe_pos.2 hp) hj))
  have ha : Tendsto (fun t => aBond L (intAt L t)) atTop
      (𝓝 (entryJ L / (Real.exp (βc * entryJ L) - 1))) :=
    tendsto_const_nhds.div (((Real.continuous_exp.tendsto _).comp (hb.mul_const _)).sub_const 1)
      hE.ne'
  have ha0 : 0 < entryJ L / (Real.exp (βc * entryJ L) - 1) := div_pos hj hE
  have hl := hG.div (ha.mul ((Real.continuous_sqrt.tendsto cV).comp hV))
    (mul_pos ha0 (Real.sqrt_pos.2 hcV)).ne'
  set l := cG / (entryJ L / (Real.exp (βc * entryJ L) - 1) * Real.sqrt cV) with hldef
  have hl0 : 0 < l := div_pos hcG (mul_pos ha0 (Real.sqrt_pos.2 hcV))
  refine ⟨l / 2, 2 * l, by positivity, by positivity, ?_⟩
  filter_upwards [hl.eventually_const_le (half_lt_self hl0),
    hl.eventually_le_const (by linarith : l < 2 * l), eventually_gt_atTop 0] with t h1 h2 ht
  have hs := (intAt_spec hL ht.le).1
  have hχ := chiReal_pos (ofReal_lt_critical hs)
  have hv := flowV_pos (ofReal_lt_critical hs)
  have hz : Real.sqrt (zetaReal L (intAt L t)) =
      Real.sqrt (flowV L (intAt L t)) * chiReal L (intAt L t) := by
    have e : zetaReal L (intAt L t) = flowV L (intAt L t) * chiReal L (intAt L t) ^ 2 := by
      rw [flowV]; field_simp
    rw [e, Real.sqrt_mul hv.le, Real.sqrt_sq hχ.le]
  have ht7 : Real.sqrt (t ^ (4 / 7 : ℝ)) = t ^ (2 / 7 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; norm_num
  have hz0 : 0 < Real.sqrt (zetaReal L (intAt L t)) := by rw [hz]; positivity
  have hr : flowG L (intAt L t) * t ^ (2 / 7 : ℝ) / (aBond L (intAt L t) *
      Real.sqrt (flowV L (intAt L t) * t ^ (4 / 7 : ℝ))) =
      nCut L (intAt L t) / Real.sqrt (zetaReal L (intAt L t)) := by
    have hp7 : 0 < t ^ (2 / 7 : ℝ) := by positivity
    rw [Real.sqrt_mul hv.le, ht7, hz, nCut]
    have := Real.sqrt_pos.2 hv
    field_simp
  simp only [Pi.div_apply, Function.comp_apply] at h1 h2
  rw [hr] at h1 h2
  exact ⟨(le_div_iff₀ hz0).1 h1, (div_le_iff₀ hz0).1 h2⟩

end Z6.TwoPoint.Inputs
end
