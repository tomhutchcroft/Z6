module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Model.CriticalFinite
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Spatial clock discrepancy improper integral: flow-time analysis (auxiliary)

Strict monotonicity and continuity of the log-susceptibility time on the subcritical carrier, the
identification of the weighted time integral with an intensity integral, and the decay of the
coupling along a stopped window.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary774

theorem flowG_pos' {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ENNReal.ofReal x < criticalIntensity L) : 0 < flowG L x := by
  have h := Auxiliary243.flowG_pos hL (β := x.toNNReal) hx
  rwa [Real.coe_toNNReal _ hx0] at h

theorem differentiableAt_flowTime {L : ℕ} {c : ℝ} (hc0 : 0 < c)
    (hc : ENNReal.ofReal c < criticalIntensity L) : DifferentiableAt ℝ (flowTime L) c :=
  ((Auxiliary269.analyticOnNhd_chiReal L c ⟨hc0, hc⟩).differentiableAt).log (chiReal_pos hc).ne'

theorem deriv_flowTime {L : ℕ} {c : ℝ} (hc0 : 0 < c)
    (hc : ENNReal.ofReal c < criticalIntensity L) :
    deriv (flowTime L) c = flowG L c * chiReal L c := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hc0), derivWithin_flowTime hc0.le hc]

theorem chi_hasDerivWithin {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivWithinAt (chiReal L) (flowG L x * chiReal L x ^ 2) (Ici 0) x := by
  have hg := flowG_pos' hL hx0 hx
  have hχ := chiReal_pos hx
  have hd : derivWithin (chiReal L) (Ici 0) x ≠ 0 := fun he => by simp [flowG, he] at hg
  convert (differentiableWithinAt_of_derivWithin_ne_zero hd).hasDerivWithinAt using 1
  unfold flowG
  field_simp

theorem mem_carrier_iff {L : ℕ} (hL : 1 ≤ L) {x : ℝ} :
    x ∈ Ico 0 (criticalIntensity L).toReal ↔ 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L :=
  and_congr_right fun hx => (ENNReal.ofReal_lt_iff_lt_toReal hx
    (criticalIntensity_lt_top L hL).ne).symm

theorem flowTime_strictMonoOn {L : ℕ} (hL : 1 ≤ L) :
    StrictMonoOn (flowTime L) (Ico 0 (criticalIntensity L).toReal) ∧
    ContinuousOn (flowTime L) (Ico 0 (criticalIntensity L).toReal) := by
  have hd : ∀ x ∈ Ico 0 (criticalIntensity L).toReal,
      HasDerivWithinAt (chiReal L) (flowG L x * chiReal L x ^ 2)
        (Ico 0 (criticalIntensity L).toReal) x ∧ 0 < flowG L x * chiReal L x ^ 2 := by
    intro x hx
    have hx' := (mem_carrier_iff hL).1 hx
    exact ⟨(chi_hasDerivWithin hL hx'.1 hx'.2).mono (fun _ hy => hy.1),
      mul_pos (flowG_pos' hL hx'.1 hx'.2) (sq_pos_of_pos (chiReal_pos hx'.2))⟩
  have hcont : ContinuousOn (chiReal L) (Ico 0 (criticalIntensity L).toReal) :=
    fun x hx => (hd x hx).1.continuousWithinAt
  have hm : StrictMonoOn (chiReal L) (Ico 0 (criticalIntensity L).toReal) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _) hcont
      (fun x hx => ((hd x (interior_subset hx)).1).mono interior_subset)
      (fun x hx => (hd x (interior_subset hx)).2)
  exact ⟨fun a ha c hc' hac => Real.log_lt_log (chiReal_pos ((mem_carrier_iff hL).1 ha).2)
    (hm ha hc' hac), hcont.log fun x hx => (chiReal_pos ((mem_carrier_iff hL).1 hx).2).ne'⟩

theorem flowTime_lt_of_lt {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a < flowTime L b :=
  (flowTime_strictMonoOn hL).1 ((mem_carrier_iff hL).2 ⟨ha, (ENNReal.ofReal_le_ofReal hab.le).trans_lt hb⟩)
    ((mem_carrier_iff hL).2 ⟨ha.trans hab.le, hb⟩) hab

theorem flowTime_le_of_le {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  rcases hab.lt_or_eq with h | h
  · exact (flowTime_lt_of_lt hL ha h hb).le
  · rw [h]

theorem le_of_flowTime_le {L : ℕ} (hL : 1 ≤ L) {a b : ℝ}
    (hac : ENNReal.ofReal a < criticalIntensity L) (hb : 0 ≤ b)
    (h : flowTime L a ≤ flowTime L b) : a ≤ b := by
  by_contra hcon
  have := flowTime_lt_of_lt hL hb (not_le.1 hcon) hac
  linarith

theorem flowTime_contOn {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a)
    (hb : ENNReal.ofReal b < criticalIntensity L) : ContinuousOn (flowTime L) (Icc a b) := by
  refine (flowTime_strictMonoOn hL).2.mono fun x hx => (mem_carrier_iff hL).2 ⟨ha.trans hx.1, ?_⟩
  exact (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb

/-- The weighted time integral over log-time endpoints is the intensity integral. -/
theorem wti_eq_integral {L : ℕ} (hL : 1 ≤ L) (f : ℝ≥0 → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    F18.weightedTimeIntegral L (flowTime L a) (flowTime L b) f =
      ∫ v in a..b, flowLambda L v * f v.toNNReal * (flowG L v * chiReal L v) := by
  unfold F18.weightedTimeIntegral
  dsimp only
  have hac : ENNReal.ofReal a < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hab).trans_lt hb
  have hb0 : 0 ≤ b := ha.trans hab
  have hset : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc (flowTime L a) (flowTime L b)} = Ioc a b := by
    ext v
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨hv0, hvc, h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hva
        have := flowTime_le_of_le hL hv0 (not_lt.1 hva) hac
        linarith
      · by_contra hvb
        have := flowTime_lt_of_lt hL hb0 (not_le.1 hvb) hvc
        linarith
    · rintro ⟨h1, h2⟩
      have hvc : ENNReal.ofReal v < criticalIntensity L := (ENNReal.ofReal_le_ofReal h2).trans_lt hb
      exact ⟨ha.trans h1.le, hvc, flowTime_lt_of_lt hL ha h1 hvc,
        flowTime_le_of_le hL (ha.trans h1.le) h2 hb⟩
  have hempty : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc (flowTime L b) (flowTime L a)} = ∅ := by
    have := flowTime_le_of_le hL ha hab hb
    rw [Ioc_eq_empty (not_lt.2 this)]
    simp
  rw [hset, hempty, intervalIntegral.integral_of_le hab, Measure.restrict_empty,
    integral_zero_measure, sub_zero]

theorem wti_one_eq_integral {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    F18.weightedTimeIntegral L (flowTime L a) (flowTime L b) (fun _ => 1) =
      ∫ v in a..b, flowLambda L v * (flowG L v * chiReal L v) := by
  rw [wti_eq_integral hL _ ha hab hb]
  simp only [mul_one]

/-- The first time at which the log-susceptibility reaches a prescribed level. -/
theorem exists_time {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) {t : ℝ} (h1 : flowTime L a ≤ t)
    (h2 : t ≤ flowTime L b) : ∃ y ∈ Icc a b, flowTime L y = t :=
  intermediate_value_Icc hab (flowTime_contOn hL ha hb) ⟨h1, h2⟩

theorem flowTime_zero (L : ℕ) : flowTime L 0 = 0 := by
  simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
    PercLib.Percolation.Bond.chi_intensity_zero]

theorem exists_start {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ENNReal.ofReal x < criticalIntensity L) (hs : entryS0 L ≤ flowTime L x) :
    ∃ y ∈ Icc 0 x, flowTime L y = entryS0 L := by
  have h0 : flowTime L 0 ≤ entryS0 L := by
    rw [flowTime_zero, entryS0_eq]; positivity
  exact exists_time hL le_rfl hx0 hx h0 hs

theorem timeDeriv_neg_of_window {L : ℕ} {x : ℝ} (hlam : 0 < flowLambda L x)
    (hd : 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x) :
    timeDeriv L (flowLambda L) x < 0 := by
  have : 0 < 10 * flowLambda L x ^ 2 := by positivity
  linarith

/-- Along a stopped window the coupling is decreasing and its inverse grows at least linearly in
the log-time. -/
theorem lam_window {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hlam : ∀ x ∈ Icc a b, 0 < flowLambda L x)
    (hd : ∀ x ∈ Icc a b, 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x) :
    StrictAntiOn (flowLambda L) (Icc a b) ∧
    ∀ x ∈ Icc a b, 1 / flowLambda L a + 10 * (flowTime L x - flowTime L a) ≤
      1 / flowLambda L x := by
  have hcx : ∀ x ∈ Icc a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hx0 : ∀ x ∈ Icc a b, 0 ≤ x := fun x hx => ha.trans hx.1
  have hGχ : ∀ x ∈ Icc a b, 0 < flowG L x * chiReal L x := fun x hx =>
    mul_pos (flowG_pos' hL (hx0 x hx) (hcx x hx)) (chiReal_pos (hcx x hx))
  have hdw : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ (flowLambda L) (Ici 0) x ∧
      derivWithin (flowLambda L) (Ici 0) x =
        timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) := by
    intro x hx
    have h1 : derivWithin (flowLambda L) (Ici 0) x =
        timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) := by
      rw [timeDeriv_eq _ (hx0 x hx) (hcx x hx)]
      exact (div_mul_cancel₀ _ (hGχ x hx).ne').symm
    refine ⟨differentiableWithinAt_of_derivWithin_ne_zero ?_, h1⟩
    rw [h1]
    exact (mul_neg_of_neg_of_pos (timeDeriv_neg_of_window (hlam x hx) (hd x hx))
      (hGχ x hx)).ne
  have hdiff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (flowLambda L) x ∧
      deriv (flowLambda L) x = timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) := by
    intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hxpos : 0 < x := ha.trans_lt hx.1
    refine ⟨(hdw x hxI).1.differentiableAt (Ici_mem_nhds hxpos), ?_⟩
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hxpos)]
    exact (hdw x hxI).2
  have hcont : ContinuousOn (flowLambda L) (Icc a b) := fun x hx =>
    ((hdw x hx).1.continuousWithinAt).mono (fun y hy => ha.trans hy.1)
  have hanti : StrictAntiOn (flowLambda L) (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hdiff x hx).2]
    exact mul_neg_of_neg_of_pos (timeDeriv_neg_of_window (hlam x (Ioo_subset_Icc_self hx))
      (hd x (Ioo_subset_Icc_self hx))) (hGχ x (Ioo_subset_Icc_self hx))
  refine ⟨hanti, fun x hx => ?_⟩
  let φ : ℝ → ℝ := fun y => (flowLambda L y)⁻¹ - 10 * flowTime L y
  have hφcont : ContinuousOn φ (Icc a b) :=
    (hcont.inv₀ fun y hy => (hlam y hy).ne').sub ((flowTime_contOn hL ha hb).const_smul (10 : ℝ))
  have hφmono : MonotoneOn φ (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hφcont ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (((hdiff y hy).1.inv (hlam y (Ioo_subset_Icc_self hy)).ne').sub
        ((differentiableAt_flowTime (ha.trans_lt hy.1) (hcx y (Ioo_subset_Icc_self hy))).const_mul
          (10 : ℝ))).differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hyI := Ioo_subset_Icc_self hy
      have hy0 : 0 < y := ha.trans_lt hy.1
      have h1 : HasDerivAt φ (-(deriv (flowLambda L) y) / flowLambda L y ^ 2 -
          10 * deriv (flowTime L) y) y :=
        ((hdiff y hy).1.hasDerivAt.inv (hlam y hyI).ne').sub
          ((differentiableAt_flowTime hy0 (hcx y hyI)).hasDerivAt.const_mul (10 : ℝ))
      rw [h1.deriv, (hdiff y hy).2, deriv_flowTime hy0 (hcx y hyI)]
      have hl := hlam y hyI
      have hdd := hd y hyI
      have hq : 10 ≤ -timeDeriv L (flowLambda L) y / flowLambda L y ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have : -(timeDeriv L (flowLambda L) y * (flowG L y * chiReal L y)) / flowLambda L y ^ 2 -
          10 * (flowG L y * chiReal L y) =
          (-timeDeriv L (flowLambda L) y / flowLambda L y ^ 2 - 10) * (flowG L y * chiReal L y) := by
        field_simp
      rw [this]
      exact mul_nonneg (by linarith) (hGχ y hyI).le
  have := hφmono ⟨le_rfl, hab⟩ hx hx.1
  simp only [φ] at this
  rw [one_div, one_div]
  linarith

end Auxiliary774

end Z6
