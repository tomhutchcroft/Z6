module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Bridge.Law
import Z6.Foundations.FlowVariables
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import PercLib.Percolation.Bond.Intensity

public section

open Filter MeasureTheory UnitAddTorus
open Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace ClockHalvingBlockDiscrepancyBound

private theorem chiReal_eq_cluster_integral {L : ℕ} {b : ℝ}
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ)
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

private theorem analyticOnNhd_chiReal (L : ℕ) :
    AnalyticOnNhd ℝ (chiReal L)
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  let U : Set ℝ := {b | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L}
  have hU : IsOpen U := isOpen_Ioi.inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hAnalytic : AnalyticOnNhd ℝ
      (fun b : ℝ => ∫ ω,
        ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ)
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal)) U := by
    have heq : U = {b : ℝ | 0 < b ∧
        (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
          (Bridge.boxKernel L) 0} := by
      ext b
      simp only [U, Set.mem_ofPred_eq, ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
      rfl
    rw [heq]
    simpa only [pow_one] using
      (PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
        (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
        (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ) 1)
  exact hAnalytic.congr hU (fun b hb => (chiReal_eq_cluster_integral hb.2).symm)

theorem time_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have ha' : ENNReal.ofReal a < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hab).trans_lt hb
  apply Real.log_le_log (chiReal_pos ha')
  exact ENNReal.toReal_mono (susceptibility_lt_top (β := b.toNNReal) hb).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))

private theorem chi_contOn {L : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x) : ContinuousOn (chiReal L) (Icc a b) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hxc : ENNReal.ofReal 0 < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    have hne : derivWithin (chiReal L) (Ici 0) 0 ≠ 0 := by
      intro h0
      have := hG 0 hx
      rw [flowG, h0] at this
      simp at this
    exact (differentiableWithinAt_of_derivWithin_ne_zero hne).continuousWithinAt.mono
      (fun y hy => ha.trans hy.1)
  · have hxpos : 0 < x := lt_of_le_of_ne (ha.trans hx.1) (Ne.symm hx0)
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    exact ((analyticOnNhd_chiReal L x ⟨hxpos, hxc⟩).continuousAt).continuousWithinAt

private theorem time_strict {L : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x) : flowTime L a < flowTime L b := by
  have hcx : ∀ x ∈ Icc a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hcont : ContinuousOn (flowTime L) (Icc a b) :=
    (chi_contOn ha hb hG).log (fun x hx => (chiReal_pos (hcx x hx)).ne')
  have hmono : StrictMonoOn (flowTime L) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have h1 := derivWithin_flowTime (L := L) hx0.le (hcx x (Ioo_subset_Icc_self hx))
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at h1
    rw [h1]
    exact mul_pos (hG x (Ioo_subset_Icc_self hx)) (chiReal_pos (hcx x (Ioo_subset_Icc_self hx)))
  exact hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

/-- Logarithmic version of the integral bound on a compact interval of the carrier. -/
private theorem analysis_log {L : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hdG : ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x)
    (hdl : ∀ x ∈ Icc a b, DifferentiableAt ℝ (flowLambda L) x)
    (hl : ∀ x ∈ Icc a b, 0 < flowLambda L x)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x)
    (hd : ∀ x ∈ Icc a b, 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x) :
    IntervalIntegrable (fun x => flowLambda L x * (flowG L x * chiReal L x)) volume a b ∧
      ∫ x in a..b, flowLambda L x * (flowG L x * chiReal L x) ≤
        (Real.log (flowLambda L a) - Real.log (flowLambda L b)) / 10 := by
  have hcx : ∀ x ∈ Icc a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hlc : ContinuousOn (flowLambda L) (Icc a b) := fun x hx =>
    (hdl x hx).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (flowG L) (Icc a b) := by
    have h1 : ContinuousOn (fun x => Real.exp (Real.log (flowG L x))) (Icc a b) := fun x hx =>
      (Real.continuous_exp.continuousAt.comp (hdG x hx).continuousAt).continuousWithinAt
    refine h1.congr (fun x hx => ?_)
    exact (Real.exp_log (hG x hx)).symm
  have hχc := chi_contOn ha hb hG
  have hfc : ContinuousOn (fun x => flowLambda L x * (flowG L x * chiReal L x))
      (Icc a b) := hlc.mul (hGc.mul hχc)
  have hint : IntegrableOn (fun x => flowLambda L x * (flowG L x * chiReal L x))
      (Icc a b) volume := hfc.integrableOn_Icc
  refine ⟨hfc.intervalIntegrable_of_Icc hab.le, ?_⟩
  let g : ℝ → ℝ := fun x => -(Real.log (flowLambda L x)) / 10
  let g' : ℝ → ℝ := fun x =>
    -(timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) / flowLambda L x) / 10
  have hgc : ContinuousOn g (Icc a b) :=
    (ContinuousOn.log hlc (fun x hx => (hl x hx).ne')).neg.div_const _
  have hder : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x := by
    intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have hGχ : 0 < flowG L x * chiReal L x := mul_pos (hG x hxI) (chiReal_pos (hcx x hxI))
    have h1 : deriv (flowLambda L) x =
        timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) := by
      rw [timeDeriv_eq _ hx0.le (hcx x hxI), derivWithin_of_mem_nhds (Ici_mem_nhds hx0)]
      exact (div_mul_cancel₀ _ hGχ.ne').symm
    have h2 : HasDerivAt (flowLambda L)
        (timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x)) x := by
      rw [← h1]; exact (hdl x hxI).hasDerivAt
    have h3 := (h2.log (hl x hxI).ne').neg.div_const 10
    exact h3.hasDerivWithinAt
  have hle : ∀ x ∈ Ioo a b,
      flowLambda L x * (flowG L x * chiReal L x) ≤ g' x := by
    intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hGχ : 0 < flowG L x * chiReal L x :=
      mul_pos (hG x hxI) (chiReal_pos (hcx x hxI))
    have ha0 := hl x hxI
    have hdx := hd x hxI
    set lam := flowLambda L x
    set td := timeDeriv L (flowLambda L) x
    set P := flowG L x * chiReal L x
    have e : g' x - lam * P = P * (-td - 10 * lam ^ 2) / (10 * lam) := by
      simp only [g', P, td, lam]
      field_simp
    have : 0 ≤ P * (-td - 10 * lam ^ 2) / (10 * lam) :=
      div_nonneg (mul_nonneg hGχ.le (by linarith)) (by positivity)
    linarith
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le hgc hder hint hle
  refine key.trans ?_
  simp only [g]
  apply le_of_eq
  ring

/-- Pointwise facts supplied by the stopped-scale consequences. -/
@[expose] def PtFacts (L : ℕ) (T : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
    entryS0 L ≤ flowTime L x → flowTime L x ≤ T →
    DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x ∧
    DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
    10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x

/-- One block `[s, t]`: integrability, and the weighted time integral with test function one
is at most the logarithmic drop of the coupling over the block, divided by ten. -/
theorem block {L : ℕ} {T : ℝ} (hP : PtFacts L T) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    (htc : ENNReal.ofReal t < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s)
    (hT : flowTime L t ≤ T) :
    IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
        volume s t ∧
      F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) ≤
        (Real.log (flowLambda L s) - Real.log (flowLambda L t)) / 10 := by
  have hcx : ∀ x : ℝ, x ≤ t → ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx).trans_lt htc
  have hpt' : ∀ x : ℝ, s ≤ x → x ≤ t →
      DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x ∧
      DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    intro x h1 h2
    exact hP x (hs0.trans h1) (hcx x h2)
      (hs.trans (time_mono h1 (hcx x h2))) ((time_mono h2 htc).trans hT)
  obtain ⟨hint, hbound⟩ := analysis_log (a := s) (b := t) hs0 hst htc
    (fun x hx => (hpt' x hx.1 hx.2).1) (fun x hx => (hpt' x hx.1 hx.2).2.1)
    (fun x hx => (hpt' x hx.1 hx.2).2.2.1) (fun x hx => (hpt' x hx.1 hx.2).2.2.2.1)
    (fun x hx => (hpt' x hx.1 hx.2).2.2.2.2)
  refine ⟨hint, ?_⟩
  have hts : flowTime L s ≤ flowTime L t := time_mono hst.le htc
  have hS : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc (flowTime L s) (flowTime L t)} = Ioc s t := by
    ext v
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨hv0, hvc, hv1, hv2⟩
      have h1 : s < v := by
        by_contra hcon
        have := time_mono (not_lt.1 hcon) (hcx s hst.le)
        linarith
      refine ⟨h1, ?_⟩
      by_contra hcon
      have hbv : t < v := not_le.1 hcon
      have hG : ∀ x ∈ Icc t v, 0 < flowG L x := by
        intro x hx
        have hx0 : 0 ≤ x := hs0.trans (hst.le.trans hx.1)
        have hxc : ENNReal.ofReal x < criticalIntensity L :=
          (ENNReal.ofReal_le_ofReal hx.2).trans_lt hvc
        have hs1 : flowTime L t ≤ flowTime L x := time_mono hx.1 hxc
        have hs2 : flowTime L x ≤ flowTime L v := time_mono hx.2 hvc
        exact (hP x hx0 hxc (hs.trans (hts.trans hs1)) (hs2.trans (hv2.trans hT))).2.2.2.1
      have := time_strict (L := L) (hs0.trans hst.le) hbv hvc hG
      linarith
    · rintro ⟨h1, h2⟩
      have hv0 : 0 ≤ v := hs0.trans h1.le
      refine ⟨hv0, hcx v h2, ?_, time_mono h2 htc⟩
      refine time_strict hs0 h1 (hcx v h2) (fun x hx => ?_)
      exact (hpt' x hx.1 (hx.2.trans h2)).2.2.2.1
  have hS' : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc (flowTime L t) (flowTime L s)} = ∅ := by
    ext v
    simp only [mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
    rintro ⟨-, -, h1, h2⟩
    linarith
  have hval : F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) =
      ∫ x in s..t, flowLambda L x * (flowG L x * chiReal L x) := by
    unfold F18.weightedTimeIntegral
    simp only [hS, hS', Measure.restrict_empty, integral_zero_measure, sub_zero]
    rw [intervalIntegral.integral_of_le hst.le]
    refine setIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
    simp only [mul_one]
  rw [hval]
  exact hbound

end ClockHalvingBlockDiscrepancyBound

end Z6
