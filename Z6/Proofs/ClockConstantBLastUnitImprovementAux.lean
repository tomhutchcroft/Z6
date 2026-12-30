module

public import Mathlib
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.Intensity

/-! Mean value comparison in the time variable along the flow. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary755

theorem carrier_mono {L : ℕ} {c b : ℝ} (hcb : c ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : ENNReal.ofReal c < criticalIntensity L :=
  lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hcb) hb

theorem chiReal_zero (L : ℕ) : chiReal L 0 = 1 := by
  simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]

theorem flowTime_zero (L : ℕ) : flowTime L 0 = 0 := by
  rw [flowTime, chiReal_zero, Real.log_one]

theorem pos_of_flowTime_pos {L : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (h : 0 < flowTime L b) : 0 < b := by
  rcases hb0.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, flowTime_zero] at h
    exact absurd h (lt_irrefl _)

theorem flowTime_mono {L : ℕ} {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have hA := carrier_mono hab hb
  have hχ := chiReal_pos hA
  have hle : chiReal L a ≤ chiReal L b := by
    unfold chiReal
    exact ENNReal.toReal_mono (susceptibility_lt_top hb).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))
  exact Real.log_le_log hχ hle

theorem differentiableAt_chiReal {L : ℕ} {c : ℝ} (hc0 : 0 < c)
    (hc : ENNReal.ofReal c < criticalIntensity L) : DifferentiableAt ℝ (chiReal L) c :=
  (Auxiliary269.analyticOnNhd_chiReal L c ⟨hc0, hc⟩).differentiableAt

theorem differentiableAt_flowTime {L : ℕ} {c : ℝ} (hc0 : 0 < c)
    (hc : ENNReal.ofReal c < criticalIntensity L) : DifferentiableAt ℝ (flowTime L) c :=
  (differentiableAt_chiReal hc0 hc).log (chiReal_pos hc).ne'

theorem deriv_flowTime {L : ℕ} {c : ℝ} (hc0 : 0 < c)
    (hc : ENNReal.ofReal c < criticalIntensity L) :
    deriv (flowTime L) c = flowG L c * chiReal L c := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hc0), derivWithin_flowTime hc0.le hc]

theorem timeDeriv_eq_deriv {L : ℕ} (f : ℝ → ℝ) {c : ℝ} (hc0 : 0 < c)
    (hc : ENNReal.ofReal c < criticalIntensity L) :
    timeDeriv L f c = deriv f c / (flowG L c * chiReal L c) := by
  rw [timeDeriv_eq f hc0.le hc, derivWithin_of_mem_nhds (Ici_mem_nhds hc0)]

/-- Mean value theorem in the time variable. -/
theorem exists_mvt {L : ℕ} {f : ℝ → ℝ} {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ c ∈ Ioo a b, DifferentiableAt ℝ f c)
    (hG : ∀ c ∈ Ioo a b, 0 < flowG L c) :
    ∃ c ∈ Ioo a b, f b - f a = (flowTime L b - flowTime L a) * timeDeriv L f c := by
  have hcar : ∀ c ∈ Icc a b, ENNReal.ofReal c < criticalIntensity L := fun c hc =>
    carrier_mono hc.2 hb
  have hτc : ContinuousOn (flowTime L) (Icc a b) := fun c hc =>
    (differentiableAt_flowTime (lt_of_lt_of_le ha0 hc.1) (hcar c hc)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hab hfc
    (fun x hx => (hfd x hx).hasDerivAt) (flowTime L) (deriv (flowTime L)) hτc
    (fun x hx => (differentiableAt_flowTime (lt_trans ha0 hx.1)
      (hcar x ⟨hx.1.le, hx.2.le⟩)).hasDerivAt)
  refine ⟨c, hc, ?_⟩
  have hc0 : 0 < c := lt_trans ha0 hc.1
  have hcc := hcar c ⟨hc.1.le, hc.2.le⟩
  have hpos : 0 < flowG L c * chiReal L c := mul_pos (hG c hc) (chiReal_pos hcc)
  rw [deriv_flowTime hc0 hcc] at h
  rw [timeDeriv_eq_deriv f hc0 hcc, ← mul_div_assoc, eq_div_iff hpos.ne']
  linarith

/-- A positive `G` at the left end forces strict growth of the time. -/
theorem flowTime_lt_of_flowG_pos {L : ℕ} {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (hG : 0 < flowG L a) :
    flowTime L a < flowTime L b := by
  have haC := carrier_mono hab.le hb
  by_contra hlt
  have hle := flowTime_mono ha0.le hab.le hb
  have heq : flowTime L b = flowTime L a := le_antisymm (not_lt.1 hlt) hle
  have hconst : ∀ x ∈ Icc a b, flowTime L x = flowTime L a := fun x hx =>
    le_antisymm ((flowTime_mono (ha0.le.trans hx.1) hx.2 hb).trans heq.le)
      (flowTime_mono ha0.le hx.1 (carrier_mono hx.2 hb))
  have h1 : HasDerivWithinAt (flowTime L) (deriv (flowTime L) a) (Icc a b) a :=
    (differentiableAt_flowTime ha0 haC).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt (flowTime L) 0 (Icc a b) a :=
    (hasDerivWithinAt_const a (Icc a b) (flowTime L a)).congr hconst (hconst a ⟨le_rfl, hab.le⟩)
  have h3 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩) h1 h2
  rw [deriv_flowTime ha0 haC] at h3
  have := mul_pos hG (chiReal_pos haC)
  linarith

theorem flowB_pos {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : 0 < flowG L b) : 0 < flowB L b := by
  unfold flowB
  exact div_pos (Real.sqrt_pos.2 (flowV_pos hb)) hG

theorem differentiableAt_logB {L : ℕ} {b : ℝ} (hb0 : 0 < b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (hG : 0 < flowG L b) :
    DifferentiableAt ℝ (fun x => Real.log (flowB L x)) b := by
  have hV := flowV_pos hb
  have hdV := Auxiliary645.differentiableAt_flowV hb0 hb
  have hdG := Auxiliary645.differentiableAt_flowG hb0 hb
  have : DifferentiableAt ℝ (fun x => Real.sqrt (flowV L x) / flowG L x) b :=
    (hdV.sqrt hV.ne').div hdG hG.ne'
  exact this.log (flowB_pos hb hG).ne'

theorem timeDeriv_logB {L : ℕ} {b : ℝ} (hb0 : 0 < b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (hG : 0 < flowG L b)
    (hdlG : DifferentiableAt ℝ (fun x => Real.log (flowG L x)) b)
    (hdlV : DifferentiableAt ℝ (fun x => Real.log (flowV L x)) b) :
    timeDeriv L (fun x => Real.log (flowB L x)) b =
      timeDeriv L (fun x => Real.log (flowV L x)) b / 2 -
        timeDeriv L (fun x => Real.log (flowG L x)) b := by
  have hdG := Auxiliary645.differentiableAt_flowG hb0 hb
  have hGev : ∀ᶠ x in 𝓝 b, 0 < flowG L x := hdG.continuousAt.eventually (lt_mem_nhds hG)
  have hcar : ∀ᶠ x in 𝓝 b, ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.continuous_ofReal.tendsto b).eventually (gt_mem_nhds hb)
  have hev : (fun x => Real.log (flowB L x)) =ᶠ[𝓝 b]
      fun x => 1 / 2 * Real.log (flowV L x) - Real.log (flowG L x) := by
    filter_upwards [hGev, hcar] with x hx1 hx2
    have hVx := flowV_pos hx2
    unfold flowB
    rw [Real.log_div (Real.sqrt_pos.2 hVx).ne' hx1.ne', Real.log_sqrt hVx.le]
    ring
  have hd : HasDerivAt (fun x => Real.log (flowB L x))
      (1 / 2 * deriv (fun x => Real.log (flowV L x)) b -
        deriv (fun x => Real.log (flowG L x)) b) b :=
    ((hdlV.hasDerivAt.const_mul (1 / 2)).sub hdlG.hasDerivAt).congr_of_eventuallyEq hev
  rw [timeDeriv_eq_deriv _ hb0 hb, timeDeriv_eq_deriv _ hb0 hb, timeDeriv_eq_deriv _ hb0 hb,
    hd.deriv]
  ring

theorem exists_L_entryJ_le {ε : ℝ} (hε : 0 < ε) :
    ∃ L₃ : ℕ, 1 ≤ L₃ ∧ ∀ L ≥ L₃, entryJ L ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n + 1, by omega, fun L hL => ?_⟩
  have h1 : (2 * L : ℝ) ≤ (rangeCount L : ℝ) := by exact_mod_cast two_mul_le_rangeCount L
  have hLn : (n : ℝ) + 1 ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < rangeCount L := by
    have : (0 : ℝ) < n + 1 := by positivity
    linarith
  unfold entryJ
  rw [inv_le_comm₀ hpos hε]
  have : ε⁻¹ = 1 / ε := by simp
  rw [this]
  linarith

end Auxiliary755
end Z6

end
