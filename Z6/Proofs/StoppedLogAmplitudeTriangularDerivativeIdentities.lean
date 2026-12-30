module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Common.FlowRatesContinuous
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Triangular derivatives for stopped log amplitudes

We differentiate the signed time integral in intensity coordinates, including at the lower
endpoint, and substitute the exact scalar evolution equations.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped ComplexConjugate ContDiff

namespace Z6

namespace Auxiliary777

theorem pos_of_entry {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x)
    (ht : entryS0 L ≤ flowTime L x) : 0 < x := by
  have hr : 0 < entryR L := lt_of_lt_of_le zero_lt_one (one_le_entryR hL)
  exact hx.lt_of_ne fun h => by
    rw [← h, Auxiliary774.flowTime_zero] at ht
    exact (sq_pos_of_pos hr).not_ge ht

theorem weight_continuousOn {L : ℕ} (hL : 1 ≤ L) :
    ContinuousOn (fun b => flowLambda L b * (flowG L b * chiReal L b))
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  have hχ := Auxiliary269.analyticOnNhd_chiReal L
  refine (Common.ParametricScore.flowLambda_continuousOn hL).mul
    (ContinuousOn.mul ?_ hχ.continuousOn)
  refine (hχ.deriv.continuousOn.div (hχ.continuousOn.pow 2)
    (fun _ hb => pow_ne_zero _ (chiReal_pos hb.2).ne')).congr ?_
  intro b hb
  exact flowG_eq_deriv L hb.1

theorem weight_integrable {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (ht : flowTime L a = entryS0 L) :
    IntervalIntegrable (fun x => flowLambda L x * (flowG L x * chiReal L x))
      volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact (weight_continuousOn hL).mono fun x hx =>
    ⟨(pos_of_entry hL ha ht.ge).trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb⟩

end Auxiliary777

end Z6
