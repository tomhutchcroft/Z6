module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.EntryStanding
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# One-loop forcings on the stopped window

The stopped one-loop estimates at one third of the tolerance supply all four differentiability
assertions and the three errors. The interval and catalogue premises describe how to obtain the
entry data and choose the tolerance. Here the entry assumptions and the window are already given.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

-- The lower bound on β on the stopped interval, as in TruncatePairContactLossVolumeMarks.
theorem Auxiliary764.beta_pos_of_stopped {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (H : EntryHistory L δ M c₀ K K' T) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T) : 0 < (β : ℝ) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (Auxiliary269.lambda_le_of_stopped hL H hβ hs hT).1

end Z6
