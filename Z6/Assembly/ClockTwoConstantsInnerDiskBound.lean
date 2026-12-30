module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockTwoConstantsInnerDiskBound
import Z6.External.TwoConstantsHalfDisk

/-!
# Two-constants bound on the inner disk

The two-constants theorem on the upper half disk supplies the analytic input.
-/

public section

namespace Z6

/-- The real diameter is embedded in the complex disk, as in
clk:analytic-filter-bound -/
theorem clock_two_constants_inner_disk_bound (E : ℂ → ℂ) (M ε : ℝ)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall (1 / 4 : ℂ) (1 / 8)))
    (hM : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8), ‖E z‖ ≤ M)
    (hε : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) :
    ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 32), ‖E z‖ ≤ Real.sqrt (M * ε) := by
  exact clock_two_constants_inner_disk_bound_of_inputs @two_constants_half_disk E M ε hE hM hε

end Z6
