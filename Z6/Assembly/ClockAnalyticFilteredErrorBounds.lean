module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockAnalyticFilteredErrorBounds
import Z6.Assembly.ClockTwoConstantsInnerDiskBound

/-!
# Analytic bounds for the filtered error and its derivative

The two-constants bound on the inner disk supplies the input to the Cauchy estimates.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace Z6

/-- AnalyticOnNhd records holomorphy on a neighbourhood of the closed complex disk. The interval bound
is imposed on the real diameter in ℂ. -/
theorem clock_analytic_filtered_error_bounds (E : ℂ → ℂ) (M ε : ℝ)
    (m : ℕ) (hm : 1 ≤ m)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall (1 / 4 : ℂ) (1 / 8)))
    (hM : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8), ‖E z‖ ≤ M)
    (hε : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) :
    ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε) ∧
    ‖clockFilter m (deriv E)‖ ≤ 32 * ((m : ℝ) + 1) * 8 ^ m * Real.sqrt (M * ε) := by
  exact clock_analytic_filtered_error_bounds_of_inputs
    clock_two_constants_inner_disk_bound E M ε m hm hE hM hε

end Z6
