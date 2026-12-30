module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockFilteredRadialInversePowerBound
import Z6.Proofs.ClockFilterRadialChangeOfVariables

/-! # Assembly of the clock-filtered radial inverse power bound -/

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

/-- The constant is chosen after j and before m. -/
theorem clock_filtered_radial_inverse_power_bound (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 := by
  exact clock_filtered_radial_inverse_power_bound_of_inputs clock_filter_radial_change_of_variables j

end Z6
