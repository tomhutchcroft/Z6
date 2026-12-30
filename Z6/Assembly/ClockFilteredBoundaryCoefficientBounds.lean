module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockFilteredBoundaryCoefficientBounds
import Z6.Proofs.ClockFilterRadialChangeOfVariables

/-!
# Bounds for the filtered boundary coefficients

The radial change of variables supplies the integral identities used in the coefficient bounds.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace Z6

theorem clock_filtered_boundary_coefficient_bounds (m : ℕ) (hm : 1 ≤ m) :
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let F := clockFilterKernel m 1
    let α := clockFilterAlpha m
    let κ := clockFilterKappa m
    ContDiffAt ℝ (m : ℕ) K₁ (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) K₂ (1 / 4) ∧
    α = clockFilter m K₁ ∧ κ = clockFilter m K₂ ∧
    2 * F / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ α ∧
    α ≤ 25 * F / (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) ∧
    8 * F / (5 * ((m : ℝ) + 2)) ≤ κ ∧
    κ ≤ 5 * F / (2 * ((m : ℝ) + 2)) ∧ α / κ ≤ 2 / ((m : ℝ) + 1) := by
  exact clock_filtered_boundary_coefficient_bounds_of_inputs
    clock_filter_radial_change_of_variables m hm

end Z6
