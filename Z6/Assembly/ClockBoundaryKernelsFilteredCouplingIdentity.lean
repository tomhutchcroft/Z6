module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockBoundaryKernelsFilteredCouplingIdentity
import Z6.Proofs.ClockNormalizedHomogeneousBoundaryKernels
import Z6.Proofs.ClockFilterRadialProductIdentities

/-!
# Filtered coupling identity for the clock boundary kernels

Apply the conditional identity to the normalized boundary kernels and the radial product identities.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators ContDiff

namespace Z6

/-- The real kernel identity is on the pole-free domain z > −1. The coefficient β_m integrates the
filtered kernel against the displayed positive density, giving the comparison with α_m. -/
theorem clock_boundary_kernels_filtered_coupling_identity (m : ℕ) (hm : 1 ≤ m) :
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let βm := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * clockFilterKernel m r
    (∀ z : ℝ, -1 < z →
      DifferentiableAt ℝ K₁ z ∧
      IntervalIntegrable (fun r => (1 - r) * (1 + 2 * r) * clockRadialKernel z r) volume 0 1 ∧
      deriv K₁ z + K₁ z + K₂ z =
        2 * ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * clockRadialKernel z r) ∧
    ContDiffAt ℝ (m : ℕ) (fun z => K₁ z + deriv K₁ z) (1 / 4) ∧
    IntervalIntegrable (fun r => (1 - r) * (1 + 2 * r) * clockFilterKernel m r) volume 0 1 ∧
    clockFilter m (fun z => K₁ z + deriv K₁ z) = -clockFilterKappa m + βm ∧
    0 ≤ βm ∧ βm ≤ 3 * clockFilterAlpha m := by
  exact Auxiliary707.clock_boundary_kernels_filtered_coupling_identity_of_inputs
    clock_normalized_homogeneous_boundary_kernels clock_filter_radial_product_identities m hm

end Z6
