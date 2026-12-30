module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockFilteredKernelsAndLocalization
import Z6.Proofs.ClockFilterRadialProductIdentities
import Z6.Assembly.ClockFilteredBoundaryCoefficientBounds
import Z6.Assembly.ClockFilteredRadialInversePowerBound

/-! # Filtered clock kernels and localization -/

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace Z6

private lemma radialProductIdentities :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
      let g (z : ℝ) := clockRadialKernel z r ^ k
      ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
      clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
      clockFilter m g =
        ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
          ((1 + r / 4) ^ (k - 1))⁻¹ := by
  intro m hm
  exact clock_filter_radial_product_identities m hm

private lemma boundaryCoefficientBounds :
    ∀ (m : ℕ), 1 ≤ m →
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
  intro m hm
  exact clock_filtered_boundary_coefficient_bounds m hm

private lemma radialInversePowerBound :
    ∀ (j : ℕ),
    ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 := by
  intro j
  exact clock_filtered_radial_inverse_power_bound j

/-- The kernel, derivative identities and boundary coefficient bounds hold for every positive m. For
localization the constant depends only on j. -/
theorem clock_filtered_kernels_and_localization :
    (∀ (m : ℕ), 1 ≤ m →
      (∀ r ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ (m : ℕ) (fun z : ℝ => clockRadialKernel z r) (1 / 4) ∧
        clockFilter m (fun z : ℝ => clockRadialKernel z r) = clockFilterKernel m r) ∧
      clockFilterKernel m 1 = 4 / 5 * (1 / 5) ^ m ∧
      (∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
      let g (z : ℝ) := clockRadialKernel z r ^ k
      ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
      clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
      clockFilter m g =
        ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
          ((1 + r / 4) ^ (k - 1))⁻¹) ∧
      (let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let F := clockFilterKernel m 1
    let α := clockFilterAlpha m
    let κ := clockFilterKappa m
    ContDiffAt ℝ (m : ℕ) K₁ (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) K₂ (1 / 4) ∧
    α = clockFilter m K₁ ∧ κ = clockFilter m K₂ ∧
    2 * F / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ α ∧
    α ≤ 25 * F / (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) ∧
    8 * F / (5 * ((m : ℝ) + 2)) ≤ κ ∧
    κ ≤ 5 * F / (2 * ((m : ℝ) + 2)) ∧ α / κ ≤ 2 / ((m : ℝ) + 1))) ∧
    (∀ j : ℕ, ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3) := by
  exact clock_filtered_kernels_and_localization_of_inputs
    radialProductIdentities boundaryCoefficientBounds radialInversePowerBound

end Z6
