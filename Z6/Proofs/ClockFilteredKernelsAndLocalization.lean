module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Clock filtered kernels and localization

Conditional on the three input theorems `clock_filter_radial_product_identities`,
`clock_filtered_boundary_coefficient_bounds` and `clock_filtered_radial_inverse_power_bound`,
written out as hypotheses. The only new mathematics is the `r ∈ [0,1]` kernel clause, which is the
case `j = 0`, `k = 1` of the first input for `r > 0` and a constant computation for `r = 0`.
-/

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

namespace Auxiliary676

theorem kernel_clause
    (h_ident : ∀ (m : ℕ), 1 ≤ m →
      ∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
        let g (z : ℝ) := clockRadialKernel z r ^ k
        ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
        clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
        clockFilter m g =
          ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
            ((1 + r / 4) ^ (k - 1))⁻¹)
    (m : ℕ) (hm : 1 ≤ m) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (m : ℕ) (fun z : ℝ => clockRadialKernel z r) (1 / 4) ∧
      clockFilter m (fun z : ℝ => clockRadialKernel z r) = clockFilterKernel m r := by
  intro r hr
  rcases hr.1.eq_or_lt with h0 | hpos
  · subst h0
    have hfun : (fun z : ℝ => clockRadialKernel z (0 : ℝ)) = fun _ => (1 : ℝ) := by
      funext z; simp [clockRadialKernel]
    rw [hfun]
    refine ⟨contDiffAt_const, ?_⟩
    have hm0 : m ≠ 0 := by omega
    simp [clockFilter, clockFilterKernel, iteratedDeriv_const, hm0]
  · obtain ⟨h1, h2, h3, h4⟩ := h_ident m hm 0 (Nat.zero_le _) 1 le_rfl r ⟨hpos, hr.2⟩
    simp only [pow_one] at h2 h4
    refine ⟨h2, ?_⟩
    rw [h4]
    simp

end Auxiliary676

theorem clock_filtered_kernels_and_localization_of_inputs
    (h_clock_filter_radial_product_identities : ∀ (m : ℕ), 1 ≤ m →
      ∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
        let g (z : ℝ) := clockRadialKernel z r ^ k
        ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
        clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
        clockFilter m g =
          ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
            ((1 + r / 4) ^ (k - 1))⁻¹)
    (h_clock_filtered_boundary_coefficient_bounds : ∀ (m : ℕ), 1 ≤ m →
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
      κ ≤ 5 * F / (2 * ((m : ℝ) + 2)) ∧ α / κ ≤ 2 / ((m : ℝ) + 1))
    (h_clock_filtered_radial_inverse_power_bound : ∀ (j : ℕ),
      ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
        let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
        Integrable f clockRadialMeasure ∧
        (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3) :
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
  refine ⟨fun m hm => ⟨Auxiliary676.kernel_clause h_clock_filter_radial_product_identities m hm,
    clockFilterKernel_one m, h_clock_filter_radial_product_identities m hm,
    h_clock_filtered_boundary_coefficient_bounds m hm⟩,
    h_clock_filtered_radial_inverse_power_bound⟩

end Z6
