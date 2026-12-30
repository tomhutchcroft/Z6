module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Clock stationary solutions and boundary kernels

The target is the conjunction of the stationary profile equations and the normalized homogeneous
boundary kernels; the conditional form takes the two input statements.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace Z6

theorem clock_stationary_solutions_and_boundary_kernels_of_inputs
    (h_clock_stationary_profile_equations :
    (∀ (𝕜 : Type) [RCLike 𝕜] (z : 𝕜), ‖z‖ < 1 →
      let H : 𝕜 → 𝕜 := clockHProfile
      let M : 𝕜 → 𝕜 := clockMCircProfile
      let diff (F : 𝕜 → 𝕜) := if z = 0 then -deriv F 0 else (F 0 - F z) / z
      DifferentiableAt 𝕜 H z ∧ DifferentiableAt 𝕜 M z ∧
      (1 + z) * deriv H z + H z = 2 * diff H + clockCycleProfile z ∧
      (1 + z) * deriv M z + 2 * M z =
        2 * diff M + clockVolumeProfile z - clockCycleProfile z))
    (h_clock_normalized_homogeneous_boundary_kernels :
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let normalized (a : ℝ) (F : ℝ → ℝ) :=
      F 0 = 1 ∧ ContinuousWithinAt F (Set.Ici 0) 0 ∧
      ∀ z > 0, HasDerivAt F ((2 * (F 0 - F z) / z - a * F z) / (1 + z)) z
    normalized 1 K₁ ∧ normalized 2 K₂ ∧
    (∀ z ≥ 0,
      IntervalIntegrable (fun r => (1 - r) * clockRadialKernel z r) volume 0 1 ∧
      IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1) ∧
    (∀ z > 0,
      K₁ z = 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2 ∧
      K₂ z = 2 * (z - Real.log (1 + z)) / z ^ 2) ∧
    (∀ F, normalized 1 F → Set.EqOn F K₁ (Set.Ici 0)) ∧
    (∀ F, normalized 2 F → Set.EqOn F K₂ (Set.Ici 0))) :
    (∀ (𝕜 : Type) [RCLike 𝕜] (z : 𝕜), ‖z‖ < 1 →
      let H : 𝕜 → 𝕜 := clockHProfile
      let M : 𝕜 → 𝕜 := clockMCircProfile
      let diff (F : 𝕜 → 𝕜) := if z = 0 then -deriv F 0 else (F 0 - F z) / z
      DifferentiableAt 𝕜 H z ∧ DifferentiableAt 𝕜 M z ∧
      (1 + z) * deriv H z + H z = 2 * diff H + clockCycleProfile z ∧
      (1 + z) * deriv M z + 2 * M z =
        2 * diff M + clockVolumeProfile z - clockCycleProfile z) ∧
    (let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let normalized (a : ℝ) (F : ℝ → ℝ) :=
      F 0 = 1 ∧ ContinuousWithinAt F (Set.Ici 0) 0 ∧
      ∀ z > 0, HasDerivAt F ((2 * (F 0 - F z) / z - a * F z) / (1 + z)) z
    normalized 1 K₁ ∧ normalized 2 K₂ ∧
    (∀ z ≥ 0,
      IntervalIntegrable (fun r => (1 - r) * clockRadialKernel z r) volume 0 1 ∧
      IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1) ∧
    (∀ z > 0,
      K₁ z = 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2 ∧
      K₂ z = 2 * (z - Real.log (1 + z)) / z ^ 2) ∧
    (∀ F, normalized 1 F → Set.EqOn F K₁ (Set.Ici 0)) ∧
    (∀ F, normalized 2 F → Set.EqOn F K₂ (Set.Ici 0))) :=
  ⟨h_clock_stationary_profile_equations, h_clock_normalized_homogeneous_boundary_kernels⟩

end Z6
