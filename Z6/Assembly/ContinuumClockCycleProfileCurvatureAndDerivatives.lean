module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ContinuumClockCycleProfileCurvatureAndDerivatives
import Z6.Proofs.ClockRadialProfilePushforwardIntegral

/-!
# Curvature and derivatives of the continuum clock cycle profile

The radial pushforward integral supplies the radial law for the conditional theorem.
-/

public section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Z6

/-- The uniform derivative bound is for the operator norm of each real Fréchet derivative, over all
physical profile arguments w and all indicated z. -/
theorem continuum_clock_cycle_profile_curvature_and_derivatives
    (R : ℕ) (hR : 2 ≤ R) :
    let S (z : ℝ) (r : ℝ) := (r ^ (R - 2) + r ^ R) * clockRadialKernel z r
    (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∃ hz : F22.IsRadialClockParameter z,
        let f (w : EuclideanSpace ℝ (Fin 6)) := testedTwoFrequencyCycleProfile R hR w z hz
        Integrable (S z) clockRadialMeasure ∧ ContDiff ℝ ∞ f ∧
        -Laplacian.laplacian f 0 = 2 * ∫ r, S z r ∂clockRadialMeasure) ∧
    (∀ j : ℕ, ∃ C > (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∀ hz : F22.IsRadialClockParameter z, ∀ w : EuclideanSpace ℝ (Fin 6),
      ‖iteratedFDeriv ℝ j (fun u => testedTwoFrequencyCycleProfile R hR u z hz) w‖ ≤ C) ∧
    (let f := twoFrequencyCycleProfile 2 (by omega)
     ContDiffAt ℝ 2 f 0 ∧ -Laplacian.laplacian f 0 = 2 * cycleConst 2 + 2 * cycleConst 4 ∧
       -Laplacian.laplacian f 0 = 11 / 5) := by
  exact continuum_clock_cycle_profile_curvature_and_derivatives_of_inputs
    (fun 𝕜 _ Φ hΦ hInt => clock_radial_profile_pushforward_integral (𝕜 := 𝕜) Φ hΦ hInt) R hR

end Z6
