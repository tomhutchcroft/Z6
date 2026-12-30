module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockStationaryProfileEquations
import Z6.Proofs.ClockRadialProfilePushforwardIntegral

/-! # Stationary clock profile equations -/

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace Z6

/-- The equations hold on the real and complex unit disks. At z = 0 the difference quotient is its
removable value −Z′(0), as in the coefficient proof. -/
theorem clock_stationary_profile_equations :
    (∀ (𝕜 : Type) [RCLike 𝕜] (z : 𝕜), ‖z‖ < 1 →
      let H : 𝕜 → 𝕜 := clockHProfile
      let M : 𝕜 → 𝕜 := clockMCircProfile
      let diff (F : 𝕜 → 𝕜) := if z = 0 then -deriv F 0 else (F 0 - F z) / z
      DifferentiableAt 𝕜 H z ∧ DifferentiableAt 𝕜 M z ∧
      (1 + z) * deriv H z + H z = 2 * diff H + clockCycleProfile z ∧
      (1 + z) * deriv M z + 2 * M z =
        2 * diff M + clockVolumeProfile z - clockCycleProfile z) := by
  exact clock_stationary_profile_equations_of_inputs.{0}
    @clock_radial_profile_pushforward_integral

end Z6
