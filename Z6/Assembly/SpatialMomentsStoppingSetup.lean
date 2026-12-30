module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.SpatialMomentsStoppingSetup
import Z6.Assembly.SpatialMomentFlow

/-! # Spatial moments before the stop -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Moments before the stop.** Below `β_c`, for `N ≥ 1` and `H ≥ 1`: if `Y = M_(2N)/ξ^(2N) ≤ H` (a
time before the first time `Y` reaches `H`), then `M_(2j) ≤ H^(j/N) ξ^(2j)` for every `j ≤ N`
(log-convexity), in particular `M_24 ≤ H ξ^24` when `N ≥ 12`. The claim is pointwise in time; the
stopping rule itself (`H` above twice the entry bound) is a choice and carries no assertion. -/
theorem spatial_moments_stopping_setup {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {N : ℕ} (hN : 1 ≤ N) {H : ℝ} (hH : 1 ≤ H)
    (hY : twoPointMoment L β (2 * N) ≤ H * corrLength L β ^ (2 * N)) :
    (∀ j : ℕ, j ≤ N →
      twoPointMoment L β (2 * j) ≤ H ^ ((j : ℝ) / N) * corrLength L β ^ (2 * j)) ∧
    (12 ≤ N → twoPointMoment L β 24 ≤ H * corrLength L β ^ 24) := by
  exact spatial_moments_stopping_setup_of_inputs
    (fun L hL β hβ0 hβ p => spatial_moment_flow (L := L) hL (β := β) hβ0 hβ p) hβ hN hH hY

end Z6
