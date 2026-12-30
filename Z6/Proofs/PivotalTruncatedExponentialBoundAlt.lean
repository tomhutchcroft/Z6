module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Assembly.GhostPivotalFactorialBound
public import Z6.Combinatorics.PivotalOrder
public import Z6.Proofs.PivotalTruncatedExponentialBound

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

/-! # Unconditional truncated exponential bound for the pivotal distance -/

public section

namespace Z6

theorem pivotal_truncated_exponential_bound :
    ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
    ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : clusterOff U ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
            (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u := by
  exact pivotal_truncated_exponential_bound_of_inputs
    (fun L hL β hβ h hh hhalf =>
      ghost_pivotal_factorial_bound (L := L) (β := β) hL hβ h hh hhalf)
    (@pivotal_path_order)

end Z6
