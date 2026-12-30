module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockStoppedScaleConsequencesAlt
public import Z6.Assembly.StoppedRangeSmallness
import Z6.Proofs.ClockGeometricFilterBinomialMass

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

/-!
# Clock geometric filter binomial mass

The unconditional statement is assembled from the stopped scale consequences and stopped range
smallness inputs.
-/

public section

namespace Z6

/-- The binomial probability is its mass at the singleton m. -/
theorem clock_geometric_filter_binomial_mass
    (n : ℝ) (hn : 1 ≤ n) (m N : ℕ) (hm : 1 ≤ m) :
    let p : Set.Icc (0 : ℝ) 1 := ⟨(4 * n)⁻¹, by
      constructor
      · exact inv_nonneg.mpr (by linarith)
      · exact inv_le_one_of_one_le₀ (by linarith)⟩
    let f (z : ℝ) := clockTest n z N
    let W := clockFilter m f
    ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧
    W = (N.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m) ∧
    W = (ProbabilityTheory.binomial N p).real {m} ∧
    (N < m → W = 0) ∧ 0 ≤ W ∧ W ≤ 1 := by
  exact clock_geometric_filter_binomial_mass_of_inputs
    clock_stopped_scale_consequences stopped_range_smallness n hn m N hm

end Z6

end
