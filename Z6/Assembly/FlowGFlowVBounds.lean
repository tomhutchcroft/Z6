module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.FlowgFlowvBounds
import Z6.Assembly.ChiDerivLeChiSq
import Z6.Assembly.MomentGenerator

/-! # Assembly of the subcritical flow bounds -/

public section

open scoped NNReal ENNReal

namespace Z6

/-- **`0 < G, V ≤ 1`** below `β_c`. -/
theorem flowG_flowV_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < flowG L β ∧ flowG L β ≤ 1 ∧ 0 < flowV L β ∧ flowV L β ≤ 1 := by
  exact flowG_flowV_bounds_of_inputs @chi_deriv_le_chi_sq @moment_generator hL hβ

end Z6
