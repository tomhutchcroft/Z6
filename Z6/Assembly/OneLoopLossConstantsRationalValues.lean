module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.OneLoopLossConstantsRationalValues
public import Z6.Proofs.PathDescentStationaryIdentities

/-!
# Rational values of the one-loop loss constants

The stationary identities for path descent supply the premise of the conditional theorem.
-/

public section

open Classical MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

/-- spatialCycleConst 2 1 is the paper's spatial cycle coefficient σ₂^C. -/
theorem one_loop_loss_constants_rational_values :
    cycleConst 2 = 1 ∧ cycleConst 3 = 1 / 4 ∧ spatialConst 4 = 1 / 20 ∧
    2 * cycleConst 2 + 3 * spatialConst 4 = 43 / 20 ∧ spatialCycleConst 2 1 = 11 / 5 ∧
    (1 : ℝ) + 2 = 3 ∧ (3 : ℝ) * (3 / 2) + 6 * (1 / 4 + 3 / 2) = 15 ∧
    (11 : ℝ) / 5 + 2 * (43 / 20) = 13 / 2 := by
  exact one_loop_loss_constants_rational_values_of_inputs path_descent_stationary_identities

end Z6
