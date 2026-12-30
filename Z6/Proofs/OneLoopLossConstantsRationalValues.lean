module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec6

/-!
# One-loop loss constants: rational values

The values are direct evaluations of the closed formulas for the cycle, spatial and spatial cycle
constants.
-/

open Classical Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

public section

namespace Z6

/-- spatialCycleConst 2 1 is the paper's spatial cycle coefficient σ₂^C. -/
theorem one_loop_loss_constants_rational_values_of_inputs
    (h_path_descent_stationary_identities : ∀ (n : ℕ) (_hn : 1 ≤ n),
      let k := cycleConst
      let σ := fun r : ℕ => 2 * k (r + 1) + ((r : ℝ) + 2) * spatialConst (r + 3)
      (n : ℝ) * k (n + 1) = ((n : ℝ) + 2) * k (n + 2) + k (n + 2) ∧
      ((n : ℝ) + 1) * k (n + 2) = ((n : ℝ) + 3) * k (n + 3) + k (n + 3) ∧
      ((n : ℝ) + 1) * (k (n + 1) + 2 * k (n + 2)) =
        ((n : ℝ) + 2) * (k (n + 2) + 2 * k (n + 3)) + 2 * k (n + 3) +
          (k (n + 2) + 2 * k (n + 3)) + k (n + 1) ∧
      ((n : ℝ) + 1) * σ n =
        ((n : ℝ) + 2) * σ (n + 1) + spatialCycleConst (n + 2) 1 + 2 * k (n + 1)) :
    cycleConst 2 = 1 ∧ cycleConst 3 = 1 / 4 ∧ spatialConst 4 = 1 / 20 ∧
    2 * cycleConst 2 + 3 * spatialConst 4 = 43 / 20 ∧ spatialCycleConst 2 1 = 11 / 5 ∧
    (1 : ℝ) + 2 = 3 ∧ (3 : ℝ) * (3 / 2) + 6 * (1 / 4 + 3 / 2) = 15 ∧
    (11 : ℝ) / 5 + 2 * (43 / 20) = 13 / 2 := by
  have _ := h_path_descent_stationary_identities
  have h2 : cycleConst 2 = 1 := by
    unfold cycleConst; norm_num
  have h3 : cycleConst 3 = 1 / 4 := by
    unfold cycleConst; norm_num
  have h4 : spatialConst 4 = 1 / 20 := by
    unfold spatialConst; norm_num
  have h5 : spatialCycleConst 2 1 = 11 / 5 := by
    unfold spatialCycleConst
    rw [h2, show spatialConst (2 + 2) = 1 / 20 from h4]
    norm_num
  refine ⟨h2, h3, h4, ?_, h5, by norm_num, by norm_num, by norm_num⟩
  rw [h2, h4]; norm_num

end Z6

end
