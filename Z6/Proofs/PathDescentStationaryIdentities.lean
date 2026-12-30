module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-!
# Stationary identities for path descent

The identities are rational-function identities in the explicit constants.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

/-- The cycle spatial source has marks at positions zero and one. -/
theorem path_descent_stationary_identities (n : ℕ) (hn : 1 ≤ n) :
    let k := cycleConst
    let σ := fun r : ℕ => 2 * k (r + 1) + ((r : ℝ) + 2) * spatialConst (r + 3)
    (n : ℝ) * k (n + 1) = ((n : ℝ) + 2) * k (n + 2) + k (n + 2) ∧
    ((n : ℝ) + 1) * k (n + 2) = ((n : ℝ) + 3) * k (n + 3) + k (n + 3) ∧
    ((n : ℝ) + 1) * (k (n + 1) + 2 * k (n + 2)) =
      ((n : ℝ) + 2) * (k (n + 2) + 2 * k (n + 3)) + 2 * k (n + 3) +
        (k (n + 2) + 2 * k (n + 3)) + k (n + 1) ∧
    ((n : ℝ) + 1) * σ n =
      ((n : ℝ) + 2) * σ (n + 1) + spatialCycleConst (n + 2) 1 + 2 * k (n + 1) := by
  intro k σ
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
  have hn5 : (n : ℝ) + 5 ≠ 0 := by positivity
  have hn6 : (n : ℝ) + 6 ≠ 0 := by positivity
  have e1 : cycleConst (n + 1) = 6 / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    unfold cycleConst; push_cast; congr 1; ring
  have e2 : cycleConst (n + 2) = 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    unfold cycleConst; push_cast; congr 1; ring
  have e3 : cycleConst (n + 3) = 6 / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
    unfold cycleConst; push_cast; congr 1; ring
  have e4 : spatialConst (n + 3) =
      6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
    unfold spatialConst; push_cast; congr 1; ring
  have e5 : spatialConst (n + 1 + 3) =
      6 / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) := by
    unfold spatialConst; push_cast; congr 1; ring
  have e6 : spatialConst (n + 2 + 2) =
      6 / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) := by
    unfold spatialConst; push_cast; congr 1; ring
  have e7 : cycleConst (n + 1 + 1) = cycleConst (n + 2) := rfl
  have e8 : spatialCycleConst (n + 2) 1 =
      2 * cycleConst (n + 2) + 2 * ((n : ℝ) + 2) * spatialConst (n + 2 + 2) := by
    unfold spatialCycleConst; push_cast; ring
  simp only [σ, k, e7, e8, e5, e4, e3, e2, e1]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · field_simp
    ring
