module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux5

/-! # Dyadic bin bound for the deleted pivotal scaled shell moments -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary529

theorem pow_two_mul_le_exp (a d R β : ℝ) (j : ℕ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hR : 0 < R)
    (hβ : 0 < β) :
    (a * d) ^ (2 * j) ≤
      R ^ j * ((2 * j).factorial * (4 / β) ^ (2 * j) *
        Real.exp (β * a * d / (4 * Real.sqrt R))) := by
  have hsq : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  set x : ℝ := a * d / Real.sqrt R with hxdef
  have hx0 : 0 ≤ x := by positivity
  have had : a * d = x * Real.sqrt R := by
    rw [hxdef]; field_simp
  have hpow : (Real.sqrt R) ^ (2 * j) = R ^ j := by
    rw [pow_mul, Real.sq_sqrt hR.le]
  have hexp : Real.exp (β * x / 4) = Real.exp (β * a * d / (4 * Real.sqrt R)) := by
    congr 1
    rw [hxdef]
    field_simp
  have hbound := Z6.Auxiliary529.pow_le_factorial_mul_exp β x hβ hx0 (2 * j)
  rw [hexp] at hbound
  calc (a * d) ^ (2 * j) = x ^ (2 * j) * R ^ j := by
        rw [had, mul_pow, hpow]
    _ ≤ ((2 * j).factorial * (4 / β) ^ (2 * j) *
          Real.exp (β * a * d / (4 * Real.sqrt R))) * R ^ j := by
        gcongr
    _ = R ^ j * ((2 * j).factorial * (4 / β) ^ (2 * j) *
          Real.exp (β * a * d / (4 * Real.sqrt R))) := by ring

end Z6.Auxiliary529

end
