module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw

/-! # Scale conversions for the history version of the small-piece bounds -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2709

/-- Changing the scale in a normalization by `lam * N` costs the factor `lam / fl`. -/
theorem rescale {x B : ℝ≥0∞} {fl lam N : ℝ} (hfl : 0 < fl) (hl : 0 < lam) (hN : 0 < N)
    (h : x / ENNReal.ofReal (lam * N) ≤ B) :
    x / ENNReal.ofReal (fl * N) ≤ ENNReal.ofReal (lam / fl) * B := by
  have e : x / ENNReal.ofReal (fl * N) =
      ENNReal.ofReal (lam / fl) * (x / ENNReal.ofReal (lam * N)) := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
      ← ENNReal.ofReal_inv_of_pos (mul_pos hfl hN), ← ENNReal.ofReal_inv_of_pos (mul_pos hl hN),
      ← ENNReal.ofReal_mul (div_pos hl hfl).le]
    congr 2
    field_simp
  rw [e]
  gcongr

/-- The real comparison behind `rescale` at the scale `κ j`. -/
theorem scale_bound {κ j fl c₀ S e e' : ℝ} (hκ : 1 ≤ κ) (hj : 0 < j) (hj₁ : j ≤ 1)
    (hc₀ : 0 < c₀) (hfl : c₀ * j ≤ fl) (hS : 0 ≤ S) (hee : e' ≤ e) (he : e ≤ 1) :
    ENNReal.ofReal (κ * j / fl) * ENNReal.ofReal (S * (κ * j) ^ e) ≤
      ENNReal.ofReal (κ / c₀ * κ * S * j ^ e') := by
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have hfl0 : 0 < fl := lt_of_lt_of_le (mul_pos hc₀ hj) hfl
  rw [← ENNReal.ofReal_mul (div_pos (mul_pos hκ0 hj) hfl0).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : κ * j / fl ≤ κ / c₀ := by
    rw [div_le_div_iff₀ hfl0 hc₀]
    nlinarith only [hfl, hκ0]
  have h2 : (κ * j) ^ e ≤ κ * j ^ e' := by
    rw [Real.mul_rpow hκ0.le hj.le]
    have hk : κ ^ e ≤ κ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hκ he
    have hjj : j ^ e ≤ j ^ e' := Real.rpow_le_rpow_of_exponent_ge hj hj₁ hee
    exact mul_le_mul hk hjj (Real.rpow_nonneg hj.le _) hκ0.le
  calc κ * j / fl * (S * (κ * j) ^ e) ≤ κ / c₀ * (S * (κ * j ^ e')) := by
        gcongr
    _ = κ / c₀ * κ * S * j ^ e' := by ring

end Auxiliary2709
end Z6

end
