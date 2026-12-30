module

public import Mathlib

/-! # ENNReal moment bounds for the deleted pivotal scaled shell moments -/

public section

open scoped ENNReal

namespace Z6.Auxiliary529

theorem one_add_pow_le (y : ℝ) (hy : 0 ≤ y) (p : ℕ) :
    (1 + y) ^ p ≤ 2 ^ p * (1 + y ^ p) := by
  rcases le_total y 1 with h | h
  · have h1 : (1 + y) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
    have h2 : (0 : ℝ) ≤ y ^ p := by positivity
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) p]
  · have h1 : (1 + y) ^ p ≤ (2 * y) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
    have h2 : (2 * y) ^ p = 2 ^ p * y ^ p := mul_pow 2 y p
    have h3 : (0:ℝ) ≤ 2 ^ p := by positivity
    have h4 : y ^ p ≤ 1 + y ^ p := by linarith [(by positivity : (0:ℝ) ≤ 1)]
    rw [h2] at h1
    nlinarith [mul_le_mul_of_nonneg_left h4 h3]

/-- The pointwise bound `x (1 + x/ζ)^p ≤ 2^p (x + ζ^(-p) x^(p+1))` in `ℝ≥0∞`. -/
theorem mul_ofReal_pow_le (x : ℝ≥0∞) (p : ℕ) (ζ : ℝ) (hζ : 0 < ζ) :
    x * ENNReal.ofReal ((1 + x.toReal / ζ) ^ p) ≤
      ENNReal.ofReal (2 ^ p) * (x + ENNReal.ofReal ((ζ ^ p)⁻¹) * x ^ (p + 1)) := by
  have hy : 0 ≤ x.toReal / ζ := by positivity
  have h1 := one_add_pow_le (x.toReal / ζ) hy p
  have he : (x.toReal / ζ) ^ p = (ζ ^ p)⁻¹ * x.toReal ^ p := by
    rw [div_pow, div_eq_inv_mul]
  have h3 : (1 + x.toReal / ζ) ^ p ≤ 2 ^ p * (1 + (ζ ^ p)⁻¹ * x.toReal ^ p) := by
    rw [← he]; exact h1
  have hc : (0 : ℝ) ≤ (ζ ^ p)⁻¹ := by positivity
  have h2 : ENNReal.ofReal ((1 + x.toReal / ζ) ^ p) ≤
      ENNReal.ofReal (2 ^ p) * (1 + ENNReal.ofReal ((ζ ^ p)⁻¹) * ENNReal.ofReal (x.toReal ^ p)) := by
    calc ENNReal.ofReal ((1 + x.toReal / ζ) ^ p)
        ≤ ENNReal.ofReal (2 ^ p * (1 + (ζ ^ p)⁻¹ * x.toReal ^ p)) := ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal (2 ^ p) * (1 + ENNReal.ofReal ((ζ ^ p)⁻¹) *
            ENNReal.ofReal (x.toReal ^ p)) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul hc]
  have h4 : ENNReal.ofReal (x.toReal ^ p) ≤ x ^ p := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left₀ (zero_le) ENNReal.ofReal_toReal_le p
  have h5 : ENNReal.ofReal (x.toReal ^ p) * x ≤ x ^ (p + 1) := by
    calc ENNReal.ofReal (x.toReal ^ p) * x ≤ x ^ p * x := by gcongr
      _ = x ^ (p + 1) := (pow_succ x p).symm
  calc x * ENNReal.ofReal ((1 + x.toReal / ζ) ^ p)
      ≤ x * (ENNReal.ofReal (2 ^ p) * (1 + ENNReal.ofReal ((ζ ^ p)⁻¹) *
            ENNReal.ofReal (x.toReal ^ p))) := by gcongr
    _ = ENNReal.ofReal (2 ^ p) * (x + ENNReal.ofReal ((ζ ^ p)⁻¹) *
            (ENNReal.ofReal (x.toReal ^ p) * x)) := by ring
    _ ≤ ENNReal.ofReal (2 ^ p) * (x + ENNReal.ofReal ((ζ ^ p)⁻¹) * x ^ (p + 1)) := by
          gcongr

end Z6.Auxiliary529

end
