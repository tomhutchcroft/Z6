module

public import Mathlib

/-!
# Side conditions for the separated-triple short-stretch errors

The large parameter `n`, the radii, and the collection of the input bounds into real numbers.
-/

public section

open Real
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2366

theorem big_N {N d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hN : 0 < N) (hinv : N⁻¹ ≤ d ^ 20) :
    2 ^ 19 ≤ N * d ∧ 2 ^ 20 ≤ N := by
  have h1 : 1 ≤ N * d ^ 20 := by
    have := mul_le_mul_of_nonneg_left hinv hN.le
    rwa [mul_inv_cancel₀ hN.ne'] at this
  have h19 : d ^ 19 ≤ (1 / 2) ^ 19 := pow_le_pow_left₀ hd.le hd2 19
  have hNd : 0 ≤ N * d := by positivity
  have h2 : N * d ^ 20 = (N * d) * d ^ 19 := by ring
  have h3 : 1 ≤ (N * d) * (1 / 2) ^ 19 := by
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h19 hNd)
  have h4 : 2 ^ 19 ≤ N * d := by
    have : (N * d) * (1 / 2) ^ 19 * 2 ^ 19 = N * d := by ring
    nlinarith
  refine ⟨h4, ?_⟩
  have : N * d ≤ N * (1 / 2) := mul_le_mul_of_nonneg_left hd2 hN.le
  linarith

theorem sqrt_mul_rpow {ζ d : ℝ} (hζ : 0 ≤ ζ) (hd : 0 < d) (t : ℝ) :
    Real.sqrt (ζ * d ^ (2 * t)) = Real.sqrt ζ * d ^ t := by
  rw [Real.sqrt_mul hζ, Real.sqrt_eq_rpow (d ^ (2 * t)), ← rpow_mul hd.le]
  congr 2
  ring

theorem radius_ge_two {ζ d N s : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hs1 : s ≤ 1)
    (hζ : 0 ≤ ζ) (hsq : N / 32 ≤ Real.sqrt ζ) (hNd : 2 ^ 19 ≤ N * d) (hN : 2 ^ 20 ≤ N) :
    2 ≤ ζ * d ^ s := by
  have hds : d ≤ d ^ s := by
    simpa using rpow_le_rpow_of_exponent_ge hd hd1 hs1
  have hζN : (N / 32) ^ 2 ≤ ζ := by
    have h := pow_le_pow_left₀ (by positivity) hsq 2
    rwa [Real.sq_sqrt hζ] at h
  have h1 : (N / 32) ^ 2 * d ≤ ζ * d ^ s :=
    mul_le_mul hζN hds hd.le hζ
  have h2 : (N / 32) ^ 2 * d = N * (N * d) / 1024 := by ring
  have h3 : (2 : ℝ) ^ 20 * 2 ^ 19 ≤ N * (N * d) :=
    mul_le_mul hN hNd (by positivity) (by positivity)
  nlinarith

theorem input_le {X x Kp Kz : ℝ} (hX : X ≤ x) (hKp : 0 ≤ Kp) (hKz : 0 ≤ Kz)
    {P z : ℝ≥0∞} (hP : P ≤ ENNReal.ofReal Kp) (hz : z ≤ ENNReal.ofReal Kz)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ENNReal.ofReal X * P ^ (1 / 2 : ℝ) * (1 + z) ^ q ≤
      ENNReal.ofReal (x * ((1 + Kp) * (1 + Kz))) := by
  have hone (K : ℝ) (hK : 0 ≤ K) : 1 ≤ ENNReal.ofReal (1 + K) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hP' : P ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 + Kp) := by
    have h1 : P ≤ ENNReal.ofReal (1 + Kp) := hP.trans (ENNReal.ofReal_le_ofReal (by linarith))
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (hone Kp hKp) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hz' : (1 + z) ^ q ≤ ENNReal.ofReal (1 + Kz) := by
    have h1 : 1 + z ≤ ENNReal.ofReal (1 + Kz) := by
      rw [ENNReal.ofReal_add (by norm_num) hKz, ENNReal.ofReal_one]
      exact add_le_add le_rfl hz
    refine (ENNReal.rpow_le_rpow h1 hq0).trans ?_
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (hone Kz hKz) hq1
  calc ENNReal.ofReal X * P ^ (1 / 2 : ℝ) * (1 + z) ^ q
      ≤ ENNReal.ofReal x * ENNReal.ofReal (1 + Kp) * ENNReal.ofReal (1 + Kz) := by
        gcongr
    _ = ENNReal.ofReal (x * ((1 + Kp) * (1 + Kz))) := by
        rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul' (by positivity), mul_assoc]

end Auxiliary2366

end Z6
