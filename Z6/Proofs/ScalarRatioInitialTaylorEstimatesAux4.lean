module

public import Mathlib

/-!
# Real-variable estimates for the initial Taylor expansion

The algebra of the reciprocal and of the ratio `ω / φ²` from the expansions of `φ` and `ω`, and
the power comparisons for the scale ratio.
-/

public section

namespace Z6
namespace Auxiliary383

/-- From `φ = 1 - ρ + O(ρ²)` and `ω = 1 - (2+u) ρ + O(ρ²)`. -/
theorem arith_core {c ρ p w u d : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4)
    (hcρ : c * ρ ≤ 1 / 4) (hd : 0 ≤ d) (hp : |p - 1 + ρ| ≤ c * ρ ^ 2)
    (hw : |w - 1 + (2 + u) * ρ| ≤ c * ρ ^ 2) (hu : |u| ≤ 2 * d) :
    |p⁻¹ - 1 - ρ| ≤ (12 * c + 8) * ρ ^ 2 ∧
      |w / p ^ 2 - 1| ≤ (12 * c + 8) * (d * ρ + ρ ^ 2) := by
  set e := p - 1 + ρ with he
  have hecρ : |e| ≤ c * ρ ^ 2 := hp
  have hρ2 : c * ρ ^ 2 ≤ ρ / 4 := by nlinarith
  have hp_eq : p = 1 - ρ + e := by rw [he]; ring
  have he_le : |e| ≤ ρ / 4 := hecρ.trans hρ2
  have hpge : 1 / 2 ≤ p := by
    have := abs_le.1 he_le
    nlinarith
  have hppos : 0 < p := by linarith
  have hρsq : ρ ^ 2 ≤ ρ / 4 := by nlinarith
  constructor
  · have hkey : p⁻¹ - 1 - ρ = (ρ ^ 2 - e * (1 + ρ)) / p := by
      field_simp
      rw [hp_eq]; ring
    rw [hkey, abs_div, abs_of_pos hppos, div_le_iff₀ hppos]
    have h1 : |ρ ^ 2 - e * (1 + ρ)| ≤ ρ ^ 2 + c * ρ ^ 2 * (5 / 4) := by
      calc |ρ ^ 2 - e * (1 + ρ)| ≤ |ρ ^ 2| + |e * (1 + ρ)| := abs_sub _ _
        _ = ρ ^ 2 + |e| * (1 + ρ) := by
          rw [abs_of_nonneg (sq_nonneg ρ), abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + ρ)]
        _ ≤ ρ ^ 2 + c * ρ ^ 2 * (5 / 4) := by
          have := mul_le_mul hecρ (by linarith : 1 + ρ ≤ 5 / 4) (by linarith) (by positivity)
          linarith
    refine h1.trans ?_
    nlinarith [mul_nonneg hc (sq_nonneg ρ), sq_nonneg ρ]
  · have hp2 : 1 / 4 ≤ p ^ 2 := by nlinarith
    have hp2pos : 0 < p ^ 2 := by positivity
    have hnum : w - p ^ 2 = (w - 1 + (2 + u) * ρ) - u * ρ - ρ ^ 2 - 2 * (1 - ρ) * e - e ^ 2 := by
      rw [hp_eq]; ring
    have hnb : |w - p ^ 2| ≤ 2 * d * ρ + (3 * c + 1 + 1 / 16) * ρ ^ 2 := by
      rw [hnum]
      have a1 : |w - 1 + (2 + u) * ρ| ≤ c * ρ ^ 2 := hw
      have a2 : |u * ρ| ≤ 2 * d * ρ := by
        rw [abs_mul, abs_of_nonneg hρ0]
        exact mul_le_mul_of_nonneg_right hu hρ0
      have a3 : |ρ ^ 2| = ρ ^ 2 := abs_of_nonneg (sq_nonneg ρ)
      have a4 : |2 * (1 - ρ) * e| ≤ 2 * (c * ρ ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by linarith : 0 ≤ 1 - ρ)]
        have : (1 - ρ) * |e| ≤ 1 * (c * ρ ^ 2) :=
          mul_le_mul (by linarith) hecρ (abs_nonneg _) (by norm_num)
        linarith
      have a5 : |e ^ 2| ≤ ρ ^ 2 / 16 := by
        rw [abs_pow]
        have : |e| ^ 2 ≤ (ρ / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he_le 2
        nlinarith
      calc |w - 1 + (2 + u) * ρ - u * ρ - ρ ^ 2 - 2 * (1 - ρ) * e - e ^ 2|
          ≤ |w - 1 + (2 + u) * ρ| + |u * ρ| + |ρ ^ 2| + |2 * (1 - ρ) * e| + |e ^ 2| := by
            refine (abs_sub _ _).trans ?_
            refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
            refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
            refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
            exact le_rfl
        _ ≤ c * ρ ^ 2 + 2 * d * ρ + ρ ^ 2 + 2 * (c * ρ ^ 2) + ρ ^ 2 / 16 := by
            rw [a3]; linarith
        _ = 2 * d * ρ + (3 * c + 1 + 1 / 16) * ρ ^ 2 := by ring
    have hdiv : |w / p ^ 2 - 1| = |w - p ^ 2| / p ^ 2 := by
      rw [show w / p ^ 2 - 1 = (w - p ^ 2) / p ^ 2 by field_simp, abs_div, abs_of_pos hp2pos]
    rw [hdiv, div_le_iff₀ hp2pos]
    have hr : 0 ≤ d * ρ := mul_nonneg hd hρ0
    nlinarith [mul_nonneg hc (sq_nonneg ρ), sq_nonneg ρ, mul_nonneg hr hc]

/-- `d log (1/d) ≤ 2 √d`. -/
theorem mul_log_le {d : ℝ} (hd : 0 < d) : d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hlog : Real.log (1 / d) = 2 * Real.log (1 / Real.sqrt d) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_sqrt hd.le]
    ring
  have hle : Real.log (1 / Real.sqrt d) ≤ 1 / Real.sqrt d := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 hs)
    linarith
  rw [hlog]
  calc d * (2 * Real.log (1 / Real.sqrt d)) ≤ d * (2 * (1 / Real.sqrt d)) := by
        gcongr
    _ = 2 * Real.sqrt d := by
        rw [show d * (2 * (1 / Real.sqrt d)) = 2 * (d / Real.sqrt d) by ring, Real.div_sqrt]

/-- The Taylor variable is small. -/
theorem rho_le {q R d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hR0 : 0 ≤ R)
    (hR : R ≤ 4 * d ^ (-(1 / 128 : ℝ))) (hq : q ^ 2 ≤ 2 * R ^ 2 * Real.sqrt d) :
    q ^ 2 / 12 ≤ 3 * d ^ (1 / 4 : ℝ) := by
  have h1 : R ^ 2 ≤ 16 * d ^ (-(1 / 64 : ℝ)) := by
    have : (4 * d ^ (-(1 / 128 : ℝ))) ^ 2 = 16 * d ^ (-(1 / 64 : ℝ)) := by
      rw [mul_pow, show ((d ^ (-(1 / 128 : ℝ))) ^ 2) = d ^ (-(1 / 64 : ℝ)) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num]
      norm_num
    rw [← this]
    exact pow_le_pow_left₀ hR0 hR 2
  have h2 : d ^ (-(1 / 64 : ℝ)) * Real.sqrt d ≤ d ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have h3 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have h4 : 0 ≤ d ^ (-(1 / 64 : ℝ)) := Real.rpow_nonneg hd.le _
  have h5 : 0 ≤ d ^ (1 / 4 : ℝ) := Real.rpow_nonneg hd.le _
  have : q ^ 2 ≤ 32 * d ^ (1 / 4 : ℝ) := by
    calc q ^ 2 ≤ 2 * R ^ 2 * Real.sqrt d := hq
      _ ≤ 2 * (16 * d ^ (-(1 / 64 : ℝ))) * Real.sqrt d := by gcongr
      _ = 32 * (d ^ (-(1 / 64 : ℝ)) * Real.sqrt d) := by ring
      _ ≤ 32 * d ^ (1 / 4 : ℝ) := by gcongr
  linarith

/-- The scale at `y` against the scale at `β`. -/
theorem q_le {q R d : ℝ} (hR0 : 0 ≤ R) (hd : 0 < d)
    (hq : q ^ 2 ≤ 2 * R ^ 2 * Real.sqrt d) : q ≤ 2 * R * d ^ (1 / 4 : ℝ) := by
  have hsq : (d ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, Real.sqrt_eq_rpow]
    norm_num
  have h5 : 0 ≤ d ^ (1 / 4 : ℝ) := Real.rpow_nonneg hd.le _
  have h3 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  refine le_of_sq_le_sq ?_ (by positivity)
  calc q ^ 2 ≤ 2 * R ^ 2 * Real.sqrt d := hq
    _ ≤ (2 * R * d ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq]; nlinarith [mul_nonneg (sq_nonneg R) h3]

end Auxiliary383
end Z6

end
