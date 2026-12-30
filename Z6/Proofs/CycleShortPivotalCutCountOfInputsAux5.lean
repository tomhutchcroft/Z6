module

public import Mathlib

/-!
# Elementary bounds for the short-cut mass

Real and extended-real inequalities used to compare the cut count with the normalised pivotal
polynomial, and to split the polynomial into a capped part and one tail per contact.
-/

public section

open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2117

theorem real_count_bound {nχ lam Ca C1 e : ℝ} (hn : 0 < nχ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hCa0 : 0 < Ca) (he : 0 < e) (hCa : nχ⁻¹ ≤ Ca * lam ^ e) (hC1 : 0 ≤ C1)
    (m : ℕ) (hm : (m : ℝ) ≤ nχ * lam ^ e) (N : ℝ) (hN : 0 ≤ N) (j : ℕ) :
    C1 * ((m : ℝ) + 1) * (1 + N) ^ j ≤
      C1 * (1 + Ca) ^ (j + 1) * nχ ^ (j + 1) * lam ^ e * (1 + N / nχ) ^ j := by
  have hle : lam ^ e ≤ 1 := Real.rpow_le_one hlam0.le hlam1 he.le
  have hpos : 0 < lam ^ e := Real.rpow_pos_of_pos hlam0 e
  have h1 : 1 ≤ Ca * nχ * lam ^ e := by
    have := mul_le_mul_of_nonneg_left hCa hn.le
    rw [mul_inv_cancel₀ hn.ne'] at this
    linarith [this]
  have h2 : 1 ≤ Ca * nχ := by nlinarith [mul_pos hCa0 hn]
  have hm1 : (m : ℝ) + 1 ≤ (1 + Ca) * nχ * lam ^ e := by nlinarith
  have hN1 : 1 + N ≤ (1 + Ca) * nχ * (1 + N / nχ) := by
    have : (1 + Ca) * nχ * (1 + N / nχ) = (1 + Ca) * (nχ + N) := by
      field_simp
    rw [this]
    nlinarith [mul_nonneg hCa0.le hN]
  have hp : (1 + N) ^ j ≤ ((1 + Ca) * nχ * (1 + N / nχ)) ^ j :=
    pow_le_pow_left₀ (by linarith) hN1 j
  calc C1 * ((m : ℝ) + 1) * (1 + N) ^ j
      ≤ C1 * ((1 + Ca) * nχ * lam ^ e) * ((1 + Ca) * nχ * (1 + N / nχ)) ^ j := by
        gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

theorem pw_split (n0 n1 n01 B cap : ℝ≥0∞) (h : n01 ≤ n0 + n1) (j k : ℕ) :
    (1 + n01) ^ j * B ^ k ≤ cap +
      (if cap < (1 + n0) ^ (2 * j) * B ^ k then (1 + n0) ^ (2 * j) * B ^ k else 0) +
      (if cap < (1 + n1) ^ (2 * j) * B ^ k then (1 + n1) ^ (2 * j) * B ^ k else 0) := by
  have h1 : 1 + n01 ≤ (1 + n0) * (1 + n1) := by
    calc 1 + n01 ≤ 1 + (n0 + n1) := by gcongr
      _ ≤ (1 + n0) * (1 + n1) := by
        have : (1 + n0) * (1 + n1) = (1 + (n0 + n1)) + n0 * n1 := by ring
        rw [this]
        exact le_self_add
  have h2 : (1 + n01) ^ j ≤ (1 + n0) ^ j * (1 + n1) ^ j := by
    calc (1 + n01) ^ j ≤ ((1 + n0) * (1 + n1)) ^ j := by gcongr
      _ = _ := mul_pow _ _ _
  set u := (1 + n0) ^ j
  set v := (1 + n1) ^ j
  set b := B ^ k
  have e0 : (1 + n0) ^ (2 * j) = u * u := by rw [two_mul, pow_add]
  have e1 : (1 + n1) ^ (2 * j) = v * v := by rw [two_mul, pow_add]
  rw [e0, e1]
  have hX : (1 + n01) ^ j * b ≤ u * v * b := by gcongr
  have hite : ∀ w : ℝ≥0∞, w ≤ cap ∨ w ≤ (if cap < w then w else 0) := by
    intro w
    by_cases hc : cap < w
    · exact Or.inr (by simp [hc])
    · exact Or.inl (not_lt.mp hc)
  have hcap : cap ≤ cap + (if cap < u * u * b then u * u * b else 0) +
      (if cap < v * v * b then v * v * b else 0) := le_self_add.trans le_self_add
  have hP1 : (if cap < v * v * b then v * v * b else 0) ≤ cap +
      (if cap < u * u * b then u * u * b else 0) +
      (if cap < v * v * b then v * v * b else 0) := le_add_self
  have hP0 : (if cap < u * u * b then u * u * b else 0) ≤ cap +
      (if cap < u * u * b then u * u * b else 0) +
      (if cap < v * v * b then v * v * b else 0) := le_add_self.trans le_self_add
  rcases le_total u v with huv | huv
  · have h3 : u * v * b ≤ v * v * b := by gcongr
    rcases hite (v * v * b) with hh | hh
    · exact hX.trans (h3.trans (hh.trans hcap))
    · exact hX.trans (h3.trans (hh.trans hP1))
  · have h3 : u * v * b ≤ u * u * b := by gcongr
    rcases hite (u * u * b) with hh | hh
    · exact hX.trans (h3.trans (hh.trans hcap))
    · exact hX.trans (h3.trans (hh.trans hP0))

theorem final_real {lam C2 nχ Ct e κ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hC2 : 0 ≤ C2)
    (hn : 0 < nχ) (hCt : 0 ≤ Ct) (hκ : 0 ≤ κ) (j : ℕ) :
    C2 * nχ ^ (j + 1) * lam ^ e * lam ^ (-κ) * (6 * lam) +
      2 * (C2 * nχ ^ (j + 1) * lam ^ e * (Ct * lam)) ≤
      C2 * (6 + 2 * Ct) * lam ^ (e - κ) * (lam * nχ ^ (j + 1)) := by
  have h1 : 1 ≤ lam ^ (-κ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam0 hlam1 (by linarith)
  have h2 : lam ^ (e - κ) = lam ^ e * lam ^ (-κ) := by
    rw [sub_eq_add_neg, Real.rpow_add hlam0]
  rw [h2]
  have hq : 0 ≤ C2 * nχ ^ (j + 1) * lam ^ e * lam :=
    mul_nonneg (mul_nonneg (mul_nonneg hC2 (by positivity)) (by positivity)) hlam0.le
  nlinarith [mul_nonneg hq (mul_nonneg hCt (sub_nonneg.mpr h1))]

theorem ofReal_pow_rpow {lam ν : ℝ} (hlam : 0 < lam) (s : ℕ) :
    ENNReal.ofReal (lam ^ (-ν)) ^ s = ENNReal.ofReal (lam ^ (-(ν * s))) := by
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul_natCast hlam.le]
  congr 2
  ring

theorem phi_dom (t a b y n : ℝ≥0∞) (j k : ℕ) (g : ℝ) :
    y * (if t ^ (2 * j + k + 1) < (1 + n) ^ (2 * j) * (a + b) ^ k
        then (1 + n) ^ (2 * j) * (a + b) ^ k else 0) ≤
      (if t < 1 + a + b + y + n then
        (1 + a + b + y + n) ^ (((2 * j + k + 1 : ℕ) : ℝ)) * y ^ (1 : ℝ) *
          ENNReal.ofReal (g ^ (-(0 : ℝ))) else 0) := by
  set X := 1 + a + b + y + n with hX
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
  have hn : 1 + n ≤ X := by
    rw [hX]
    gcongr
    exact le_add_right (le_add_right (le_add_right le_rfl))
  have hab : a + b ≤ X := by
    have h1 : a + b ≤ 1 + a + b := by
      rw [add_assoc 1 a b]
      exact le_add_self
    exact h1.trans (le_self_add.trans le_self_add)
  have hP : (1 + n) ^ (2 * j) * (a + b) ^ k ≤ X ^ (2 * j + k + 1) := by
    calc (1 + n) ^ (2 * j) * (a + b) ^ k ≤ X ^ (2 * j) * X ^ k := by gcongr
      _ = X ^ (2 * j + k) := (pow_add _ _ _).symm
      _ ≤ X ^ (2 * j + k + 1) := pow_le_pow_right₀ hX1 (by omega)
  by_cases ht : t < X
  · simp only [ht, ↓reduceIte]
    have e1 : ENNReal.ofReal (g ^ (-(0 : ℝ))) = 1 := by simp
    rw [ENNReal.rpow_natCast, ENNReal.rpow_one, e1, mul_one, mul_comm]
    split_ifs
    · gcongr
    · simp
  · simp only [ht, ↓reduceIte]
    have : ¬ (t ^ (2 * j + k + 1) < (1 + n) ^ (2 * j) * (a + b) ^ k) := by
      rw [not_lt]
      exact hP.trans (pow_le_pow_left₀ zero_le (not_lt.mp ht) _)
    simp only [this, ↓reduceIte, mul_zero, zero_le]

end Auxiliary2117
end Z6

end
