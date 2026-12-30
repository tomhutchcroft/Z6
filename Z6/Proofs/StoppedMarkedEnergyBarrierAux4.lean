module

public import Mathlib

/-!
# Small-coupling absorption

Elementary asymptotics: `C (log (1/x))^2 x^a` is eventually at most `1` as `x → 0+`.
-/

public section

open Filter Set Topology

namespace Z6
namespace StoppedMarkedEnergyBarrierAuxAlt

/-- For `a > 0`, `C H² x^a ≤ 1` and `H ≥ 1` for all small `x > 0`, where `H = log (1/x)`. -/
theorem aux26_small (C a : ℝ) (ha : 0 < a) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      1 ≤ Real.log (1 / x) ∧ C * Real.log (1 / x) ^ 2 * x ^ a ≤ 1 := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) ha).def
    (c := 1 / (|C| + 1)) (by positivity)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp (hlo.and (eventually_ge_atTop (Real.exp 1)))
  set Y := max y₀ (Real.exp 1) with hY
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)
  refine ⟨1 / Y, by positivity, fun x hx hxY => ?_⟩
  set y := 1 / x with hy
  have hypos : 0 < y := by positivity
  have hyY : Y ≤ y := by
    rw [hy, le_div_iff₀ hx]
    rwa [le_div_iff₀ hYpos, mul_comm] at hxY
  obtain ⟨h1, h2⟩ := hy₀ y ((le_max_left _ _).trans hyY)
  have hlog1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hypos]
    exact h2
  refine ⟨hlog1, ?_⟩
  have hxa : x ^ a = 1 / y ^ a := by
    rw [hy, Real.div_rpow zero_le_one hx.le, Real.one_rpow, one_div_one_div]
  have hlog2 : Real.log y ^ (2 : ℝ) = Real.log y ^ 2 := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hlog2] at h1
  have hya : 0 < y ^ a := Real.rpow_pos_of_pos hypos a
  rw [hxa]
  have h3 : Real.log y ^ 2 / y ^ a ≤ 1 / (|C| + 1) := by
    rw [div_le_iff₀ hya]
    linarith
  have h4 : C * (Real.log y ^ 2 / y ^ a) ≤ |C| * (1 / (|C| + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg C))
  have h5 : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc C * Real.log y ^ 2 * (1 / y ^ a) = C * (Real.log y ^ 2 / y ^ a) := by ring
    _ ≤ 1 := h4.trans h5

/-- `√A √(1+A) ≤ 2A` for `A ≥ 1`. -/
theorem aux26_sqrt_le {A : ℝ} (hA : 1 ≤ A) : Real.sqrt A * Real.sqrt (1 + A) ≤ 2 * A := by
  rw [← Real.sqrt_mul (by linarith)]
  calc Real.sqrt (A * (1 + A)) ≤ Real.sqrt ((2 * A) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 * A := Real.sqrt_sq (by linarith)

/-- The arithmetic of the barrier: a nonnegative energy derivative at a crossing of height `A ≥ 1`
contradicts the damping and the three forcing bounds. -/
theorem aux26_final {A tdF gR vR uR lam X1 X2 X3 s : ℝ} (hA : 1 ≤ A) (htd : 0 ≤ tdF)
    (hrates : |gR| + |vR| + |uR| ≤ 10 * lam) (hlam : lam ≤ 1 / 120)
    (hid : tdF + (1 + 2 * vR - 3 * uR) * A = X1 + 2 * X2 + X3)
    (h1 : |X1| ≤ 1 / 8) (_hs : 0 ≤ s) (hs2 : s ≤ 2 * A) (h2 : |X2| ≤ s / 16)
    (h3 : |X3| ≤ s / 16) : False := by
  have hd : 3 / 4 ≤ 1 + 2 * vR - 3 * uR := by
    have := abs_nonneg gR
    linarith [le_abs_self vR, neg_abs_le vR, le_abs_self uR, neg_abs_le uR]
  have e1 := le_abs_self X1
  have e2 := le_abs_self X2
  have e3 := le_abs_self X3
  nlinarith

/-- Absorption of a `1/m`-small constant with logarithmic and power factors. -/
theorem aux26_absorb {c u H m : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hH : 1 ≤ H) (hm : 0 < m)
    (h : m * c * H ^ 2 * u ≤ 1) :
    c * u ≤ 1 / m ∧ c * H * u ≤ 1 / m ∧ c * H ^ 2 * u ≤ 1 / m := by
  have hH0 : 0 ≤ H := by linarith
  have h1 : c * u ≤ c * H * u := by
    have : c * 1 * u ≤ c * H * u := by gcongr
    simpa using this
  have h2 : c * H * u ≤ c * H ^ 2 * u := by
    have : c * H * 1 * u ≤ c * H * H * u := by gcongr
    calc c * H * u = c * H * 1 * u := by ring
      _ ≤ c * H * H * u := this
      _ = c * H ^ 2 * u := by ring
  have h3 : c * H ^ 2 * u ≤ 1 / m := by
    rw [le_div_iff₀ hm]
    linarith
  exact ⟨h1.trans (h2.trans h3), h2.trans h3, h3⟩

end StoppedMarkedEnergyBarrierAuxAlt
end Z6
