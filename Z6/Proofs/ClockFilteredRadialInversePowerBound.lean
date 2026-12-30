module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Filtered radial inverse power bound for the clock filter

Conditional on the radial change of variables.
-/

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

namespace Auxiliary675

private theorem betaInt (k : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ k * (1 - y) ^ 2 =
      2 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have h : ∀ y : ℝ, y ^ k * (1 - y) ^ 2 = y ^ k - 2 * y ^ (k + 1) + y ^ (k + 2) := by
    intro y; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul]
  · simp only [integral_pow]
    push_cast
    field_simp
    ring
  · exact intervalIntegral.intervalIntegrable_pow k
  · exact (intervalIntegral.intervalIntegrable_pow (k + 1)).const_mul 2
  · exact (intervalIntegral.intervalIntegrable_pow k).sub
      ((intervalIntegral.intervalIntegrable_pow (k + 1)).const_mul 2)
  · exact intervalIntegral.intervalIntegrable_pow (k + 2)

end Auxiliary675

theorem clock_filtered_radial_inverse_power_bound_of_inputs
    (h_clock_filter_radial_change_of_variables : ∀ (m j : ℕ) (_hm : 1 ≤ m) (_hj : j ≤ m),
    let toY (r : ℝ) := 5 * r / (4 + r)
    let toR (y : ℝ) := 4 * y / (5 - y)
    let F := clockFilterKernel m 1
    let A (y : ℝ) := y ^ m * (1 - y) / (5 - y) ^ 2
    let B (y : ℝ) := y ^ (m + 1) / (5 - y) ^ 2
    let D (y : ℝ) := y ^ (m - j) * (1 - y) ^ 2 * (5 - y) ^ ((j : ℤ) - 3)
    let weight (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      toY r ∈ Set.Icc 0 1 ∧ toR (toY r) = r ∧
      clockFilterKernel m r = (1 / 5) ^ (m + 1) * (5 - toY r) * (toY r) ^ m) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1,
      toR y ∈ Set.Icc 0 1 ∧ toY (toR y) = y ∧
      HasDerivAt toR (20 / (5 - y) ^ 2) y) ∧
    IntervalIntegrable A volume 0 1 ∧ IntervalIntegrable B volume 0 1 ∧
    IntervalIntegrable D volume 0 1 ∧ Integrable weight clockRadialMeasure ∧
    clockFilterAlpha m / F = 50 * (∫ y in (0 : ℝ)..1, A y) ∧
    clockFilterKappa m / F = 40 * (∫ y in (0 : ℝ)..1, B y) ∧
    (∫ r, weight r ∂clockRadialMeasure) / F =
      (375 / (4 : ℝ) ^ j) * (∫ y in (0 : ℝ)..1, D y))
    (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 := by
  refine ⟨375 / (4 : ℝ) ^ j * (5 ^ j / 64) * 16, by positivity, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := by omega
  have hjm : j ≤ m := by omega
  have H := h_clock_filter_radial_change_of_variables m j hm1 hjm
  dsimp only at H ⊢
  obtain ⟨hr, -, -, -, hDint, hw, -, -, hint⟩ := H
  refine ⟨hw, ?_⟩
  have hFpos : 0 < clockFilterKernel m 1 := by
    obtain ⟨-, -, h3⟩ := hr 1 (by simp)
    rw [h3]
    norm_num
  set F := clockFilterKernel m 1 with hF
  set I := ∫ y in (0 : ℝ)..1, y ^ (m - j) * (1 - y) ^ 2 * (5 - y) ^ ((j : ℤ) - 3) with hI
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hk : (m : ℝ) ≤ 2 * ((m - j : ℕ) + 1 : ℝ) := by
    have : j + j + 2 ≤ m := by omega
    rw [Nat.cast_sub hjm]
    have : (2 * (j : ℝ) + 2 ≤ m) := by exact_mod_cast (by omega : 2 * j + 2 ≤ m)
    linarith
  have hJ := Auxiliary675.betaInt (m - j)
  have hmono : I ≤ ∫ y in (0 : ℝ)..1, 5 ^ j / 64 * (y ^ (m - j) * (1 - y) ^ 2) := by
    apply intervalIntegral.integral_mono_on zero_le_one hDint
    · exact (((intervalIntegral.intervalIntegrable_pow (m - j)).mul_continuousOn
        (by fun_prop : ContinuousOn (fun y : ℝ => (1 - y) ^ 2) _))).const_mul _
    · intro y hy
      obtain ⟨hy0, hy1⟩ := hy
      have h5 : (4 : ℝ) ≤ 5 - y := by linarith
      have h5' : 5 - y ≤ 5 := by linarith
      have hz : (5 - y) ^ ((j : ℤ) - 3) ≤ 5 ^ j / 64 := by
        rw [zpow_sub₀ (by linarith), zpow_natCast]
        have : (5 - y) ^ j ≤ 5 ^ j := pow_le_pow_left₀ (by linarith) h5' j
        have h64 : (64 : ℝ) ≤ (5 - y) ^ (3 : ℤ) := by
          have : (4 : ℝ) ^ 3 ≤ (5 - y) ^ 3 := pow_le_pow_left₀ (by norm_num) h5 3
          norm_num at this ⊢
          linarith
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have : 0 ≤ (5 - y) ^ j := by positivity
        nlinarith
      have hnn : 0 ≤ y ^ (m - j) * (1 - y) ^ 2 := by
        have : 0 ≤ 1 - y := by linarith
        positivity
      calc y ^ (m - j) * (1 - y) ^ 2 * (5 - y) ^ ((j : ℤ) - 3)
          ≤ y ^ (m - j) * (1 - y) ^ 2 * (5 ^ j / 64) := mul_le_mul_of_nonneg_left hz hnn
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul, hJ] at hmono
  have hJle : 2 / ((((m - j : ℕ) : ℝ) + 1) * (((m - j : ℕ) : ℝ) + 2) * (((m - j : ℕ) : ℝ) + 3))
      ≤ 16 / (m : ℝ) ^ 3 := by
    set k : ℝ := ((m - j : ℕ) : ℝ) with hkdef
    have hk0 : 0 ≤ k := Nat.cast_nonneg _
    have hk' : (m : ℝ) ≤ 2 * (k + 1) := hk
    have : (m : ℝ) ^ 3 ≤ 8 * ((k + 1) * (k + 2) * (k + 3)) := by
      have h2 : (m : ℝ) ≤ 2 * (k + 2) := by linarith
      have h3 : (m : ℝ) ≤ 2 * (k + 3) := by linarith
      calc (m : ℝ) ^ 3 = m * m * m := by ring
        _ ≤ (2 * (k + 1)) * (2 * (k + 2)) * (2 * (k + 3)) := by gcongr
        _ = _ := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hq : I ≤ 5 ^ j / 64 * (16 / (m : ℝ) ^ 3) := by
    refine hmono.trans ?_
    gcongr
  have hE := (div_eq_iff hFpos.ne').1 hint
  rw [hE]
  have h4 : (0 : ℝ) < 375 / 4 ^ j := by positivity
  calc 375 / (4 : ℝ) ^ j * I * F ≤ 375 / (4 : ℝ) ^ j * (5 ^ j / 64 * (16 / (m : ℝ) ^ 3)) * F := by
        gcongr
    _ = _ := by field_simp
