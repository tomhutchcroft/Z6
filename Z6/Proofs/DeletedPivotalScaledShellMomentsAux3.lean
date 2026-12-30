module

public import Mathlib

/-! # Dyadic covering and final arithmetic for the deleted pivotal scaled shell moments -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary529

theorem ite_pos' {α : Type*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

theorem inv_pow_le_bins (j : ℕ) (m : ℝ) (hm : 1 ≤ m) (N : ℕ) :
    (1 / m) ^ j ≤ ∑ k ∈ Finset.range (N + 1),
        (if m ≤ 2 ^ (k + 1) then (1 / 2 ^ k) ^ j else 0)
      + (if 2 ^ (N + 1) < m then (1 / 2 ^ (N + 1)) ^ j else 0) := by
  have hm0 : 0 < m := by linarith
  have hbin : ∀ k : ℕ, (2 : ℝ) ^ k ≤ m → (1 / m) ^ j ≤ (1 / 2 ^ k) ^ j := by
    intro k hk
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le h2 hk) j
  have hnonneg : ∀ N' : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range (N' + 1),
      (if m ≤ 2 ^ (k + 1) then (1 / 2 ^ k) ^ j else 0) := fun N' =>
    Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    by_cases h2 : m ≤ 2 ^ (0 + 1)
    · rw [ite_pos' h2]
      have hle : (1 / m) ^ j ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        rw [div_le_one hm0]
        exact hm
      have hz : (0 : ℝ) ≤ (if 2 ^ (0 + 1) < m then (1 / (2:ℝ) ^ (0 + 1)) ^ j else 0) := by
        split_ifs <;> positivity
      norm_num at hle hz ⊢
      linarith
    · rw [ite_neg' h2, zero_add]
      have h3 : (2 : ℝ) < m := not_le.1 (by simpa using h2)
      have h4 : (2 : ℝ) ^ (0 + 1) < m := by norm_num; exact h3
      have hlt : (2 : ℝ) ^ 1 ≤ m := by rw [pow_one]; exact h3.le
      rw [ite_pos' h4]
      have := hbin 1 hlt
      have e : (1 / (2 : ℝ) ^ (0 + 1)) ^ j = (1 / (2 : ℝ) ^ 1) ^ j := by norm_num
      rw [e]
      exact this
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt m (2 ^ (N + 1)) with h1 | h1
    · have ht : ¬ (2 ^ (N + 1) < m) := not_lt.2 h1
      rw [ite_neg' ht, add_zero] at ih
      have hm2 : m ≤ 2 ^ (N + 1 + 1) := le_trans h1 (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [ite_pos' hm2, ite_neg' (not_lt.2 hm2), add_zero]
      have hz : (0 : ℝ) ≤ (1 / (2:ℝ) ^ (N + 1)) ^ j := by positivity
      linarith
    · have ht : (2 : ℝ) ^ (N + 1) < m := h1
      rw [ite_pos' ht] at ih
      rcases le_or_gt m (2 ^ (N + 1 + 1)) with h2 | h2
      · rw [ite_pos' h2, ite_neg' (not_lt.2 h2)]
        linarith
      · rw [ite_neg' (not_le.2 h2), ite_pos' h2, add_zero]
        have := hbin (N + 1 + 1) h2.le
        have hS := hnonneg N
        exact this.trans (le_add_of_nonneg_left hS)

theorem final_arith (j j' N : ℕ) (χ t B Cm KT F F0 Ee : ℝ) (hχ : 0 ≤ χ) (ht : 0 ≤ t)
    (hB : 1 / 2 ≤ B) (hN : ((N + 1 : ℕ) : ℝ) ≤ 3 * (1 + t)) (hCm : 0 ≤ Cm) (hKT : 0 ≤ KT)
    (hF : 0 ≤ F) (hFF : F ≤ F0) (hEe : 0 ≤ Ee) :
    2 ^ j * (2 ^ j' * (2 * (Cm * χ))) +
      (2 ^ j * B ^ j / 2) *
        (2 ^ (2 * j') * (2 * (Cm * χ)) +
          ((N + 1 : ℕ) : ℝ) * (2 ^ j * F * (Ee * (Cm * χ))) + 2 ^ j * KT * (Cm * χ)) ≤
      (2 ^ j * 2 ^ j * 2 ^ j' * 2 * Cm + 2 ^ j * 2 ^ (2 * j') * Cm +
        3 * 2 ^ j * 2 ^ j * F0 * Ee * Cm / 2 + 2 ^ j * 2 ^ j * KT * Cm / 2) *
        (χ * (1 + t) * B ^ j) := by
  have hB0 : 0 ≤ B := by linarith
  set P : ℝ := 2 ^ j with hP
  have hP0 : 0 < P := by positivity
  set Bj : ℝ := B ^ j with hBj
  have hBj0 : 0 ≤ Bj := by positivity
  have hPB : 1 ≤ P * Bj := by
    rw [hP, hBj, ← mul_pow]
    exact one_le_pow₀ (by linarith)
  have hχ1 : χ ≤ χ * (1 + t) := by nlinarith
  have hX : 0 ≤ χ * (1 + t) * Bj := by positivity
  have hp2 : (0 : ℝ) ≤ 2 ^ j' := by positivity
  have hp3 : (0 : ℝ) ≤ 2 ^ (2 * j') := by positivity
  have hF0 : 0 ≤ F0 := hF.trans hFF
  have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
  -- term a
  have ha : P * (2 ^ j' * (2 * (Cm * χ))) ≤ (P * P * 2 ^ j' * 2 * Cm) * (χ * (1 + t) * Bj) := by
    calc P * (2 ^ j' * (2 * (Cm * χ))) = (P * 2 ^ j' * 2 * Cm) * χ := by ring
      _ ≤ (P * 2 ^ j' * 2 * Cm) * (χ * (1 + t) * (P * Bj)) := by
        gcongr
        calc χ = χ * 1 := by ring
          _ ≤ χ * (1 + t) := by gcongr; linarith
          _ = χ * (1 + t) * 1 := by ring
          _ ≤ χ * (1 + t) * (P * Bj) := by gcongr
      _ = _ := by ring
  have hb : (P * Bj / 2) * (2 ^ (2 * j') * (2 * (Cm * χ))) ≤
      (P * 2 ^ (2 * j') * Cm) * (χ * (1 + t) * Bj) := by
    calc (P * Bj / 2) * (2 ^ (2 * j') * (2 * (Cm * χ))) = (P * 2 ^ (2 * j') * Cm) * (χ * Bj) := by
          ring
      _ ≤ (P * 2 ^ (2 * j') * Cm) * (χ * (1 + t) * Bj) := by gcongr
  have hc : (P * Bj / 2) * (((N + 1 : ℕ) : ℝ) * (P * F * (Ee * (Cm * χ)))) ≤
      (3 * P * P * F0 * Ee * Cm / 2) * (χ * (1 + t) * Bj) := by
    calc (P * Bj / 2) * (((N + 1 : ℕ) : ℝ) * (P * F * (Ee * (Cm * χ))))
        = (P * P * F * Ee * Cm / 2) * (((N + 1 : ℕ) : ℝ) * (χ * Bj)) := by ring
      _ ≤ (P * P * F0 * Ee * Cm / 2) * ((3 * (1 + t)) * (χ * Bj)) := by gcongr
      _ = _ := by ring
  have hd : (P * Bj / 2) * (P * KT * (Cm * χ)) ≤
      (P * P * KT * Cm / 2) * (χ * (1 + t) * Bj) := by
    calc (P * Bj / 2) * (P * KT * (Cm * χ)) = (P * P * KT * Cm / 2) * (χ * Bj) := by ring
      _ ≤ (P * P * KT * Cm / 2) * (χ * (1 + t) * Bj) := by gcongr
  have hexp : P * (2 ^ j' * (2 * (Cm * χ))) +
      (P * Bj / 2) * (2 ^ (2 * j') * (2 * (Cm * χ)) +
          ((N + 1 : ℕ) : ℝ) * (P * F * (Ee * (Cm * χ))) + P * KT * (Cm * χ)) =
      P * (2 ^ j' * (2 * (Cm * χ))) + (P * Bj / 2) * (2 ^ (2 * j') * (2 * (Cm * χ))) +
        (P * Bj / 2) * (((N + 1 : ℕ) : ℝ) * (P * F * (Ee * (Cm * χ)))) +
        (P * Bj / 2) * (P * KT * (Cm * χ)) := by ring
  rw [hexp]
  nlinarith [ha, hb, hc, hd]

end Z6.Auxiliary529

end
