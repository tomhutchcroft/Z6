module

public import Mathlib

/-!
# Absorbing the fluctuation of the rate in the weighted mean

For a nonnegative kernel `d₀(A, C) ≤ R(C)` and weights of total mass at most one, write `R = G +
(R - G)` in the mean `M = ∑ w(A) w(C) d₀(A, C) R(C)`. The fluctuation part is at most `∑ w (R -
G)² + M/4` (by `xy ≤ x² + y²/4` and the column bound `∑_A w(A) d₀(A, C) ≤ R(C)`), so `M ≤ 2 (G T +
V)`, with `T` the plain mean of `d₀` and `V = ∑ w (R - G)²`.
-/

public section

open scoped NNReal ENNReal

namespace Z6.Auxiliary2341

/-- The real inequality for one column. -/
theorem column_ineq {w R G δ : ℝ} (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hδR : δ ≤ R) :
    w * R * δ ≤ G * (w * δ) + w * (R - G) ^ 2 + w * R * δ / 4 := by
  have h1 : (R - G) * δ ≤ (R - G) ^ 2 + δ ^ 2 / 4 := by nlinarith [sq_nonneg (R - G - δ / 2)]
  have h2 : δ ^ 2 ≤ R * δ := by nlinarith
  have h3 : w * ((R - G) * δ) ≤ w * ((R - G) ^ 2 + R * δ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hw
  nlinarith

/-- `M ≤ 2 (G T + V)` for a nonnegative kernel dominated by the column rate. -/
theorem mean_le_of_column {ι : Type*} (w R : ι → ℝ) (d₀ : ι → ι → ℝ) (G : ℝ)
    (hw : ∀ A, 0 ≤ w A) (hws : Summable w) (hw1 : ∑' A, w A ≤ 1) (hG : 0 ≤ G)
    (hR : ∀ C, 0 ≤ R C)
    (hd : ∀ A C, 0 < w A → 0 < w C → 0 ≤ d₀ A C ∧ d₀ A C ≤ R C)
    (hV : ∑' C, ENNReal.ofReal (w C * (R C - G) ^ 2) ≠ ⊤) :
    ∑' A, ∑' C, ENNReal.ofReal (w A * w C * (d₀ A C * R C)) ≤
      2 * (ENNReal.ofReal G * ∑' A, ∑' C, ENNReal.ofReal (w A * w C * d₀ A C) +
        ∑' C, ENNReal.ofReal (w C * (R C - G) ^ 2)) := by
  set V := ∑' C, ENNReal.ofReal (w C * (R C - G) ^ 2) with hVdef
  -- the column masses
  set Δ : ι → ℝ≥0∞ := fun C => ∑' A, ENNReal.ofReal (w A * max (d₀ A C) 0) with hΔ
  have hterm : ∀ A C, ENNReal.ofReal (w A * w C * (d₀ A C * R C)) =
      ENNReal.ofReal (w C * R C) * ENNReal.ofReal (w A * max (d₀ A C) 0) := by
    intro A C
    rw [← ENNReal.ofReal_mul (mul_nonneg (hw C) (hR C))]
    congr 1
    rcases (hw A).eq_or_lt with hA | hA
    · rw [← hA]; ring
    rcases (hw C).eq_or_lt with hC | hC
    · rw [← hC]; ring
    rw [max_eq_left (hd A C hA hC).1]; ring
  have hterm' : ∀ A C, ENNReal.ofReal (w A * w C * d₀ A C) =
      ENNReal.ofReal (w C) * ENNReal.ofReal (w A * max (d₀ A C) 0) := by
    intro A C
    rw [← ENNReal.ofReal_mul (hw C)]
    congr 1
    rcases (hw A).eq_or_lt with hA | hA
    · rw [← hA]; ring
    rcases (hw C).eq_or_lt with hC | hC
    · rw [← hC]; ring
    rw [max_eq_left (hd A C hA hC).1]; ring
  have hM : ∑' A, ∑' C, ENNReal.ofReal (w A * w C * (d₀ A C * R C)) =
      ∑' C, ENNReal.ofReal (w C * R C) * Δ C := by
    rw [tsum_comm]
    refine tsum_congr fun C => ?_
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
  have hT : ∑' A, ∑' C, ENNReal.ofReal (w A * w C * d₀ A C) =
      ∑' C, ENNReal.ofReal (w C) * Δ C := by
    rw [tsum_comm]
    refine tsum_congr fun C => ?_
    simp_rw [hterm']
    rw [ENNReal.tsum_mul_left]
  -- the column bound `Δ C ≤ R C` on charged columns
  have hΔle : ∀ C, 0 < w C → Δ C ≤ ENNReal.ofReal (R C) := by
    intro C hC
    calc Δ C ≤ ∑' A, ENNReal.ofReal (w A * R C) := by
          refine tsum_le_tsum fun A => ENNReal.ofReal_le_ofReal ?_
          rcases (hw A).eq_or_lt with hA | hA
          · rw [← hA]; simp
          exact mul_le_mul_of_nonneg_left
            (max_le (hd A C hA hC).2 (hR C)) (hw A)
      _ = ENNReal.ofReal (∑' A, w A * R C) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun A => mul_nonneg (hw A) (hR C))
            (hws.mul_right _)).symm
      _ ≤ ENNReal.ofReal (R C) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_right]
          exact mul_le_of_le_one_left (hR C) hw1
  -- one column
  have hcol : ∀ C, ENNReal.ofReal (w C * R C) * Δ C ≤
      ENNReal.ofReal G * (ENNReal.ofReal (w C) * Δ C) +
        ENNReal.ofReal (w C * (R C - G) ^ 2) + ENNReal.ofReal (w C * R C) * Δ C / 4 := by
    intro C
    rcases (hw C).eq_or_lt with hC | hC
    · simp [← hC]
    have hfin : Δ C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hΔle C hC)
    set δ := (Δ C).toReal with hδ
    have hδR : δ ≤ R C := by
      rw [hδ]
      exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr (hΔle C hC) |>.trans
        (by rw [ENNReal.toReal_ofReal (hR C)])
    have hΔeq : Δ C = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hfin).symm
    have e4 : ENNReal.ofReal (w C * R C * δ) / 4 = ENNReal.ofReal (w C * R C * δ / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [hΔeq, ← ENNReal.ofReal_mul (hw C), ← ENNReal.ofReal_mul hG,
      ← ENNReal.ofReal_mul (mul_nonneg (hw C) (hR C)), e4,
      ← ENNReal.ofReal_add (mul_nonneg hG (mul_nonneg (hw C) ENNReal.toReal_nonneg))
        (mul_nonneg (hw C) (sq_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hG (mul_nonneg (hw C) ENNReal.toReal_nonneg))
        (mul_nonneg (hw C) (sq_nonneg _)))
        (div_nonneg (mul_nonneg (mul_nonneg (hw C) (hR C)) ENNReal.toReal_nonneg) (by norm_num))]
    exact ENNReal.ofReal_le_ofReal (column_ineq (hw C) ENNReal.toReal_nonneg hδR)
  -- finiteness of the mean
  have hMfin : ∑' C, ENNReal.ofReal (w C * R C) * Δ C ≠ ⊤ := by
    have hle : ∀ C, ENNReal.ofReal (w C * R C) * Δ C ≤
        2 * ENNReal.ofReal (w C * (R C - G) ^ 2) + 2 * ENNReal.ofReal (w C * G ^ 2) := by
      intro C
      rcases (hw C).eq_or_lt with hC | hC
      · simp [← hC]
      calc ENNReal.ofReal (w C * R C) * Δ C
          ≤ ENNReal.ofReal (w C * R C) * ENNReal.ofReal (R C) := by gcongr; exact hΔle C hC
        _ = ENNReal.ofReal (w C * R C ^ 2) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (hw C) (hR C))]; ring_nf
        _ ≤ ENNReal.ofReal (2 * (w C * (R C - G) ^ 2) + 2 * (w C * G ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [sq_nonneg (R C - 2 * G), hw C]
        _ = _ := by
            rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg (hw C) (sq_nonneg _)))
              (mul_nonneg (by norm_num) (mul_nonneg (hw C) (sq_nonneg _))),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            simp
    have hG2 : ∑' C, ENNReal.ofReal (w C * G ^ 2) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun C => mul_nonneg (hw C) (sq_nonneg G))
        (hws.mul_right _)]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hV,
      ENNReal.mul_ne_top (by norm_num) hG2⟩
  -- summing the columns and absorbing a quarter of the mean
  rw [hM, hT]
  set M := ∑' C, ENNReal.ofReal (w C * R C) * Δ C with hMdef
  set T := ∑' C, ENNReal.ofReal (w C) * Δ C
  have hsum : M ≤ ENNReal.ofReal G * T + V + M / 4 := by
    calc M ≤ ∑' C, (ENNReal.ofReal G * (ENNReal.ofReal (w C) * Δ C) +
          ENNReal.ofReal (w C * (R C - G) ^ 2) + ENNReal.ofReal (w C * R C) * Δ C / 4) :=
          tsum_le_tsum hcol
      _ = _ := by
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_left]
          congr 1
          simp_rw [div_eq_mul_inv]
          rw [ENNReal.tsum_mul_right]
  have hM4 : M / 4 ≠ ⊤ := ENNReal.div_ne_top hMfin (by norm_num)
  have h34 : M - M / 4 ≤ ENNReal.ofReal G * T + V := tsub_le_iff_right.mpr hsum
  have hhalf : M ≤ 2 * (M - M / 4) := by
    have hm : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    have e1 : M / 4 = ENNReal.ofReal (M.toReal / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hMfin]; simp
    have e2 : M - M / 4 = ENNReal.ofReal (M.toReal - M.toReal / 4) := by
      rw [e1, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_toReal hMfin]
    calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hMfin).symm
      _ ≤ 2 * ENNReal.ofReal (M.toReal - M.toReal / 4) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 * (M - M / 4) := by rw [e2]
  calc M ≤ 2 * (M - M / 4) := hhalf
    _ ≤ 2 * (ENNReal.ofReal G * T + V) := by gcongr

end Z6.Auxiliary2341
