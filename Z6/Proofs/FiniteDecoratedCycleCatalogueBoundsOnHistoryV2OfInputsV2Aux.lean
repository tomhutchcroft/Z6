module

public import Mathlib
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsAux

/-! Nothing here mentions the history block. -/

public section

namespace Z6

namespace Auxiliary2961

/-- Three families of history constants have a common choice. -/
theorem comb3 {P₁ P₂ P₃ : ℕ → ℝ → ℝ → ℝ → Prop}
    (h₁ : ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, P₁ J K₁ C j₀)
    (h₂ : ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, P₂ J K₁ C j₀)
    (h₃ : ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, P₃ J K₁ C j₀) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∃ Ji : ℕ, Ji ≤ J ∧ ∃ Ki : ℝ, 0 < Ki ∧ Ki ≤ K₁ ∧ ∃ Ci : ℝ, 0 < Ci ∧ Ci ≤ C ∧
        ∃ ji : ℝ, j₀ ≤ ji ∧ P₁ Ji Ki Ci ji) ∧
      (∃ Ji : ℕ, Ji ≤ J ∧ ∃ Ki : ℝ, 0 < Ki ∧ Ki ≤ K₁ ∧ ∃ Ci : ℝ, 0 < Ci ∧ Ci ≤ C ∧
        ∃ ji : ℝ, j₀ ≤ ji ∧ P₂ Ji Ki Ci ji) ∧
      (∃ Ji : ℕ, Ji ≤ J ∧ ∃ Ki : ℝ, 0 < Ki ∧ Ki ≤ K₁ ∧ ∃ Ci : ℝ, 0 < Ci ∧ Ci ≤ C ∧
        ∃ ji : ℝ, j₀ ≤ ji ∧ P₃ Ji Ki Ci ji) := by
  have h : ∀ i : Fin 3, ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      (![P₁, P₂, P₃] : Fin 3 → ℕ → ℝ → ℝ → ℝ → Prop) i J K₁ C j₀ := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  obtain ⟨J, hJ, K, hK, C, hC, j, hj, hall⟩ := Auxiliary2712.collect h
  exact ⟨J, hJ, K, hK, C, hC, j, hj, hall 0, hall 1, hall 2⟩

/-- Five families of history constants have a common choice. -/
theorem comb5 {P₁ P₂ P₃ P₄ P₅ : ℕ → ℝ → ℝ → ℝ → Prop}
    (h₁ : ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, P₁ J K₁ C j₀)
    (h₂ : ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, P₂ J K₁ C j₀)
    (h₃ : ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, P₃ J K₁ C j₀)
    (h₄ : ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, P₄ J K₁ C j₀)
    (h₅ : ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, P₅ J K₁ C j₀) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∃ Ji : ℕ, Ji ≤ J ∧ ∃ Ki : ℝ, 0 < Ki ∧ Ki ≤ K₁ ∧ ∃ Ci : ℝ, 0 < Ci ∧ Ci ≤ C ∧
        ∃ ji : ℝ, j₀ ≤ ji ∧ P₁ Ji Ki Ci ji) ∧
      (∃ Ji : ℕ, Ji ≤ J ∧ ∃ Ki : ℝ, 0 < Ki ∧ Ki ≤ K₁ ∧ ∃ Ci : ℝ, 0 < Ci ∧ Ci ≤ C ∧
        ∃ ji : ℝ, j₀ ≤ ji ∧ P₂ Ji Ki Ci ji) ∧
      (∃ Ji : ℕ, Ji ≤ J ∧ ∃ Ki : ℝ, 0 < Ki ∧ Ki ≤ K₁ ∧ ∃ Ci : ℝ, 0 < Ci ∧ Ci ≤ C ∧
        ∃ ji : ℝ, j₀ ≤ ji ∧ P₃ Ji Ki Ci ji) ∧
      (∃ Ji : ℕ, Ji ≤ J ∧ ∃ Ki : ℝ, 0 < Ki ∧ Ki ≤ K₁ ∧ ∃ Ci : ℝ, 0 < Ci ∧ Ci ≤ C ∧
        ∃ ji : ℝ, j₀ ≤ ji ∧ P₄ Ji Ki Ci ji) ∧
      (∃ Ji : ℕ, Ji ≤ J ∧ ∃ Ki : ℝ, 0 < Ki ∧ Ki ≤ K₁ ∧ ∃ Ci : ℝ, 0 < Ci ∧ Ci ≤ C ∧
        ∃ ji : ℝ, j₀ ≤ ji ∧ P₅ Ji Ki Ci ji) := by
  have h : ∀ i : Fin 5, ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      (![P₁, P₂, P₃, P₄, P₅] : Fin 5 → ℕ → ℝ → ℝ → ℝ → Prop) i J K₁ C j₀ := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
  obtain ⟨J, hJ, K, hK, C, hC, j, hj, hall⟩ := Auxiliary2712.collect h
  exact ⟨J, hJ, K, hK, C, hC, j, hj, hall 0, hall 1, hall 2, hall 3, hall 4⟩

/-- A bound with constant `Ci` and exponent `e` gives the bound with a larger constant and
a smaller exponent, for `0 < j < 1`. -/
theorem lift {j Ci C e c u : ℝ} (hj : 0 < j) (hj1 : j < 1) (hCi : Ci ≤ C) (hC0 : 0 ≤ Ci)
    (hce : c ≤ e) (h : u ≤ Ci * j ^ e) : u ≤ C * j ^ c :=
  h.trans (mul_le_mul hCi (Real.rpow_le_rpow_of_exponent_ge hj hj1.le hce)
    (Real.rpow_nonneg hj.le _) (hC0.trans hCi))

/-- A smaller time gap constant keeps the time condition. -/
theorem time_mono {a j K Ki T : ℝ} (hj1 : j < 1) (hj : 0 < j) (hKi : Ki ≤ K)
    (h : a + K * Real.log (1 / j) ≤ T) : a + Ki * Real.log (1 / j) ≤ T := by
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  nlinarith

/-- Three marks of size at most two occupy two distinct positions. -/
theorem two_positions {n : ℕ} (mk : Fin n → ℕ) (h2 : ∀ i, mk i ≤ 2) (h3 : (∑ i, mk i) = 3) :
    ∃ i i', i ≠ i' ∧ 0 < mk i ∧ 0 < mk i' := by
  by_contra hno
  push Not at hno
  obtain ⟨i, hi⟩ : ∃ i, 0 < mk i := by
    by_contra h
    push Not at h
    have : (∑ i, mk i) = 0 := Finset.sum_eq_zero fun i _ => by have := h i; omega
    omega
  have hz : ∀ i', i' ≠ i → mk i' = 0 := fun i' h => by
    have := hno i i' (Ne.symm h) hi
    omega
  have hs : (∑ i, mk i) = mk i :=
    Finset.sum_eq_single i (fun i' _ h => hz i' h) (fun h => absurd (Finset.mem_univ i) h)
  have := h2 i
  omega

end Auxiliary2961

end Z6
