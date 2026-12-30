module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-! # Exploration score

Conditional assembly of the exploration score lemma from its three inputs.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem exploration_score_of_inputs
    (h_exploration_score_derivative : ∀ (L : ℕ) (r : Fin 6 → ℤ)
        (next : List (Bond × Bool) → Option Bond) (N : ℕ) (Y : List (Bond × Bool) → ℝ),
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
        (T.map fun p => if p.2 = true then
            bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
              (1 - Real.exp (-(b * bondRate L p.1)))
          else -bondRate L p.1).sum
      (∀ ω, next (run ω N) = none) →
      (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
      (∀ ω m e, next (run ω m) = some e →
        ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
      (∃ C, ∀ T, |Y T| ≤ C) →
      ∀ β : ℝ, 0 < β →
        HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
          (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
        ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0)
    (h_exploration_score_variance : ∀ (L : ℕ) (r : Fin 6 → ℤ)
        (next : List (Bond × Bool) → Option Bond) (N : ℕ),
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
        (T.map fun p => if p.2 = true then
            bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
              (1 - Real.exp (-(b * bondRate L p.1)))
          else -bondRate L p.1).sum
      (∀ ω, next (run ω N) = none) →
      (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
      (∀ ω m e, next (run ω m) = some e →
        ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
      ∀ β : ℝ, 0 < β →
        ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
          β⁻¹ ^ 2 * ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal)
    (h_beta_le_flowB : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (β : ℝ) ≤ flowB L β)
    {L : ℕ} (hL : 1 ≤ L) :
    (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
        (Y : List (Bond × Bool) → ℝ),
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
        (T.map fun p => if p.2 = true then
            bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
              (1 - Real.exp (-(b * bondRate L p.1)))
          else -bondRate L p.1).sum
      (∀ ω, next (run ω N) = none) →
      (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
      (∀ ω m e, next (run ω m) = some e →
        ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
      (∃ C, ∀ T, |Y T| ≤ C) →
      ∀ β : ℝ, 0 < β →
        HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
          (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
        ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
        ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
          β⁻¹ ^ 2 *
            ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → (β : ℝ) ≤ flowB L β := by
  constructor
  · intro r next N Y run disc score hstop hfresh hdisc hY β hβ
    obtain ⟨hderiv, hmean⟩ :=
      h_exploration_score_derivative L r next N Y hstop hfresh hdisc hY β hβ
    exact ⟨hderiv, hmean, h_exploration_score_variance L r next N hstop hfresh hdisc β hβ⟩
  · exact h_beta_le_flowB L hL

end Z6
