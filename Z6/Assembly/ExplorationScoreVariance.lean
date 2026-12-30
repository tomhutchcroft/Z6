module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.ExplorationScoreVariance
public import Z6.Evolution.ScoreDerivative

/-! # Assembly: variance of the exploration score -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Variance of the score.** For an exploration as in `exploration_score_derivative`, with `X` the
number of discovered vertices, `𝔼_β 𝒮² ≤ β⁻² 𝔼_β(X - 1)` for `β > 0`. -/
theorem exploration_score_variance (L : ℕ) (r : Fin 6 → ℤ)
    (next : List (Bond × Bool) → Option Bond) (N : ℕ) :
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
        β⁻¹ ^ 2 * ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal := by
  exact exploration_score_variance_of_inputs exploration_score_derivative L r next N

end Z6

end
