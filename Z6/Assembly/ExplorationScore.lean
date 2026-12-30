module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.ExplorationScore
import Z6.Evolution.ScoreDerivative
import Z6.Assembly.ExplorationScoreVariance
import Z6.Assembly.BetaLeFlowB

/-!
# Exploration score

Combine the score derivative, variance bound and lower bound on `B` using
`exploration_score_of_inputs`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Exploration score**: the conjunction of `exploration_score_derivative`,
`exploration_score_variance` (one exploration, one bounded `Y`) and `beta_le_flowB`. -/
theorem exploration_score {L : ℕ} (hL : 1 ≤ L) :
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
  exact exploration_score_of_inputs exploration_score_derivative exploration_score_variance
    @beta_le_flowB hL

end Z6
