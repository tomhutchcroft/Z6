module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.BetaLeFlowB
import Z6.Evolution.ScoreDerivative
import Z6.Assembly.ExplorationScoreVariance
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# Lower bound on `B` below criticality

The score derivative and variance, box truncation and uniform integrability
supply the four hypotheses of `beta_le_flowB_of_inputs`.
-/

public section

open scoped NNReal ENNReal

namespace Z6

/-- **`B ≥ β` below criticality.** -/
theorem beta_le_flowB {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (β : ℝ) ≤ flowB L β := by
  exact beta_le_flowB_of_inputs exploration_score_derivative exploration_score_variance
    box_truncation (fun _L hL' _β₂ hβ₂ => subcritical_uniform_integrability hL' hβ₂) hL hβ

end Z6
