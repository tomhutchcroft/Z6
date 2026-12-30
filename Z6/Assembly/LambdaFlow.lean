module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.LambdaFlow
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# Logarithmic derivative of λ

We apply the conditional flow theorem to box truncation and subcritical uniform integrability.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Logarithmic derivative of `λ`.** For `0 < β < β_c`, `λ = C₄V²/S³` is differentiable and `λ' =
(2v - 3u) λ` (derivative in `t`).
`0 < β`, since `S = 0` at `β = 0`. -/
theorem lambda_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
    timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β := by
  exact lambda_flow_of_inputs box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂) hL hβ0 hβ

end Z6
