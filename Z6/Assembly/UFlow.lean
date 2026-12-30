module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.UFlow
import Z6.Proofs.SpatialForcingDefinitionIdentity
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# Evolution of the spatial rate

eq:u-flow
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Evolution of `u = γ_S`.** For `0 < β < β_c`, `𝔰₂` is twice differentiable at `β`, `u` is
differentiable, and `u' + (1 + g + u) u = F_S - 2g` (derivatives in `t`), with `F_S = ∂²_β
𝔰₂/(G²χ²𝔰₂) - 6 - 4u` written out.
`0 < β`, since `S = 0` at `β = 0` and `u = (log S)'` is undefined there. -/
theorem u_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
    timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
      (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
        2 * gRate L β := by
  exact u_flow_of_inputs
    (fun _L hL _β hβ0 hβ => spatial_forcing_definition_identity hL hβ0 hβ)
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂) hL hβ0 hβ

end Z6
