module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.GForcingIdentity
import Z6.Evolution.Generator
import Z6.Assembly.MomentGenerator
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# Assembly of the forcing identity for g

eq:g-forcing
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Forcing identity for `g`.** Below `β_c`, `G` is differentiable (so `g = (log G)'` is a genuine
derivative), `P < ∞`, `η₁ = Var̂(D₁) < ∞`, the bracket `Q = ⟨q₁₁⟩` is an integral of an integrable
function, and `g = 2 Var̂(D₁) - (P + 2Q)/(G²χ³)`. -/
theorem g_forcing_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
    lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
    Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
    gRate L β = 2 * (eta1 L β).toReal -
      ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) := by
  exact g_forcing_identity_of_inputs.{0}
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    (fun _L hL _β hβ => moment_generator hL hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE)
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂) hL hβ

end Z6
