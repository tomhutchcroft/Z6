module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SpatialMassFirstDerivative
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# First derivative of the spatial mass

This assembly supplies the merger generator formula, cluster conditioning, box truncation
and subcritical uniform integrability to the conditional derivative theorem.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **First derivative of the spatial mass.** Below `β_c`, `𝔰₂ = χξ² = 2⟨a I_A⟩`, the bracket `⟨I_A S₁
+ a T_A⟩` is finite and `∂_β 𝔰₂ = ⟨I_A S₁ + a T_A⟩`. -/
theorem spatial_mass_first_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    spatialSecondMoment L β =
      2 * clusterAverage L β (finLift fun A =>
        (A.card : ℝ≥0∞) * ENNReal.ofReal (clusterInertia A)) ∧
    clusterAverage L β (finLift fun A => ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
      (A.card : ℝ≥0∞) * attachSecondMoment L β A) < ⊤ ∧
    HasDerivWithinAt (fun b : ℝ => (spatialSecondMoment L b.toNNReal).toReal)
      (clusterAverage L β (finLift fun A =>
        ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
          (A.card : ℝ≥0∞) * attachSecondMoment L β A)).toReal
      (Set.Ici 0) β := by
  exact spatial_mass_first_derivative_of_inputs.{0}
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE)
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂) hL hβ

end Z6
