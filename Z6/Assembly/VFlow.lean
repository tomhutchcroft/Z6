module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.VFlow
import Z6.Assembly.SpatialMassIdentities
import Z6.Assembly.MomentGenerator
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# Assembly of the evolution equation for the volume rate

The four inputs to `v_flow_of_inputs` are the spatial mass identities, the moment
generator, box truncation and subcritical uniform integrability.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Evolution of `v = γ_V`.** Below `β_c`, `m₂` is twice differentiable at `β`, `v` is
differentiable, and `v' + (1 + g + v/3) v = F_V - 3g` (derivatives in `t`, `timeDeriv`), with `F_V
= ∂²_β m₂/(G²χ²m₂) - 12 - 6v - (2/3)v²` written out. -/
theorem v_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
    timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
      (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2) - 3 * gRate L β := by
  exact v_flow_of_inputs
    (fun _L _β hβ => spatial_mass_identities hβ)
    (fun _L hL _β hβ => moment_generator hL hβ)
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂) hL hβ

end Z6
