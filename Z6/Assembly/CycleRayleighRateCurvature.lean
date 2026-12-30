module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.CycleRayleighRateCurvature
import Z6.Assembly.SigmaTransformEqRayleigh

/-!
# Assembly of the cycle Rayleigh rate and curvature

The proof supplies the joining-pair transform identity to the conditional theorem.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

/-- The Laplacian sums axis derivatives in physical frequency k, with torus coordinate k/(2π). The
real Rayleigh coefficient and the real positive two-point transform give the real logarithmic
derivative. -/
theorem cycle_rayleigh_rate_curvature
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let rk := fun θ => (markRayleigh L β θ).re
        let axis := fun (e : Fin 6) (u : ℝ) =>
          rk (fun d => ((Pi.single e (u / (2 * Real.pi)) : Fin 6 → ℝ) d : UnitAddCircle))
        (∀ θ : UnitAddTorus (Fin 6),
          HasDerivWithinAt
            (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal θ))
            (flowG L β * chiReal L β * rk θ) (Ici 0) (β : ℝ)) ∧
        (∀ e : Fin 6, ContDiffAt ℝ 2 (axis e) 0) ∧
        -(∑ e : Fin 6, iteratedDeriv 2 (axis e) 0) =
          xiSqReal L β * (1 + uRate L β) := by
  exact cycle_rayleigh_rate_curvature_of_inputs
    (fun L β hβ θ => sigma_transform_eq_rayleigh (L := L) (β := β) hβ θ)
    δ M c₀ K K' hc₀ hc₀1

end Z6
