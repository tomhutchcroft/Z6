module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.Generator
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-! # Assembly of the joining-pair transform -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **The joining-pair transform.** Below `β_c`, `σ` is summable and for every frequency (`k = 2πθ`):
`ω_k = σ̂(k) = (X_k, T_k X_k) = r_k φ_k`, with `(f, g) = Ê[conj f g]`. -/
theorem sigma_transform_eq_rayleigh {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    Summable (fun z => sigmaLaw L β z) ∧
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
      volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
    volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
      markRayleigh L β θ * (phi L β θ : ℂ) := by
  exact sigma_transform_eq_rayleigh_of_inputs.{0}
    (fun _L hL _β hβ θ f g hf hg hf2 hg2 =>
      contactOperator_self_adjoint hL hβ θ f g hf hg hf2 hg2)
    (fun _L _β hβ θ => fourier_mark_norm hβ θ)
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    box_truncation
    subcritical_uniform_integrability hβ θ

end Z6
