module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.External.Russo
public import Z6.Proofs.MarkedKernelFlowIdentity
import Z6.Evolution.Generator
import Z6.Assembly.MomentGenerator
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Assembly.ContactOperatorSelfAdjoint

/-! # Assembly of the marked-kernel flow identity -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- q-hat, r and the scalar derivative use their real values, with the real part of the complex inner
products written explicitly. -/
theorem marked_kernel_flow_identity (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
      let Q := fun b : ℝ => (markedKernelHat L b.toNNReal θ).re
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      DifferentiableAt ℝ Q β ∧
      timeDeriv L Q β + (2 + vRate L β - 2 * (markRayleigh L β θ).re) * Q β =
        2 * (volumeBiasedComplex L β (fun _ A =>
          ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)).re + c θ ∧
      timeDeriv L Q β = -(2 + vRate L β) * Q β + c θ + 2 * b θ := by
  exact marked_kernel_flow_identity_of_inputs.{0}
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    (fun _L hL _β hβ => moment_generator hL hβ)
    (fun _L hL _β hβ θ => mark_residual_and_kernel_identities hL hβ θ)
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    (fun _L hL _β hβ θ f g hf hg hf2 hg2 =>
      contactOperator_self_adjoint hL hβ θ f g hf hg hf2 hg2)
    δ M c₀ K K' hc₀ hc₀1

end Z6
