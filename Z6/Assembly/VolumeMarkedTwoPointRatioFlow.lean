module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Assembly.BoxTruncation
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.SigmaTransformEqRayleigh
public import Z6.Evolution.Generator
public import Z6.Foundations.UniformIntegrability
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
import Z6.Proofs.VolumeMarkedTwoPointRatioFlow

/-! # The volume-marked two-point ratio flow (plain form) -/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

theorem volume_marked_two_point_ratio_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
    let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
    let q (b : ℝ) := (markedKernelHat L b.toNNReal θ).re
    let ratio (b : ℝ) := q b / phi L b.toNNReal θ ^ 2
    Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    DifferentiableWithinAt ℝ ratio (Set.Ici 0) β ∧
    timeDeriv L ratio β = -vRate L β * ratio β + e₁ / phi L β θ ^ 2 := by
  exact Z6.volume_marked_two_point_ratio_flow_of_inputs.{0}
    (fun Λ _ _ J hJ f β hβ => Z6.merger_generator_deriv (Λ := Λ) J hJ f hβ)
    (fun L hL β hβ => Z6.moment_generator hL hβ)
    (fun L hL β hβ θ => Z6.fourier_attachment_second_evolution hL hβ θ)
    (fun L β hβ θ => Z6.sigma_transform_eq_rayleigh hβ θ)
    Z6.box_truncation
    (fun L hL β₂ hβ₂ => Z6.subcritical_uniform_integrability hL hβ₂) hL hβ θ

end Z6
