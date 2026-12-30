module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwiceVolumeMarkedRatioFlow
public import Z6.Evolution.Generator
public import Z6.Assembly.MomentGenerator
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
public import Z6.Assembly.SigmaTransformEqRayleigh
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Assembly of the twice-volume marked ratio flow -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

theorem twice_volume_marked_ratio_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let ratio (b : ℝ) := (Φ b).toReal / phi L b.toNNReal θ ^ 2
    Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    Φ β < ⊤ ∧ Integrable (fun q => conj (ZX 1 q.1) * contactOperator L β (ZX 1) q.1)
      (rootedLaw L β) ∧
    DifferentiableWithinAt ℝ ratio (Set.Ici 0) β ∧
    timeDeriv L ratio β + (1 + 2 * vRate L β) * ratio β =
      ((1 + vRate L β / 3) * (markedKernelHat L β θ).re +
        2 * (inner (ZX 1) (contactOperator L β (ZX 1))).re + e₂) / phi L β θ ^ 2 := by
  exact twice_volume_marked_ratio_flow_of_inputs.{0}
    (fun Λ _instF _instD J _hJ f β _hβ => Z6.merger_generator_deriv J _hJ f _hβ)
    (fun L _hL β _hβ => Z6.moment_generator _hL _hβ)
    (fun L _hL β _hβ θ => Z6.fourier_attachment_second_evolution _hL _hβ θ)
    (fun L β _hβ θ => Z6.sigma_transform_eq_rayleigh _hβ θ)
    Z6.box_truncation
    (fun L _hL β₂ _hβ₂ => Z6.subcritical_uniform_integrability _hL _hβ₂)
    hL hβ θ

end Z6
