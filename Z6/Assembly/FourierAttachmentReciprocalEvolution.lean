module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FourierAttachmentReciprocalEvolution
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
public import Z6.Assembly.SigmaTransformEqRayleigh

/-! # Assembly of the reciprocal evolution of the Fourier attachment -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

theorem fourier_attachment_reciprocal_evolution {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹ - 1
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z θ) ∧ markVariance L β θ < ⊤ ∧
    DifferentiableWithinAt ℝ a (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
    timeDeriv L a β =
      (2 * (markVariance L β θ).toReal - R θ - gRate L β * ω β) / phi L β θ ^ 2 ∧
    timeDeriv L reciprocal β = reciprocal β + (1 - a β) := by
  exact fourier_attachment_reciprocal_evolution_of_inputs
    (fun _L hL _β hβ θ => Z6.fourier_attachment_second_evolution hL hβ θ)
    (fun _L _β hβ θ => Z6.sigma_transform_eq_rayleigh hβ θ) hL hβ θ

end Z6
