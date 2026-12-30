module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Assembly.ExactForcingIdentities
public import Z6.Evolution.Generator
public import Z6.Assembly.DeficitPositivity
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability
import Z6.Proofs.FourierAttachmentSecondEvolution

/-!
# The second Fourier evolution (plain form)

The box-to-lattice transfer is inline in the conditional proof.
-/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

theorem fourier_attachment_second_evolution {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β :=
  fourier_attachment_second_evolution_of_inputs
    (fun _ hL _ hβ0 hβ => exact_forcing_identities hL hβ0 hβ)
    (fun (Λ : Type) _instF _instD J hJ f _ hβ =>
      @merger_generator_deriv Λ _instF _instD J hJ f _ hβ)
    (fun _ hL _ hβ => deficit_positivity hL hβ)
    (fun L => box_truncation L)
    (fun _ hL _ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    hL hβ θ

end Z6
