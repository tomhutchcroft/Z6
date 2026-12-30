module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Assembly.ScalarFourierReciprocalEstimate
public import Z6.Assembly.ScalarRatioDerivativeBeforeCrossing
public import Z6.Assembly.ScalarRatioInitialTaylorEstimates
public import Z6.Proofs.ScalarFourierAttachmentRatioEstimate

/-! # Assembly of the scalar Fourier attachment ratio estimate -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem scalar_fourier_attachment_ratio_estimate
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cσ : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) := by
  exact Z6.scalar_fourier_attachment_ratio_estimate_of_inputs
    Z6.scalar_ratio_derivative_before_crossing
    Z6.scalar_ratio_initial_taylor_estimates
    Z6.scalar_fourier_reciprocal_estimate δ M c₀ K K' hδ hc₀ hc₀₁ Cσ

end Z6
