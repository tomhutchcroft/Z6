module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.ScalarRatioDerivativeBeforeCrossing
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.FourierAttachmentReciprocalEvolution
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
public import Z6.Foundations.SmallFrequency

/-! # Assembly of the scalar ratio derivative before crossing -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

theorem scalar_ratio_derivative_before_crossing (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let H := Real.log (1 / d)
    let cR := (4 * (1 + R ^ 2 / 12))⁻¹
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    ∀ βs : ℝ≥0, βs ≤ β → flowTime L βs = flowTime L β - H / 2 →
    1 / 2 < phi L βs θ ∧ ∀ b ∈ Set.Icc βs β,
      Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧ flowLambda L b ≤ 2 * d ∧
      |xiSqReal L b / xiSqReal L β / Real.exp (flowTime L b - flowTime L β) - 1| ≤ C * d * H ∧
      ((∀ v ∈ Set.Icc βs b, 2 * cR < phi L v θ) → |timeDeriv L a b| ≤ C * R ^ 4 * d) := by
  exact scalar_ratio_derivative_before_crossing_of_inputs
    stopped_scale_window
    (fun L hL β hβ θ => fourier_attachment_reciprocal_evolution hL hβ θ)
    (fun L hL β hβ θ => fourier_attachment_second_evolution hL hβ θ)
    (fun L hL β hβ θ => one_sub_phi_le hL hβ θ)
    δ M c₀ K K' hc₀ hc₀₁

end Z6
