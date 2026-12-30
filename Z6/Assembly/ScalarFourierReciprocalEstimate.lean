module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.ScalarFourierReciprocalEstimate
public import Z6.Proofs.ScalarRatioInitialTaylorEstimates
public import Z6.Assembly.FourierAttachmentReciprocalEvolution
public import Z6.Assembly.ScalarRatioDerivativeBeforeCrossing
public import Z6.Assembly.SpatialMomentFlow
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.UniformSpatialMoments

/-! # Assembly of the scalar Fourier reciprocal estimate -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

theorem scalar_fourier_reciprocal_estimate (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d := by
  exact scalar_fourier_reciprocal_estimate_of_inputs
    (fun L hL β hβ θ => fourier_attachment_reciprocal_evolution hL hβ θ)
    (scalar_ratio_initial_taylor_estimates_of_inputs
      uniform_spatial_moments
      (fun L hL β hβ0 hβ p => spatial_moment_flow hL hβ0 hβ p)
      stopped_scale_window)
    scalar_ratio_derivative_before_crossing
    stopped_scale_window
    δ M c₀ K K' hδ hc₀ hc₀₁ Cσ

end Z6
