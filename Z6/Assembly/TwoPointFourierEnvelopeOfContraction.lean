module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwoPointFourierEnvelopeOfContraction
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.SigmaTransformEqRayleigh

/-! # Assembly of the two-point Fourier envelope of the contraction -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The radius in the convergence bound may be enlarged by the fixed scale-comparison factor. -/
theorem two_point_fourier_envelope_of_contraction (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ κ) := by
  exact two_point_fourier_envelope_of_contraction_of_inputs
    (fun L hL β hβ θ => Z6.fourier_attachment_second_evolution hL hβ θ)
    Z6.stopped_scale_window
    (fun L β hβ θ => Z6.sigma_transform_eq_rayleigh hβ θ) δ M c₀ K K' hc₀ hc₀1

end Z6
