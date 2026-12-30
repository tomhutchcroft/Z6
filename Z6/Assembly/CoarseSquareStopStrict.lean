module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Assembly.CommonBoundaryMassBound
public import Z6.Assembly.FourierAttachmentReciprocalEvolution
public import Z6.Assembly.ScalarRatioDerivativeBeforeCrossing
public import Z6.Assembly.SigmaTransformEqRayleigh
public import Z6.Assembly.SpatialMomentFlow
public import Z6.Assembly.StoppedFourierSquareTail
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Proofs.CoarseSquareStopStrict
public import Z6.Proofs.PrimitiveBoundaryMassEstimates
public import Z6.Proofs.ScalarFourierAttachmentRatioEstimate
public import Z6.Proofs.ScalarFourierProfileComparison
public import Z6.Proofs.ScalarFourierReciprocalEstimate
public import Z6.Proofs.ScalarRatioInitialTaylorEstimates

/-! # Assembly of the strict coarse square stop -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem coarse_square_stop_strict (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    |ratio β - 1| < τ := by
  exact Z6.coarse_square_stop_strict_of_inputs
    Z6.stopped_fourier_square_tail
    (Z6.scalar_fourier_profile_comparison_of_inputs
      (Z6.scalar_fourier_reciprocal_estimate_of_inputs
        (fun L hL β hβ θ => Z6.fourier_attachment_reciprocal_evolution hL hβ θ)
        (Z6.scalar_ratio_initial_taylor_estimates_of_inputs
          Z6.uniform_spatial_moments (fun L hL β h0 hβ p => Z6.spatial_moment_flow hL h0 hβ p) Z6.stopped_scale_window)
        Z6.scalar_ratio_derivative_before_crossing
        Z6.stopped_scale_window)
      (Z6.scalar_fourier_attachment_ratio_estimate_of_inputs
        Z6.scalar_ratio_derivative_before_crossing
        (Z6.scalar_ratio_initial_taylor_estimates_of_inputs
          Z6.uniform_spatial_moments (fun L hL β h0 hβ p => Z6.spatial_moment_flow hL h0 hβ p) Z6.stopped_scale_window)
        (Z6.scalar_fourier_reciprocal_estimate_of_inputs
          (fun L hL β hβ θ => Z6.fourier_attachment_reciprocal_evolution hL hβ θ)
          (Z6.scalar_ratio_initial_taylor_estimates_of_inputs
            Z6.uniform_spatial_moments (fun L hL β h0 hβ p => Z6.spatial_moment_flow hL h0 hβ p) Z6.stopped_scale_window)
          Z6.scalar_ratio_derivative_before_crossing
          Z6.stopped_scale_window))
      (fun L β hβ θ => Z6.sigma_transform_eq_rayleigh hβ θ))
    (Z6.primitive_boundary_mass_estimates_of_inputs
      Z6.common_boundary_mass_bound Z6.stopped_scale_window)
    τ R₀ hτ hR₀ hcut δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop

end Z6
