module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Assembly.BoxTruncation
public import Z6.Assembly.ClockDisplacementPairLossAndMass
public import Z6.Assembly.ClockFiniteOpenBondExpectationDerivative
public import Z6.Assembly.FutureVolumeTransport
public import Z6.Assembly.PivotalVolumeMomentBound
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Foundations.UniformIntegrability
public import Z6.Proofs.ClockConnectionThinningInequality
public import Z6.Proofs.ClockExpectedOrderedTwoBondCutCountAlt
public import Z6.Proofs.ClockStoppedScaleConsequencesAlt
public import Z6.Proofs.ClockThinnedScalarTransformAndSusceptibility
public import Z6.Proofs.ClockThinningExactIntensityShift
public import Z6.Proofs.ClockThinningInequalityFreeBoxLimit
public import Z6.Proofs.ClockThinningPastLogTimeWindowAlt
public import Z6.Proofs.OpenPathThinnedPivotalTransforms
public import Z6.Proofs.ThinnedConnectionScaleAndErrorMass

/-! Assembly of the plain open-path thinned pivotal transforms theorem. -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

/-- The marked-root expectation sums a vertex of the root cluster and divides by susceptibility.
Derivatives at the endpoints of the displayed interval are within derivatives. The shared
predicate is used in its supplied form. -/
theorem open_path_thinned_pivotal_transforms (j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C Cj : ℝ, 0 < C ∧ 0 < Cj ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let χ := chiReal L β
        let lam := flowLambda L β
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * χ / aβ
        let w := fun (θ : ℝ) (ω : Bond → Bool) =>
          ∑' x : cluster ω 0, (1 - θ / nχ) ^ pivotalDist ω 0 x
        let wz := fun (θ : ℝ) (ω : Bond → Bool) =>
          normalizedVolume L β (cluster ω 0) * w θ ω
        let g := fun θ => (∫ ω, w θ ω ∂percolationMeasure L β) / χ
        let h := fun θ => (∫ ω, wz θ ω ∂percolationMeasure L β) / χ
        ContDiffOn ℝ (j : ℕ) g (Icc 0 1) ∧ ContDiffOn ℝ (j : ℕ) h (Icc 0 1) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1,
          Integrable (w θ) (percolationMeasure L β) ∧
          Integrable (wz θ) (percolationMeasure L β) ∧
          |g θ - (1 + θ)⁻¹| ≤ C * lam ∧
          |h θ - ((1 + θ) ^ 2)⁻¹| ≤ C * lam ^ (1 / 3 : ℝ) ∧
          |iteratedDerivWithin j g (Icc 0 1) θ| ≤ Cj ∧
          |iteratedDerivWithin j h (Icc 0 1) θ| ≤ Cj := by
  exact (Z6.open_path_thinned_pivotal_transforms_of_inputs
    (Z6.clock_thinned_scalar_transform_and_susceptibility_of_inputs
      (Z6.thinned_connection_scale_and_error_mass_of_inputs
        Z6.clock_thinning_past_log_time_window
        (fun L hL β γ => Z6.clock_thinning_exact_intensity_shift (L := L) hL (β := β) (γ := γ))
        (fun L hL γ β => Z6.clock_connection_thinning_inequality_of_inputs
    (fun L hL E hE f β => Z6.clock_finite_open_bond_expectation_derivative (L := L) hL E hE f (β := β))
    (fun L hL β hβ E hE x => Z6.clock_expected_ordered_two_bond_cut_count (L := L) hL (β := β) hβ E hE x)
    (fun L hL γ β => Z6.clock_thinning_inequality_free_box_limit_of_inputs Z6.box_truncation (fun L hL β h => Z6.subcritical_uniform_integrability (L := L) hL (β₂ := β) h) (L := L) hL (γ := γ) (β := β)) (L := L) hL (γ := γ) (β := β))
        Z6.clock_displacement_pair_loss_and_mass
        Z6.clock_stopped_scale_consequences)
      Z6.clock_stopped_scale_consequences)
    (fun L hL γ β => Z6.clock_connection_thinning_inequality_of_inputs
    (fun L hL E hE f β => Z6.clock_finite_open_bond_expectation_derivative (L := L) hL E hE f (β := β))
    (fun L hL β hβ E hE x => Z6.clock_expected_ordered_two_bond_cut_count (L := L) hL (β := β) hβ E hE x)
    (fun L hL γ β => Z6.clock_thinning_inequality_free_box_limit_of_inputs Z6.box_truncation (fun L hL β h => Z6.subcritical_uniform_integrability (L := L) hL (β₂ := β) h) (L := L) hL (γ := γ) (β := β)) (L := L) hL (γ := γ) (β := β))
    Z6.future_volume_transport
    Z6.stopped_scale_window
    Z6.stopped_normalized_volume_moments
    Z6.pivotal_volume_moment_bound) j δ M c₀ K K' hc₀ hc₀1

end Z6
