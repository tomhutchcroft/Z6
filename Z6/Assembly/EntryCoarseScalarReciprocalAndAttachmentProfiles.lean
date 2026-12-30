module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Assembly.BoxTruncation
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryFourierLogisticInequality
import Z6.Assembly.EntryPositiveTreeContractions
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.FourierAttachmentReciprocalEvolution
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseScalarReciprocalAndAttachmentProfiles
import Z6.Proofs.EntryCoarseSquareStopCloses
import Z6.Proofs.EntryFourierGapAtInitialTimeOrCrossing
import Z6.Proofs.EntryInitialSpatialScaleAlt
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.EntryWalkPathDomination

/-! # `entry_coarse_scalar_reciprocal_and_attachment_profiles` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- The first-crossing window extends back to t-H, with H=log(1/j). Its right half uses Taylor
estimates at an extra H/2 lookback. The σ fourth moment is used on this coarse window. -/
theorem entry_coarse_scalar_reciprocal_and_attachment_profiles :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      Cb * entryR L ≤ flowTime L β - Real.log (1 / j) →
      ∀ θ : UnitAddTorus (Fin 6),
        let w := torusFreqNorm θ * corrLength L β
        let R := max 1 w
        R ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
        let ψ := F22.psiAtFrequency L β θ
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        0 < phi L β θ ∧ ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧
        ‖markRayleigh L β θ‖ ≤ C * ψ ∧
        |(phi L β θ)⁻¹ - 1 - w ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
        |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j) := by
  exact
    have h_entry_walk_heat_kernel := @Z6.entry_walk_heat_kernel
    have h_entry_initial_spatial_scale := @Z6.entry_initial_spatial_scale
    have h_entry_stopped_volume_and_spatial_moments := @Z6.entry_stopped_volume_and_spatial_moments
    have h_entry_coarse_bootstrap_setup := @Z6.entry_coarse_bootstrap_setup
    have h_entry_walk_path_domination := @Z6.entry_walk_path_domination
    have h_fourier_mark_norm := @Z6.fourier_mark_norm
    have h_entry_walk_initial_bounds := @Z6.entry_walk_initial_bounds
    have h_entry_fourier_logistic_inequality := @Z6.entry_fourier_logistic_inequality
    have h_entry_stopped_drift_decay_and_stop_improvement := @Z6.entry_stopped_drift_decay_and_stop_improvement
    have h_box_truncation := @Z6.box_truncation
    have h_subcritical_uniform_integrability := @Z6.subcritical_uniform_integrability
    have h_entry_marked_two_point_tree_bounds := @Z6.entry_marked_two_point_tree_bounds
    have h_entry_coarse_stopped_intensity_range := @Z6.entry_coarse_stopped_intensity_range
    have h_entry_stopped_dyadic_history_and_kernel_bounds := @Z6.entry_stopped_dyadic_history_and_kernel_bounds
    have h_entry_stopped_variance_bounds_before_and_after_transient := @Z6.entry_stopped_variance_bounds_before_and_after_transient
    have h_fourier_attachment_reciprocal_evolution := @Z6.fourier_attachment_reciprocal_evolution
    have h_entry_positive_tree_contractions := @Z6.entry_positive_tree_contractions
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_entry_fourier_gap_at_initial_time_or_crossing := @Z6.entry_fourier_gap_at_initial_time_or_crossing_of_inputs
        (@h_entry_walk_heat_kernel) (@h_entry_initial_spatial_scale)
        (@h_entry_stopped_volume_and_spatial_moments) (@h_entry_coarse_bootstrap_setup)
        (@h_entry_walk_path_domination) (@h_fourier_mark_norm) (@h_entry_walk_initial_bounds)
    have h_entry_stopped_fourier_envelope_from_logistic := @Z6.entry_stopped_fourier_envelope_from_logistic_of_inputs
        (@h_entry_fourier_logistic_inequality) (@h_entry_fourier_gap_at_initial_time_or_crossing)
    have h_entry_coarse_square_stop_closes := @Z6.entry_coarse_square_stop_closes_of_inputs
        (@h_entry_stopped_fourier_envelope_from_logistic) (@h_entry_walk_heat_kernel)
        (@h_entry_walk_initial_bounds) (@h_entry_stopped_drift_decay_and_stop_improvement)
        (@h_entry_coarse_bootstrap_setup) (@h_box_truncation) (@h_subcritical_uniform_integrability)
    have h_entry_coarse_energy_and_smoothed_weak_norm := @Z6.entry_coarse_energy_and_smoothed_weak_norm_of_inputs
        (@h_entry_marked_two_point_tree_bounds) (@h_entry_coarse_stopped_intensity_range)
        (@h_entry_coarse_square_stop_closes) (@h_entry_stopped_dyadic_history_and_kernel_bounds)
        (@h_entry_coarse_bootstrap_setup)
    have h_entry_coarse_early_regime := @Z6.entry_coarse_early_regime_of_inputs
        (@h_entry_stopped_drift_decay_and_stop_improvement)
        (@h_entry_stopped_variance_bounds_before_and_after_transient)
        (@h_entry_stopped_volume_and_spatial_moments)
        (@h_entry_stopped_fourier_envelope_from_logistic) (@h_entry_coarse_square_stop_closes)
        (@h_entry_coarse_energy_and_smoothed_weak_norm)
    @Z6.entry_coarse_scalar_reciprocal_and_attachment_profiles_of_inputs
        (@h_fourier_attachment_reciprocal_evolution) (@h_entry_coarse_early_regime)
        (@h_entry_positive_tree_contractions) (@h_scalar_fourier_profile_comparison)

end Z6
