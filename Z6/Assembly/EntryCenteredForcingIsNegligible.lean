module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Assembly.BoxTruncation
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryFourierLogisticInequality
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.EntryCenteredForcingIsNegligible
import Z6.Proofs.EntryCenteredSecondBiasVarianceAndCovariance
import Z6.Proofs.EntryCenteredSpatialCurvatureGain
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseSquareStopCloses
import Z6.Proofs.EntryFourierGapAtInitialTimeOrCrossing
import Z6.Proofs.EntryInitialSpatialScaleAlt
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.EntryWalkPathDomination

/-! # `entry_centered_forcing_is_negligible` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- The three centered terms are quantified by their power bounds. In the susceptibility identity the
additional term is 2η₁. -/
theorem entry_centered_forcing_is_negligible :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let D₁ := finLift (attachRate L β 1)
      let D₂ := finLift (attachRate L β 2)
      let Z := normalizedVolume L β
      let var := secondBiasedVar L β (attachRate L β 1)
      let cov := vbCov L β (attachRate L β 1) (attachRate L β 2)
      let G := flowG L β
      let χ := chiReal L β
      let ξ2 := xiSqReal L β
      let gammaTerm := finLift fun A =>
        ((attachMoment L β A 1).toReal - G * χ * A.card) *
          ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2
      let Γ := 4 * clusterAverageReal L β gammaTerm
      let j := entryJ L
      eta1 L β < ⊤ ∧ eta2 L β < ⊤ ∧
      volumeMoment L β 2 < ⊤ ∧ 0 < zetaReal L β ∧
      Integrable (fun p => Z p.1 * (D₁ p.1 - 1) ^ 2) (rootedLaw L β) ∧
      Integrable (fun p => (D₁ p.1 - volumeBiasedReal L β D₁) *
        (D₂ p.1 - volumeBiasedReal L β D₂)) (rootedLaw L β) ∧
      0 < G ∧ 0 < χ ∧ spatialSecondMoment L β < ⊤ ∧ 0 < ξ2 ∧
      Integrable (fun ω => gammaTerm (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      var + |cov| ≤ C * j ^ 2 * entryR L ∧
      |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * j ^ (4 / 3 : ℝ) ∧
      2 * (eta1 L β).toReal ≤ C * j ^ 2 := by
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
    have h_entry_centered_second_bias_variance_and_covariance := @Z6.entry_centered_second_bias_variance_and_covariance_of_inputs
        (@h_entry_coarse_early_regime) (@h_entry_stopped_volume_and_spatial_moments)
    have h_entry_centered_spatial_curvature_gain := @Z6.entry_centered_spatial_curvature_gain_of_inputs
        (@h_entry_coarse_early_regime)
    @Z6.entry_centered_forcing_is_negligible_of_inputs
        (@h_entry_centered_second_bias_variance_and_covariance)
        (@h_entry_centered_spatial_curvature_gain)

end Z6
