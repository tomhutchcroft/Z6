module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseScalarReciprocalAndAttachmentProfiles
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryEarlyWindowCommonBoundaryHundredthMoment
import Z6.Assembly.EntryEarlyWindowMixedReturnEntryAndExceptionalRows
import Z6.Assembly.EntryEarlyWindowPositiveVariation
import Z6.Assembly.EntryFourierLogisticInequality
import Z6.Assembly.EntryInitialWalkComparison
import Z6.Assembly.EntryPositiveScaleDecomposition
import Z6.Assembly.EntryPositiveTreeContractions
import Z6.Assembly.EntryRestoredAlternatingKernelComparison
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedForcingBeforeVarianceTransient
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MarkedKernelHatLocalRegularity
import Z6.Assembly.SigmaOffEqPivotalWeight
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Concentration.FirstEdge
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.EntryCoarseAlternatingHilbertSchmidtIntegral
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEarlyRegimeV2
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseInputsForEarlyAnalyticEstimates
import Z6.Proofs.EntryCoarseSquareStopCloses
import Z6.Proofs.EntryEarlyAlternatingOperator
import Z6.Proofs.EntryEarlyWindowBulkArmNormsDS
import Z6.Proofs.EntryEarlyWindowClippedSourceBoundsOfInputs
import Z6.Proofs.EntryEarlyWindowEarlierRowRateOfInputsV2
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2
import Z6.Proofs.EntryEarlyWindowExplorationGeneralTestBoundOfInputs
import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputs
import Z6.Proofs.EntryEarlyWindowIncomingMixtureOfInputs
import Z6.Proofs.EntryEarlyWindowKappaTwoEnvelopesDS
import Z6.Proofs.EntryEarlyWindowLateFourierBoundsOfInputs
import Z6.Proofs.EntryEarlyWindowMarkedEnergyHighFrequencyTailOfInputs
import Z6.Proofs.EntryEarlyWindowMarkedEnergyMultiplierFlowOfInputs
import Z6.Proofs.EntryEarlyWindowMixedReturnOfInputsV4
import Z6.Proofs.EntryEarlyWindowPivotalCutOfInputs
import Z6.Proofs.EntryEarlyWindowQEnvelopeDS
import Z6.Proofs.EntryEarlyWindowRootedTestInterpolatedTreeNormOfInputs
import Z6.Proofs.EntryEarlyWindowRootedTestTreeNorm
import Z6.Proofs.EntryEarlyWindowRowsAndHeightOfInputsV2
import Z6.Proofs.EntryEarlyWindowSourceBlockBoundsOfInputs
import Z6.Proofs.EntryEarlyWindowSpatialRowRateDS
import Z6.Proofs.EntryFourierGapAtInitialTimeOrCrossing
import Z6.Proofs.EntryInitialSpatialScaleAlt
import Z6.Proofs.EntryLogarithmicHistoryScaleComparisons
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryOperatorCommonBoundaryMass
import Z6.Proofs.EntryOperatorProfilesAndCoarseLookbacks
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.EntryWalkPathDomination
import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
import Z6.Proofs.UniformPivotalTailBoundsAlt

/-! # `entry_early_window_mixed_return` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- The finite list `(m, i, l)` is inside the constant. -/
theorem entry_early_window_mixed_return (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let j₀ := entryJ L
      let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let ell (m : ℕ) (A D : Finset Site) :=
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ D) m x)
      let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
        ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
      (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
        ∀ f : Set Site → ℝ≥0∞,
          (∀ (x : Site) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
          E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) := by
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
    have h_entry_positive_tree_contractions := @Z6.entry_positive_tree_contractions
    have h_lambda_flow := @Z6.lambda_flow
    have h_uniform_pivotal_tail_bounds := @Z6.uniform_pivotal_tail_bounds
    have h_sigmaOff_eq_pivotal_weight := @Z6.sigmaOff_eq_pivotal_weight
    have h_sigmaOff_le_interaction_mu_convolution := @Z6.sigmaOff_le_interaction_mu_convolution
    have h_first_edge_bound := @Z6.first_edge_bound
    have h_entry_early_window_positive_variation := @Z6.entry_early_window_positive_variation
    have h_marked_kernel_hat_local_regularity := @Z6.marked_kernel_hat_local_regularity
    have h_entry_early_window_rooted_test_tree_norm := @Z6.entry_early_window_rooted_test_tree_norm
    have h_contact_operator_boundary_form := @Z6.contact_operator_boundary_form
    have h_entry_positive_scale_decomposition := @Z6.entry_positive_scale_decomposition
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral
    have h_entry_coarse_scalar_reciprocal_and_attachment_profiles := @Z6.entry_coarse_scalar_reciprocal_and_attachment_profiles
    have h_entry_restored_alternating_kernel_comparison := @Z6.entry_restored_alternating_kernel_comparison
    have h_entry_stopped_forcing_before_variance_transient := @Z6.entry_stopped_forcing_before_variance_transient
    have h_entry_initial_walk_comparison := @Z6.entry_initial_walk_comparison
    have h_entry_early_window_common_boundary_hundredth_moment := @Z6.entry_early_window_common_boundary_hundredth_moment
    have h_fourier_attachment_second_evolution := @Z6.fourier_attachment_second_evolution
    have h_entry_early_window_mixed_return_entry_and_exceptional_rows := @Z6.entry_early_window_mixed_return_entry_and_exceptional_rows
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
    have h_entry_logarithmic_history_scale_comparisons := @Z6.entry_logarithmic_history_scale_comparisons_of_inputs
        (@h_entry_coarse_early_regime)
    have h_entry_coarse_inputs_for_early_analytic_estimates := @Z6.entry_coarse_inputs_for_early_analytic_estimates_of_inputs
        (@h_entry_coarse_early_regime) (@h_entry_logarithmic_history_scale_comparisons)
        (@h_entry_positive_tree_contractions) (@h_entry_stopped_dyadic_history_and_kernel_bounds)
        (@h_lambda_flow) (@h_entry_coarse_stopped_intensity_range)
    have h_entry_coarse_early_regime_v2 := @Z6.entry_coarse_early_regime_v2_of_inputs
        (@h_entry_stopped_drift_decay_and_stop_improvement)
        (@h_entry_stopped_variance_bounds_before_and_after_transient)
        (@h_entry_stopped_volume_and_spatial_moments)
        (@h_entry_stopped_fourier_envelope_from_logistic) (@h_entry_coarse_square_stop_closes)
        (@h_entry_coarse_energy_and_smoothed_weak_norm)
    have h_entry_early_window_pivotal_cut := @Z6.entry_early_window_pivotal_cut_of_inputs
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
        (@h_uniform_pivotal_tail_bounds)
    have h_entry_early_window_clipped_source_bounds := @Z6.entry_early_window_clipped_source_bounds_of_inputs
        (@h_entry_early_window_pivotal_cut) (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_coarse_early_regime_v2) (@h_sigmaOff_eq_pivotal_weight)
        (@h_sigmaOff_le_interaction_mu_convolution) (@h_first_edge_bound)
    have h_entry_early_window_source_block_bounds := @Z6.entry_early_window_source_block_bounds_of_inputs
        (@h_entry_early_window_clipped_source_bounds) (@h_entry_early_window_positive_variation)
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
    have h_entry_early_window_incoming_mixture := @Z6.entry_early_window_incoming_mixture_of_inputs
        (@h_entry_early_window_clipped_source_bounds) (@h_entry_early_window_positive_variation)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
    have h_entry_early_window_q_envelope := @Z6.entry_early_window_q_envelope_of_inputs
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
    have h_entry_early_window_marked_energy_multiplier_flow := @Z6.entry_early_window_marked_energy_multiplier_flow_of_inputs
        (@h_marked_kernel_hat_local_regularity)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
    have h_entry_early_window_late_fourier_bounds := @Z6.entry_early_window_late_fourier_bounds_of_inputs
        (@h_entry_coarse_early_regime_v2) (@h_entry_coarse_inputs_for_early_analytic_estimates)
    have h_entry_early_window_marked_energy_high_frequency_tail := @Z6.entry_early_window_marked_energy_high_frequency_tail_of_inputs
        (@h_entry_early_window_marked_energy_multiplier_flow)
        (@h_entry_early_window_late_fourier_bounds) (@h_entry_early_window_q_envelope)
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
    have h_entry_early_window_rows_and_height := @Z6.entry_early_window_rows_and_height_of_inputs
        (@h_entry_early_window_q_envelope) (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_coarse_early_regime_v2) (@h_entry_early_window_source_block_bounds)
        (@h_entry_early_window_marked_energy_high_frequency_tail)
        (@h_entry_early_window_late_fourier_bounds)
    have h_entry_early_window_spatial_row_rate := @Z6.entry_early_window_spatial_row_rate_of_inputs
        (@h_entry_early_window_rows_and_height)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_window_source_block_bounds)
    have h_entry_early_window_exploration_general_test_bound := @Z6.entry_early_window_exploration_general_test_bound_of_inputs
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
    have h_entry_early_window_exploration_rate_and_refinement := @Z6.entry_early_window_exploration_rate_and_refinement_of_inputs
        (@h_entry_early_window_exploration_general_test_bound)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_window_late_fourier_bounds) (@h_entry_early_window_rooted_test_tree_norm)
    have h_entry_early_window_earlier_row_rate := @Z6.entry_early_window_earlier_row_rate_of_inputs
        (@h_entry_early_window_rows_and_height)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_window_source_block_bounds)
        (@h_entry_early_window_exploration_rate_and_refinement)
    have h_entry_early_window_bulk_arm_norms := @Z6.entry_early_window_bulk_arm_norms_of_inputs
        (@h_entry_early_window_rows_and_height) (@h_entry_early_window_earlier_row_rate)
        (@h_entry_early_window_spatial_row_rate)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_window_incoming_mixture)
    have h_entry_early_window_rooted_test_interpolated_tree_norm := @Z6.entry_early_window_rooted_test_interpolated_tree_norm_of_inputs
        (@h_entry_early_window_rooted_test_tree_norm) (@h_entry_coarse_early_regime_v2)
    have h_entry_early_window_entry_and_exceptional_remainder := @Z6.entry_early_window_entry_and_exceptional_remainder_of_inputs
        (@h_entry_early_window_rows_and_height) (@h_entry_early_window_earlier_row_rate)
        (@h_entry_early_window_spatial_row_rate)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_window_incoming_mixture) (@h_entry_early_window_rooted_test_tree_norm)
        (@h_entry_early_window_rooted_test_interpolated_tree_norm)
        (@h_entry_early_window_late_fourier_bounds)
    have h_entry_operator_common_boundary_mass := @Z6.entry_operator_common_boundary_mass_of_inputs
        (@h_contact_operator_boundary_form) (@h_entry_marked_two_point_tree_bounds)
        (@h_entry_positive_scale_decomposition) (@h_entry_stopped_dyadic_history_and_kernel_bounds)
        (@h_entry_coarse_stopped_intensity_range) (@h_entry_coarse_early_regime)
    have h_entry_coarse_alternating_hilbert_schmidt_integral := @Z6.entry_coarse_alternating_hilbert_schmidt_integral_of_inputs_v3
        (@h_entry_coarse_early_regime) (@h_global_operator_norm_and_square_integral)
    have h_entry_operator_profiles_and_coarse_lookbacks := @Z6.entry_operator_profiles_and_coarse_lookbacks_of_inputs
        (@h_entry_coarse_scalar_reciprocal_and_attachment_profiles)
        (@h_entry_restored_alternating_kernel_comparison)
        (@h_entry_coarse_alternating_hilbert_schmidt_integral) (@h_entry_coarse_early_regime)
        (@h_entry_walk_heat_kernel) (@h_entry_stopped_forcing_before_variance_transient)
        (@h_entry_initial_walk_comparison) (@h_entry_stopped_dyadic_history_and_kernel_bounds)
    have h_entry_early_alternating_operator := @Z6.entry_early_alternating_operator_of_inputs
        (@h_entry_operator_common_boundary_mass) (@h_entry_restored_alternating_kernel_comparison)
        (@h_entry_operator_profiles_and_coarse_lookbacks)
    have h_entry_early_window_kappa_two_envelopes := @Z6.entry_early_window_kappa_two_envelopes_of_inputs
        (@h_entry_early_window_common_boundary_hundredth_moment) (@h_entry_early_window_q_envelope)
        (@h_entry_early_alternating_operator) (@h_entry_coarse_early_regime_v2)
        (@h_fourier_attachment_second_evolution)
    @Z6.entry_early_window_mixed_return_of_inputs (@h_entry_early_window_rows_and_height)
        (@h_entry_early_window_common_boundary_hundredth_moment)
        (@h_entry_early_window_kappa_two_envelopes) (@h_entry_early_window_spatial_row_rate)
        (@h_entry_early_window_earlier_row_rate) (@h_entry_early_window_bulk_arm_norms)
        (@h_entry_early_window_entry_and_exceptional_remainder)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_window_incoming_mixture)
        (@h_entry_early_window_mixed_return_entry_and_exceptional_rows) C₀ hC₀

end Z6
