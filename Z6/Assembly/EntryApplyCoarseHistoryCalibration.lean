module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
import Z6.Assembly.AlternatingCycleLocalPathTestBoundOnHistory
import Z6.Assembly.AlternatingCycleSeparatedPathIntersectionOnHistory
import Z6.Assembly.AlternatingVolumeBlockHilbertSchmidtOnHistory
import Z6.Assembly.ClusterGraphTruncationBoundsOnHistory
import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsV2OfInputs
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseScalarReciprocalAndAttachmentProfiles
import Z6.Assembly.EntryCoarseSquareStopCloses
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryCorrelationLengthDominatesInteractionRange
import Z6.Assembly.EntryEarlyAnalyticEstimates
import Z6.Assembly.EntryEarlyTripleWeightedAndPositivePairContacts
import Z6.Assembly.EntryInitialWalkComparison
import Z6.Assembly.EntryLargeContactHilbertSchmidtFromCoarseHistory
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Assembly.EntryPositiveScaleDecomposition
import Z6.Assembly.EntryPositiveTreeContractions
import Z6.Assembly.EntryRestoredAlternatingKernelComparison
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedForcingBeforeVarianceTransient
import Z6.Assembly.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.IndividualOpenPathLawsOnHistory
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.OddFirstPathSharedBoundaryBoundOnHistory
import Z6.Assembly.OddFirstPathSubpathBoundOnHistory
import Z6.Assembly.PolynomialAttachmentOnInitialHistory
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.ScalarProfileOnInitialHistory
import Z6.Assembly.SmallClusterSeededCycleAndPathOnHistory
import Z6.Assembly.SquareProfileOnInitialHistory
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TwiceVolumeMarkedRatioFlow
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.TwoFrequencyMarkedCycleProfileOnHistory
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VolumeMarkedEvolutionErrorBound
import Z6.Assembly.VolumeMarkedTwoPointRatioFlow
import Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2
import Z6.Proofs.CoarseHistoryCalibrationParameterChoiceV3OfInputs
import Z6.Proofs.CoarseHistoryHierarchyIntegrationV2OfInputs
import Z6.Proofs.CycleProfilesOnInitialHistory
import Z6.Proofs.EntryApplyCoarseHistoryCalibrationV6
import Z6.Proofs.EntryCoarseAlternatingHilbertSchmidtIntegral
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseInputsForEarlyAnalyticEstimates
import Z6.Proofs.EntryEarlyAlternatingOperator
import Z6.Proofs.EntryEarlyFiniteMarkedProfiles
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates
import Z6.Proofs.EntryLogarithmicHistoryScaleComparisons
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryOperatorCommonBoundaryMass
import Z6.Proofs.EntryOperatorProfilesAndCoarseLookbacks
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsOnHistoryV2OfInputsV2
import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV3OfInputs
import Z6.Proofs.FixedRankSpatialCycleLawsOnHistoryV3OfInputs
import Z6.Proofs.JoiningPairMomentsAndPowerTailsOnHistoryV2
import Z6.Proofs.LossCalibrationOnCoarseHistoryV2OfInputs
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.ScaleWindowComparisonsOnHistory
import Z6.Proofs.SmallSeedIntensityAndLikelihoodAlt
import Z6.Proofs.ThreeMarkProductProfileV2
import Z6.Proofs.UniformPivotalTailBoundsAlt
import Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryV2

/-! # `entry_apply_coarse_history_calibration` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- The polynomial time bound holds with `K₀ = 1`. The loss tolerance is reached after the longer
lookback. The residual envelope keeps the inverse power from the initial data and the boundary term
at rank N. -/
theorem entry_apply_coarse_history_calibration :
    ∃ Cboundary > (0 : ℝ),
    ∀ (n₀ rankMax : ℕ) (ε ν : ℝ), 1 ≤ n₀ → 0 < ε → 0 < ν →
    ∃ N : ℕ, max 2701 (n₀ + 1) ≤ N ∧ Odd N ∧ Cboundary / N ≤ ε / 3 ∧
    ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ order : ℕ, 1 ≤ order →
    ∃ K₁ K C : ℝ, 0 < K₁ ∧ K₁ ≤ K ∧ 0 < C ∧
    ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryS0 L / 16
      let aStar := a + K₁ * H
      let finalStart := a + K * H
      let ranks := max rankMax (N + 3)
      0 < j ∧ j < j₀ ∧ 1 + entryS0 L ≤ j⁻¹ ∧ finalStart ≤ entryS0 L / 8 ∧
      EntryFixedRank Cboundary ranks ν γ c order C L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        aStar ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        F20b.EarlyTopRank ranks γ c C L β ∧ F20b.EarlyCycleSystem ranks ν c order C L β ∧
        F20b.EarlyLossSystem Cboundary ranks ν c order C L β ∧
        ∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
          let Θ := C * j ^ c + C * Real.exp (-(flowTime L β - aStar) / 2) * j ^ (-C)
          |normalizedPathDeficit L β n - cycleConst (n + 1)| +
          |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
          |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
          |spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤
            Cboundary / N + Θ) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      finalStart ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ n₀ + 2 →
        (∀ i : Fin q, i ≠ 0 →
          cycleSum L β q (markVector [0, i]) < ⊤ ∧
          |normalizedCycleSum L β q (markVector [0, i]) - cycleConst q| ≤ ε ∧
          |spatialCycleCoeff L β q i - spatialCycleConst q i.val| ≤ ε) ∧
        (∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
          let target := if Function.Injective m then threeMarkConstDistinct q else threeMarkConstDoubled q
          cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L β q (markVector (List.ofFn m)) - target| ≤ ε) ∧
        (2700 ≤ q → Even q →
          cycleSum L β q (markVector [0, 0]) < ⊤ ∧
          |normalizedCycleSum L β q (markVector [0, 0]) - (cycleConst (q - 1) + 2 * cycleConst q)| ≤ ε ∧
          ∀ i : Fin q, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
            let f (p : EuclideanSpace ℝ (Fin 6)) := profilePsi p ^ (q - i.val + 1) *
              profilePsi (p + w) ^ (i.val + 1)
            Integrable f omegaMeasure ∧
            ‖phasedCycleSum L β q i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β q : ℂ) -
              (profilePsi w ^ 2 * ∫ p, f p ∂omegaMeasure : ℝ)‖ ≤ ε)) ∧
      (∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
        |normalizedPathDeficit L β n - cycleConst (n + 1)| +
        |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
        |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
        |spatialPathDeficitCoeff L β n -
          (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤ ε) ∧
      let U := cycleUnitU L β 2
      let ζ := zetaReal L β
      0 < U ∧ 0 < ζ ∧ lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧ ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
      |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
        |(lossP2 L β).toReal / (U * ζ) - 3 / 2| +
        |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
        |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| ≤ ε ∧
      |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| ≤ ε := by
  exact
    have h_entry_marked_two_point_tree_bounds := @Z6.entry_marked_two_point_tree_bounds
    have h_entry_coarse_stopped_intensity_range := @Z6.entry_coarse_stopped_intensity_range
    have h_entry_coarse_square_stop_closes := @Z6.entry_coarse_square_stop_closes
    have h_entry_stopped_dyadic_history_and_kernel_bounds := @Z6.entry_stopped_dyadic_history_and_kernel_bounds
    have h_entry_coarse_bootstrap_setup := @Z6.entry_coarse_bootstrap_setup
    have h_entry_stopped_drift_decay_and_stop_improvement := @Z6.entry_stopped_drift_decay_and_stop_improvement
    have h_entry_stopped_variance_bounds_before_and_after_transient := @Z6.entry_stopped_variance_bounds_before_and_after_transient
    have h_entry_stopped_volume_and_spatial_moments := @Z6.entry_stopped_volume_and_spatial_moments
    have h_entry_stopped_fourier_envelope_from_logistic := @Z6.entry_stopped_fourier_envelope_from_logistic
    have h_contact_operator_boundary_form := @Z6.contact_operator_boundary_form
    have h_entry_positive_scale_decomposition := @Z6.entry_positive_scale_decomposition
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral
    have h_entry_coarse_scalar_reciprocal_and_attachment_profiles := @Z6.entry_coarse_scalar_reciprocal_and_attachment_profiles
    have h_entry_restored_alternating_kernel_comparison := @Z6.entry_restored_alternating_kernel_comparison
    have h_entry_walk_heat_kernel := @Z6.entry_walk_heat_kernel
    have h_entry_stopped_forcing_before_variance_transient := @Z6.entry_stopped_forcing_before_variance_transient
    have h_entry_initial_walk_comparison := @Z6.entry_initial_walk_comparison
    have h_three_mark_normalized_evolution_bound := @Z6.three_mark_normalized_evolution_bound
    have h_marked_kernel_displacement_second_moment := @Z6.marked_kernel_displacement_second_moment
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_volume_marked_two_point_ratio_flow := @Z6.volume_marked_two_point_ratio_flow
    have h_twice_volume_marked_ratio_flow := @Z6.twice_volume_marked_ratio_flow
    have h_scalar_profile_on_initial_history := @Z6.scalar_profile_on_initial_history
    have h_polynomial_attachment_on_initial_history := @Z6.polynomial_attachment_on_initial_history
    have h_volume_marked_evolution_error_bound := @Z6.volume_marked_evolution_error_bound
    have h_marked_kernel_ratio_profile := @Z6.marked_kernel_ratio_profile
    have h_twice_volume_marked_ratio_profile := @Z6.twice_volume_marked_ratio_profile
    have h_square_profile_on_initial_history := @Z6.square_profile_on_initial_history
    have h_entry_positive_tree_contractions := @Z6.entry_positive_tree_contractions
    have h_lambda_flow := @Z6.lambda_flow
    have h_entry_pivotal_pointwise_inequalities := @Z6.entry_pivotal_pointwise_inequalities
    have h_alternating_marked_trace_profiles_on_history_v2 := @Z6.alternating_marked_trace_profiles_on_history_v2
    have h_alternating_volume_block_hilbert_schmidt_on_history := @Z6.alternating_volume_block_hilbert_schmidt_on_history
    have h_individual_open_path_laws_on_history := @Z6.individual_open_path_laws_on_history
    have h_alternating_cycle_local_path_test_bound_on_history := @Z6.alternating_cycle_local_path_test_bound_on_history
    have h_alternating_cycle_separated_path_intersection_on_history := @Z6.alternating_cycle_separated_path_intersection_on_history
    have h_odd_first_path_shared_boundary_bound_on_history := @Z6.odd_first_path_shared_boundary_bound_on_history
    have h_small_cluster_seeded_cycle_and_path_on_history := @Z6.small_cluster_seeded_cycle_and_path_on_history
    have h_scale_window_comparisons_on_history := @Z6.scale_window_comparisons_on_history
    have h_joining_pair_moments_and_power_tails_on_history_v2 := @Z6.joining_pair_moments_and_power_tails_on_history_v2
    have h_cluster_graph_truncation_bounds_on_history := @Z6.cluster_graph_truncation_bounds_on_history
    have h_odd_first_path_subpath_bound_on_history := @Z6.odd_first_path_subpath_bound_on_history
    have h_two_frequency_marked_cycle_profile_on_history := @Z6.two_frequency_marked_cycle_profile_on_history
    have h_uniform_pivotal_tail_bounds := @Z6.uniform_pivotal_tail_bounds
    have h_small_seed_intensity_and_likelihood := @Z6.small_seed_intensity_and_likelihood
    have h_entry_correlation_length_dominates_interaction_range := @Z6.entry_correlation_length_dominates_interaction_range
    have h_entry_early_analytic_estimates := @Z6.entry_early_analytic_estimates
    have h_entry_large_contact_hilbert_schmidt_from_coarse_history := @Z6.entry_large_contact_hilbert_schmidt_from_coarse_history
    have h_entry_early_triple_weighted_and_positive_pair_contacts := @Z6.entry_early_triple_weighted_and_positive_pair_contacts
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
    have h_three_mark_product_profile := @Z6.three_mark_product_profile_of_inputs_v2
        (@h_three_mark_normalized_evolution_bound) (@h_marked_kernel_displacement_second_moment)
        (@h_scalar_fourier_profile_comparison) (@h_unmarked_cycle_attachment_profiles)
        (@h_stopped_scale_window) (@h_stopped_normalized_volume_moments)
    have h_volume_marked_profiles_on_initial_history := @Z6.volume_marked_profiles_on_initial_history_of_inputs_v2
        (@h_volume_marked_two_point_ratio_flow) (@h_twice_volume_marked_ratio_flow)
        (@h_three_mark_normalized_evolution_bound) (@h_marked_kernel_displacement_second_moment)
        (@h_scalar_profile_on_initial_history) (@h_polynomial_attachment_on_initial_history)
        (@h_volume_marked_evolution_error_bound) (@h_marked_kernel_ratio_profile)
        (@h_twice_volume_marked_ratio_profile) (@h_three_mark_product_profile)
    have h_cycle_profiles_on_initial_history := @Z6.cycle_profiles_on_initial_history_of_inputs
        (@h_scalar_profile_on_initial_history) (@h_polynomial_attachment_on_initial_history)
        (@h_volume_marked_profiles_on_initial_history) (@h_square_profile_on_initial_history)
    have h_entry_logarithmic_history_scale_comparisons := @Z6.entry_logarithmic_history_scale_comparisons_of_inputs
        (@h_entry_coarse_early_regime)
    have h_entry_coarse_inputs_for_early_analytic_estimates := @Z6.entry_coarse_inputs_for_early_analytic_estimates_of_inputs
        (@h_entry_coarse_early_regime) (@h_entry_logarithmic_history_scale_comparisons)
        (@h_entry_positive_tree_contractions) (@h_entry_stopped_dyadic_history_and_kernel_bounds)
        (@h_lambda_flow) (@h_entry_coarse_stopped_intensity_range)
    have h_entry_early_finite_marked_profiles := @Z6.entry_early_finite_marked_profiles_of_inputs
        (@h_cycle_profiles_on_initial_history) (@h_entry_coarse_early_regime)
        (@h_entry_early_alternating_operator) (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_pivotal_pointwise_inequalities)
    have h_finite_decorated_cycle_catalogue_bounds_on_history_v2 := @Z6.finite_decorated_cycle_catalogue_bounds_on_history_v2_of_inputs_v2
        (@h_alternating_marked_trace_profiles_on_history_v2)
        (@h_alternating_volume_block_hilbert_schmidt_on_history)
        (@h_individual_open_path_laws_on_history)
        (@h_alternating_cycle_local_path_test_bound_on_history)
        (@h_alternating_cycle_separated_path_intersection_on_history)
        (@h_odd_first_path_shared_boundary_bound_on_history)
        (@h_small_cluster_seeded_cycle_and_path_on_history) (@h_scale_window_comparisons_on_history)
        (@h_joining_pair_moments_and_power_tails_on_history_v2)
        (@h_cluster_graph_truncation_bounds_on_history) (@h_odd_first_path_subpath_bound_on_history)
    have h_fixed_rank_scalar_cycle_laws_on_history_v3 := @Z6.fixed_rank_scalar_cycle_laws_on_history_v3_of_inputs
        (@h_finite_decorated_cycle_catalogue_bounds_on_history_v2)
        (@h_alternating_marked_trace_profiles_on_history_v2)
    have h_fixed_rank_spatial_cycle_laws_on_history_v3 := @Z6.fixed_rank_spatial_cycle_laws_on_history_v3_of_inputs
        (@h_finite_decorated_cycle_catalogue_bounds_on_history_v2)
        (@h_two_frequency_marked_cycle_profile_on_history)
    have h_coarse_history_normalized_hierarchy_integration_v2 := @Z6.coarse_history_normalized_hierarchy_integration_v2_of_inputs
        (@h_fixed_rank_scalar_cycle_laws_on_history_v3)
        (@h_fixed_rank_spatial_cycle_laws_on_history_v3)
    have h_coarse_history_cycle_and_path_error_bounds_v2 := @Z6.coarse_history_cycle_and_path_error_bounds_v2_of_inputs
        (@h_finite_decorated_cycle_catalogue_bounds_on_history_v2)
        (@h_fixed_rank_scalar_cycle_laws_on_history_v3)
        (@h_fixed_rank_spatial_cycle_laws_on_history_v3)
    have h_coarse_history_calibration_parameter_choice_v3 := @Z6.coarse_history_calibration_parameter_choice_v3_of_inputs
        (@h_coarse_history_normalized_hierarchy_integration_v2)
        (@h_coarse_history_cycle_and_path_error_bounds_v2)
    have h_loss_calibration_on_coarse_history_v2 := @Z6.loss_calibration_on_coarse_history_v2_of_inputs
        (@h_coarse_history_calibration_parameter_choice_v3)
    have h_entry_early_pivotal_and_small_seed_estimates := @Z6.entry_early_pivotal_and_small_seed_estimates_of_inputs
        (@h_uniform_pivotal_tail_bounds) (@h_small_seed_intensity_and_likelihood)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_coarse_stopped_intensity_range)
    @Z6.entry_apply_coarse_history_calibration_of_inputs_v6
        (@h_loss_calibration_on_coarse_history_v2) (@h_entry_coarse_early_regime)
        (@h_entry_correlation_length_dominates_interaction_range)
        (@h_entry_early_alternating_operator) (@h_entry_early_analytic_estimates)
        (@h_entry_large_contact_hilbert_schmidt_from_coarse_history)
        (@h_entry_early_finite_marked_profiles) (@h_entry_early_pivotal_and_small_seed_estimates)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_triple_weighted_and_positive_pair_contacts)
        (@h_coarse_history_normalized_hierarchy_integration_v2)
        (@h_coarse_history_cycle_and_path_error_bounds_v2)

end Z6
