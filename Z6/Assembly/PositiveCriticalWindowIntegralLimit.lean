module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Assembly.AugmentedProvisionalBoundsAtAllSubcriticalTimes
import Z6.Assembly.BoundedMarksBoundaryPairing
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.EntryApplyCoarseHistoryCalibration
import Z6.Assembly.EntryCenteredForcingIsNegligible
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseScalarReciprocalAndAttachmentProfiles
import Z6.Assembly.EntryCoarseSquareStopCloses
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryCorrelationLengthDominatesInteractionRange
import Z6.Assembly.EntryEarlyAnalyticEstimates
import Z6.Assembly.EntryEarlyRowsBoundaryAndMixedReturn
import Z6.Assembly.EntryHistoryInChoiceOrderOfInputs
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
import Z6.Assembly.EntryStrictVarianceBoundedMomentsAndQuantitativeProfiles
import Z6.Assembly.ExactForcingIdentities
import Z6.Assembly.FixedRangeOperatorProfileLimit
import Z6.Assembly.FutureVolumePairMomentUpper
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.MarkedTransformMergerEquation
import Z6.Assembly.NormalizedVolumeMomentEvolution
import Z6.Assembly.PolynomialAttachmentOnInitialHistory
import Z6.Assembly.PrimitiveBoundaryMassEstimates
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.ScalarProfileOnInitialHistory
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Assembly.SquareProfileOnInitialHistory
import Z6.Assembly.StoppedCrudeVolumeMomentInduction
import Z6.Assembly.StoppedFutureVolumeMarks
import Z6.Assembly.StoppedLowNormalizedVolumeMoments
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedPairVolumeMomentBounds
import Z6.Assembly.StoppedRefinedPairVolumeMomentBound
import Z6.Assembly.StoppedScalarRatios
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.StoppedSingleFutureVolumeMarkEvolution
import Z6.Assembly.ThreeAmplitudeIntensityAsymptotics
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TwiceVolumeMarkedRatioFlow
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.UFlow
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VFlow
import Z6.Assembly.VolumeBiasedClusterLawTendsToScaledIseOfInputs
import Z6.Assembly.VolumeMarkedEvolutionErrorBound
import Z6.Assembly.VolumeMarkedTwoPointRatioFlow
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Proofs.BiasedClusterSubsequentialLawsUniqueWithGaussianSquareMass
import Z6.Proofs.BoundedCovariantMergerFactorizationV2
import Z6.Proofs.ContinuationEntryHistoryAndStrictStartV2
import Z6.Proofs.CriticalWindowTestEqVolumeUnbiasedIntegralAlt
import Z6.Proofs.CycleProfilesOnInitialHistory
import Z6.Proofs.EntryCalibratedScalarForcingsV2
import Z6.Proofs.EntryCalibratedScalarSlopes
import Z6.Proofs.EntryCoarseAlternatingHilbertSchmidtIntegral
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEarlyRegimeV2
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseInputsForEarlyAnalyticEstimates
import Z6.Proofs.EntryEarlyAlternatingOperator
import Z6.Proofs.EntryEarlyFiniteMarkedProfiles
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates
import Z6.Proofs.EntryHistorySigmaFourthMoment
import Z6.Proofs.EntryLogarithmicHistoryScaleComparisons
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryOperatorCommonBoundaryMass
import Z6.Proofs.EntryOperatorProfilesAndCoarseLookbacks
import Z6.Proofs.EntryProvisionalBoundsStartStrictly
import Z6.Proofs.EntryQuarterWindowPositiveLossBoundsV2
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.EventualCrudeVolumeMomentBoundsV2
import Z6.Proofs.EventualDampedVolumeMomentFixedL
import Z6.Proofs.EventualLowVolumeMomentsAndPairBoundsV2
import Z6.Proofs.EventuallyBoundedVolumeBiasedMoments
import Z6.Proofs.FutureSeedMomentRemainderPairs
import Z6.Proofs.FutureSeedVolumeMomentBound
import Z6.Proofs.InternalTreeEdgesEquivPartitionSubtrees
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.MarkedTransformFactorizedEquationV2
import Z6.Proofs.MarkedTransformTreeLimitAndVolumeMoments
import Z6.Proofs.MarkedTransformTreeLimitByPendantInductionV2
import Z6.Proofs.OccupationContinuationAndOperatorLimitV2
import Z6.Proofs.PendantRemovedMarkedTransformEquation
import Z6.Proofs.PolynomialCovariantMergerFactorization
import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputs
import Z6.Proofs.PositiveCriticalWindowIntegralLimit
import Z6.Proofs.PositiveWindowSusceptibilityVolumeAndLengthScalingsV2
import Z6.Proofs.SmallSeedIntensityAndLikelihoodAlt
import Z6.Proofs.ThreeMarkPendantQuotientTendsToOneV3
import Z6.Proofs.ThreeMarkProductProfileV2
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZero
import Z6.Proofs.UniformPivotalTailBoundsAlt
import Z6.Proofs.VolumeBiasedClusterLawsAndMeansTight
import Z6.Proofs.VolumeBiasedMomentsTendToOddDoubleFactorial
import Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryV2
import Z6.Proofs.WeakSubsequentialLimitsOfBiasedClustersHaveTreeMoments
import Z6.Proofs.ZeroFrequencyTransformsBoundedByDampedRecursionV2

/-! # `positive_critical_window_integral_limit` -/

public section

namespace Z6

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

theorem positive_critical_window_integral_limit :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ((fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
      ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
      ∀ (b : ℕ → ℝ≥0) (w : ℝ), 0 < w → (∀ n, b n ≤ βc) →
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) →
      ∀ s > (0 : ℝ), ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let η : ℝ → ℝ := fun x => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        let densityTest := fun u : ℝ =>
          Real.exp (-(w * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) *
            ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P
        IntegrableOn densityTest (Set.Ioi s) ∧
        Tendsto (fun n : ℕ => (η n)⁻¹ *
          ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
            (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
            ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)) := by
  exact
    have h_entry_apply_coarse_history_calibration := @Z6.entry_apply_coarse_history_calibration
    have h_entry_centered_forcing_is_negligible := @Z6.entry_centered_forcing_is_negligible
    have h_exact_forcing_identities := @Z6.exact_forcing_identities
    have h_entry_marked_two_point_tree_bounds := @Z6.entry_marked_two_point_tree_bounds
    have h_entry_coarse_stopped_intensity_range := @Z6.entry_coarse_stopped_intensity_range
    have h_entry_coarse_square_stop_closes := @Z6.entry_coarse_square_stop_closes
    have h_entry_stopped_dyadic_history_and_kernel_bounds := @Z6.entry_stopped_dyadic_history_and_kernel_bounds
    have h_entry_coarse_bootstrap_setup := @Z6.entry_coarse_bootstrap_setup
    have h_entry_stopped_drift_decay_and_stop_improvement := @Z6.entry_stopped_drift_decay_and_stop_improvement
    have h_entry_stopped_variance_bounds_before_and_after_transient := @Z6.entry_stopped_variance_bounds_before_and_after_transient
    have h_entry_stopped_volume_and_spatial_moments := @Z6.entry_stopped_volume_and_spatial_moments
    have h_entry_stopped_fourier_envelope_from_logistic := @Z6.entry_stopped_fourier_envelope_from_logistic
    have h_v_flow := @Z6.v_flow
    have h_u_flow := @Z6.u_flow
    have h_lambda_flow := @Z6.lambda_flow
    have h_entry_strict_variance_bounded_moments_and_quantitative_profiles := @Z6.entry_strict_variance_bounded_moments_and_quantitative_profiles
    have h_contact_operator_boundary_form := @Z6.contact_operator_boundary_form
    have h_entry_positive_scale_decomposition := @Z6.entry_positive_scale_decomposition
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral
    have h_entry_coarse_scalar_reciprocal_and_attachment_profiles := @Z6.entry_coarse_scalar_reciprocal_and_attachment_profiles
    have h_entry_restored_alternating_kernel_comparison := @Z6.entry_restored_alternating_kernel_comparison
    have h_entry_walk_heat_kernel := @Z6.entry_walk_heat_kernel
    have h_entry_stopped_forcing_before_variance_transient := @Z6.entry_stopped_forcing_before_variance_transient
    have h_entry_initial_walk_comparison := @Z6.entry_initial_walk_comparison
    have h_entry_positive_tree_contractions := @Z6.entry_positive_tree_contractions
    have h_uniform_pivotal_tail_bounds := @Z6.uniform_pivotal_tail_bounds
    have h_small_seed_intensity_and_likelihood := @Z6.small_seed_intensity_and_likelihood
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
    have h_entry_pivotal_pointwise_inequalities := @Z6.entry_pivotal_pointwise_inequalities
    have h_entry_correlation_length_dominates_interaction_range := @Z6.entry_correlation_length_dominates_interaction_range
    have h_entry_early_analytic_estimates := @Z6.entry_early_analytic_estimates
    have h_entry_large_contact_hilbert_schmidt_from_coarse_history := @Z6.entry_large_contact_hilbert_schmidt_from_coarse_history
    have h_entry_early_rows_boundary_and_mixed_return := @Z6.entry_early_rows_boundary_and_mixed_return
    have h_three_amplitude_intensity_asymptotics := @Z6.three_amplitude_intensity_asymptotics
    have h_augmented_provisional_bounds_at_all_subcritical_times := @Z6.augmented_provisional_bounds_at_all_subcritical_times
    have h_stopped_reciprocal_coupling := @Z6.stopped_reciprocal_coupling
    have h_stopped_scalar_ratios := @Z6.stopped_scalar_ratios
    have h_fixed_range_operator_profile_limit := @Z6.fixed_range_operator_profile_limit
    have h_bounded_marks_boundary_pairing := @Z6.bounded_marks_boundary_pairing
    have h_primitive_boundary_mass_estimates := @Z6.primitive_boundary_mass_estimates
    have h_sigma_transform_eq_rayleigh := @Z6.sigma_transform_eq_rayleigh
    have h_contactOperator_self_adjoint := @Z6.contactOperator_self_adjoint
    have h_stopped_future_volume_marks := @Z6.stopped_future_volume_marks
    have h_future_volume_pair_moment_upper := @Z6.future_volume_pair_moment_upper
    have h_future_seed_volume_moment_bound := @Z6.future_seed_volume_moment_bound
    have h_future_seed_moment_remainder_pairs := @Z6.future_seed_moment_remainder_pairs
    have h_stopped_growth_lower_bound := @Z6.stopped_growth_lower_bound
    have h_stopped_crude_volume_moment_induction := @Z6.stopped_crude_volume_moment_induction
    have h_stopped_pair_volume_moment_bounds := @Z6.stopped_pair_volume_moment_bounds
    have h_stopped_low_normalized_volume_moments := @Z6.stopped_low_normalized_volume_moments
    have h_normalized_volume_moment_evolution := @Z6.normalized_volume_moment_evolution
    have h_stopped_single_future_volume_mark_evolution := @Z6.stopped_single_future_volume_mark_evolution
    have h_stopped_refined_pair_volume_moment_bound := @Z6.stopped_refined_pair_volume_moment_bound
    have h_marked_transform_merger_equation := @Z6.marked_transform_merger_equation
    have h_internal_tree_edges_equiv_partition_subtrees := @Z6.internal_tree_edges_equiv_partition_subtrees
    have h_critical_window_test_eq_volume_unbiased_integral := @Z6.critical_window_test_eq_volume_unbiased_integral
    have h_entry_calibrated_scalar_forcings := @Z6.entry_calibrated_scalar_forcings_of_inputs_v2
        (@h_entry_apply_coarse_history_calibration) (@h_entry_centered_forcing_is_negligible)
        (@h_exact_forcing_identities)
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
    have h_entry_calibrated_scalar_slopes := @Z6.entry_calibrated_scalar_slopes_of_inputs
        (@h_entry_calibrated_scalar_forcings) (@h_v_flow) (@h_u_flow) (@h_lambda_flow)
        (@h_entry_coarse_early_regime)
    have h_entry_quarter_window_positive_loss_bounds := @Z6.entry_quarter_window_positive_loss_bounds_of_inputs_v2
        (@h_entry_apply_coarse_history_calibration)
    have h_entry_provisional_bounds_start_strictly := @Z6.entry_provisional_bounds_start_strictly_of_inputs
        (@h_entry_calibrated_scalar_slopes)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles)
    have h_entry_history_sigma_fourth_moment := @Z6.entry_history_sigma_fourth_moment_of_inputs
        (@h_entry_calibrated_scalar_slopes) (@h_entry_quarter_window_positive_loss_bounds)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles)
        (@h_entry_provisional_bounds_start_strictly)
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
    have h_entry_logarithmic_history_scale_comparisons := @Z6.entry_logarithmic_history_scale_comparisons_of_inputs
        (@h_entry_coarse_early_regime)
    have h_entry_coarse_inputs_for_early_analytic_estimates := @Z6.entry_coarse_inputs_for_early_analytic_estimates_of_inputs
        (@h_entry_coarse_early_regime) (@h_entry_logarithmic_history_scale_comparisons)
        (@h_entry_positive_tree_contractions) (@h_entry_stopped_dyadic_history_and_kernel_bounds)
        (@h_lambda_flow) (@h_entry_coarse_stopped_intensity_range)
    have h_entry_early_pivotal_and_small_seed_estimates := @Z6.entry_early_pivotal_and_small_seed_estimates_of_inputs
        (@h_uniform_pivotal_tail_bounds) (@h_small_seed_intensity_and_likelihood)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_coarse_stopped_intensity_range)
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
    have h_entry_early_finite_marked_profiles := @Z6.entry_early_finite_marked_profiles_of_inputs
        (@h_cycle_profiles_on_initial_history) (@h_entry_coarse_early_regime)
        (@h_entry_early_alternating_operator) (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_pivotal_pointwise_inequalities)
    have h_entry_coarse_early_regime_v2 := @Z6.entry_coarse_early_regime_v2_of_inputs
        (@h_entry_stopped_drift_decay_and_stop_improvement)
        (@h_entry_stopped_variance_bounds_before_and_after_transient)
        (@h_entry_stopped_volume_and_spatial_moments)
        (@h_entry_stopped_fourier_envelope_from_logistic) (@h_entry_coarse_square_stop_closes)
        (@h_entry_coarse_energy_and_smoothed_weak_norm)
    have h_entry_history_in_choice_order := @Z6.entry_history_in_choice_order_of_inputs
        (@h_entry_history_sigma_fourth_moment) (@h_entry_coarse_stopped_intensity_range)
        (@h_entry_correlation_length_dominates_interaction_range) (@h_entry_coarse_early_regime_v2)
        (@h_entry_early_analytic_estimates) (@h_entry_early_alternating_operator)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_pivotal_and_small_seed_estimates) (@h_entry_early_finite_marked_profiles)
        (@h_entry_large_contact_hilbert_schmidt_from_coarse_history)
        (@h_entry_apply_coarse_history_calibration) (@h_entry_early_rows_boundary_and_mixed_return)
    have h_continuation_entry_history_and_strict_start := @Z6.continuation_entry_history_and_strict_start_of_inputs_v2
        (@h_entry_history_sigma_fourth_moment) (@h_entry_coarse_stopped_intensity_range)
        (@h_entry_correlation_length_dominates_interaction_range) (@h_entry_coarse_early_regime)
        (@h_entry_early_analytic_estimates) (@h_entry_early_alternating_operator)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_pivotal_and_small_seed_estimates) (@h_entry_early_finite_marked_profiles)
        (@h_entry_large_contact_hilbert_schmidt_from_coarse_history)
        (@h_entry_apply_coarse_history_calibration) (@h_entry_early_rows_boundary_and_mixed_return)
        (@h_entry_history_in_choice_order)
    have h_positive_window_susceptibility_volume_and_length_scalings := @Z6.positive_window_susceptibility_volume_and_length_scalings_of_inputs_v2
        (@h_three_amplitude_intensity_asymptotics)
    have h_occupation_continuation_and_operator_limit := @Z6.occupation_continuation_and_operator_limit_of_inputs_v2
        (@h_augmented_provisional_bounds_at_all_subcritical_times) (@h_stopped_reciprocal_coupling)
        (@h_stopped_scalar_ratios) (@h_fixed_range_operator_profile_limit)
        (@h_continuation_entry_history_and_strict_start)
    have h_bounded_covariant_merger_factorization := @Z6.bounded_covariant_merger_factorization_of_inputs_v2
        (@h_occupation_continuation_and_operator_limit) (@h_bounded_marks_boundary_pairing)
        (@h_primitive_boundary_mass_estimates) (@h_scalar_fourier_profile_comparison)
        (@h_sigma_transform_eq_rayleigh) (@h_contactOperator_self_adjoint)
    have h_eventual_crude_volume_moment_bounds := @Z6.eventual_crude_volume_moment_bounds_of_inputs_v2
        (@h_stopped_future_volume_marks) (@h_future_volume_pair_moment_upper)
        (@h_future_seed_volume_moment_bound) (@h_future_seed_moment_remainder_pairs)
        (@h_stopped_growth_lower_bound) (@h_stopped_crude_volume_moment_induction)
        (@h_occupation_continuation_and_operator_limit) (@h_stopped_pair_volume_moment_bounds)
    have h_eventual_low_volume_moments_and_pair_bounds := @Z6.eventual_low_volume_moments_and_pair_bounds_of_inputs_v2
        (@h_eventual_crude_volume_moment_bounds) (@h_stopped_low_normalized_volume_moments)
        (@h_normalized_volume_moment_evolution) (@h_stopped_single_future_volume_mark_evolution)
        (@h_stopped_refined_pair_volume_moment_bound)
        (@h_occupation_continuation_and_operator_limit)
    have h_eventual_damped_volume_moment_induction := @Z6.eventual_damped_volume_moment_induction_of_inputs
        (@h_eventual_low_volume_moments_and_pair_bounds)
        (@h_occupation_continuation_and_operator_limit)
    have h_eventually_bounded_volume_biased_moments := @Z6.eventually_bounded_volume_biased_moments_of_inputs
        (@h_eventual_damped_volume_moment_induction)
    have h_polynomial_merger_forms_uniformly_truncatable := @Z6.polynomial_merger_forms_uniformly_truncatable_of_inputs_v2
        (@h_occupation_continuation_and_operator_limit)
        (@h_eventually_bounded_volume_biased_moments)
    have h_polynomial_covariant_merger_factorization := @Z6.polynomial_covariant_merger_factorization_of_inputs
        (@h_bounded_covariant_merger_factorization)
        (@h_polynomial_merger_forms_uniformly_truncatable)
    have h_marked_transform_factorized_equation := @Z6.marked_transform_factorized_equation_of_inputs_v2
        (@h_marked_transform_merger_equation) (@h_polynomial_covariant_merger_factorization)
        (@h_scalar_fourier_profile_comparison) (@h_occupation_continuation_and_operator_limit)
        (@h_eventually_bounded_volume_biased_moments)
    have h_pendant_removed_marked_transform_equation := @Z6.pendant_removed_marked_transform_equation_of_inputs
        (@h_marked_transform_factorized_equation)
    have h_zero_frequency_transforms_bounded_by_damped_recursion := @Z6.zero_frequency_transforms_bounded_by_damped_recursion_of_inputs_v2
        (@h_marked_transform_factorized_equation) (@h_occupation_continuation_and_operator_limit)
    have h_three_mark_spatial_tail_and_uniform_continuity_at_zero := @Z6.three_mark_spatial_tail_and_uniform_continuity_at_zero_of_inputs
        (@h_zero_frequency_transforms_bounded_by_damped_recursion)
    have h_three_mark_pendant_quotient_tends_to_one := @Z6.three_mark_pendant_quotient_tends_to_one_of_inputs_v3
        (@h_pendant_removed_marked_transform_equation)
        (@h_occupation_continuation_and_operator_limit)
        (@h_three_mark_spatial_tail_and_uniform_continuity_at_zero)
    have h_marked_transform_tree_limit_by_pendant_induction := @Z6.marked_transform_tree_limit_by_pendant_induction_of_inputs_v2
        (@h_pendant_removed_marked_transform_equation) (@h_three_mark_pendant_quotient_tends_to_one)
        (@h_internal_tree_edges_equiv_partition_subtrees)
        (@h_zero_frequency_transforms_bounded_by_damped_recursion)
        (@h_occupation_continuation_and_operator_limit)
    have h_volume_biased_moments_tend_to_odd_double_factorial := @Z6.volume_biased_moments_tend_to_odd_double_factorial_of_inputs
        (@h_marked_transform_tree_limit_by_pendant_induction)
    have h_marked_transform_tree_limit_and_volume_moments := @Z6.marked_transform_tree_limit_and_volume_moments_of_inputs
        (@h_three_mark_pendant_quotient_tends_to_one)
        (@h_marked_transform_tree_limit_by_pendant_induction)
        (@h_volume_biased_moments_tend_to_odd_double_factorial)
    have h_volume_biased_cluster_laws_and_means_tight := @Z6.volume_biased_cluster_laws_and_means_tight_of_inputs
        (@h_marked_transform_tree_limit_and_volume_moments)
    have h_weak_subsequential_limits_of_biased_clusters_have_tree_moments := @Z6.weak_subsequential_limits_of_biased_clusters_have_tree_moments_of_inputs
        (@h_volume_biased_cluster_laws_and_means_tight)
        (@h_marked_transform_tree_limit_and_volume_moments)
    have h_biased_cluster_subsequential_laws_unique_with_gaussian_square_mass := @Z6.biased_cluster_subsequential_laws_unique_with_gaussian_square_mass_of_inputs
        (@h_weak_subsequential_limits_of_biased_clusters_have_tree_moments)
    have h_volume_biased_cluster_law_tends_to_scaled_ise := @Z6.volume_biased_cluster_law_tends_to_scaled_ise_of_inputs
        (@h_weak_subsequential_limits_of_biased_clusters_have_tree_moments)
        (@h_biased_cluster_subsequential_laws_unique_with_gaussian_square_mass)
    @Z6.positive_critical_window_integral_limit_of_inputs
        (@h_positive_window_susceptibility_volume_and_length_scalings)
        (@h_critical_window_test_eq_volume_unbiased_integral)
        (@h_volume_biased_cluster_law_tends_to_scaled_ise)

end Z6
