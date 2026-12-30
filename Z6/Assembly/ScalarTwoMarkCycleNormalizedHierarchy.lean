module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Foundations.FlowVariables
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Assembly.EndpointAndFourierEnergyFeedback
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseScalarReciprocalAndAttachmentProfiles
import Z6.Assembly.EntryCoarseSquareStopCloses
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryEarlyAnalyticEstimates
import Z6.Assembly.EntryInitialWalkComparison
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
import Z6.Assembly.EntryStrictVarianceBoundedMomentsAndQuantitativeProfilesOfInputs
import Z6.Assembly.EvenKernelFourVertexTest
import Z6.Assembly.FixedRankCrudeCycleBound
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MarkContractionAtThreeFifths
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MarkedCycleExactMergerExpansion
import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
import Z6.Assembly.MarkedEnergyMultiplierFlow
import Z6.Assembly.MarkedFourierEnvelopeOfContraction
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.NormalizedAttachmentPairRowTail
import Z6.Assembly.PairFirstDeletionMeanIdentity
import Z6.Assembly.PolynomialAttachmentOnInitialHistory
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.ScalarProfileOnInitialHistory
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.SecondDeletionCappedByFirstDeletion
import Z6.Assembly.SeparatedTripleDampedTransport
import Z6.Assembly.SquareProfileOnInitialHistory
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TripleContactExponentGainsOfInputs
import Z6.Assembly.TwiceVolumeMarkedRatioFlow
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.TwoPointFourierEnergyFeedback
import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
import Z6.Assembly.TwoSeededCycleSwitching
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VolumeMarkedEvolutionErrorBound
import Z6.Assembly.VolumeMarkedTwoPointRatioFlow
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Proofs.CycleGeneratorChordBound
import Z6.Proofs.CycleGeneratorRootResidualBound
import Z6.Proofs.CycleProfilesOnInitialHistory
import Z6.Proofs.EntryCoarseAlternatingHilbertSchmidtIntegral
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEarlyRegimeV2
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseInputsForEarlyAnalyticEstimates
import Z6.Proofs.EntryEarlyAlternatingOperator
import Z6.Proofs.EntryEarlyFiniteMarkedProfiles
import Z6.Proofs.EntryLogarithmicHistoryScaleComparisons
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryOperatorCommonBoundaryMass
import Z6.Proofs.EntryOperatorProfilesAndCoarseLookbacks
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.FirstAttachmentPairContactError
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Proofs.LargeAttachmentRowEventBoundsAlt
import Z6.Proofs.MarkedAndTwoPointFourierEnvelopes
import Z6.Proofs.MarkedCycleGeneratorWithRemainderV2
import Z6.Proofs.MarkedEnergyCenteredForcingV4
import Z6.Proofs.MarkedEnergyDirectForcingV2
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.PairNormalizedContactMomentAlt
import Z6.Proofs.PairWeightedAttachmentContactBound
import Z6.Proofs.ScalarTwoMarkCycleNormalizedHierarchy
import Z6.Proofs.SecondAttachmentPairContactError
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs
import Z6.Proofs.ThreeMarkProductProfileV2
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryV2

/-! # `scalar_two_mark_cycle_normalized_hierarchy` -/

public section

namespace Z6

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

/-- The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. The exponent is chosen before `M`, `τe₀` and the later constants, so it does not
depend on them. -/
theorem scalar_two_mark_cycle_normalized_hierarchy (r : ℕ) [NeZero r] (hr : 2 ≤ r) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let e₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b' => c₂ b' r i) b + ((r : ℝ) - 1) * c₂ b r i -
            (((i.val : ℝ) + 1) * c₂ b (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * c₂ b (r + 1) i.castSucc)
        |θ r| ≤ C * lam ∧
        (∀ i : Fin r, i ≠ 0 →
          DifferentiableAt ℝ (fun b => c₂ b r i) (β : ℝ) ∧ |e₂ β r i| ≤ C * lam ^ c) ∧
        ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1) := by
  exact
    have h_two_point_fourier_envelope_of_contraction := @Z6.two_point_fourier_envelope_of_contraction
    have h_marked_fourier_envelope_of_contraction := @Z6.marked_fourier_envelope_of_contraction
    have h_mark_contraction_at_three_fifths := @Z6.mark_contraction_at_three_fifths
    have h_even_kernel_four_vertex_test := @Z6.even_kernel_four_vertex_test
    have h_two_point_fourier_energy_feedback := @Z6.two_point_fourier_energy_feedback
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_scale_exponent_lower_bound := @Z6.scale_exponent_lower_bound
    have h_marked_row_crude_square_bound := @Z6.marked_row_crude_square_bound
    have h_marked_energy_multiplier_flow := @Z6.marked_energy_multiplier_flow
    have h_endpoint_and_fourier_energy_feedback := @Z6.endpoint_and_fourier_energy_feedback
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
    have h_entry_early_analytic_estimates := @Z6.entry_early_analytic_estimates
    have h_separated_triple_damped_transport := @Z6.separated_triple_damped_transport
    have h_pair_normalized_contact_moment := @Z6.pair_normalized_contact_moment
    have h_large_attachment_row_event_bounds := @Z6.large_attachment_row_event_bounds
    have h_normalized_attachment_pair_row_tail := @Z6.normalized_attachment_pair_row_tail
    have h_joining_pair_moments_and_power_tails := @Z6.joining_pair_moments_and_power_tails
    have h_attachment_row_marginal_and_loss_bounds := @Z6.attachment_row_marginal_and_loss_bounds
    have h_pair_first_deletion_mean_identity := @Z6.pair_first_deletion_mean_identity
    have h_second_deletion_capped_by_first_deletion := @Z6.second_deletion_capped_by_first_deletion
    have h_marked_attachment_means := @Z6.marked_attachment_means
    have h_two_seeded_cycle_switching := @Z6.two_seeded_cycle_switching
    have h_marked_cycle_exact_merger_expansion := @Z6.marked_cycle_exact_merger_expansion
    have h_fixed_rank_crude_cycle_bound := @Z6.fixed_rank_crude_cycle_bound
    have h_marked_and_two_point_fourier_envelopes := @Z6.marked_and_two_point_fourier_envelopes_of_inputs
        (@h_two_point_fourier_envelope_of_contraction) (@h_marked_fourier_envelope_of_contraction)
        (@h_mark_contraction_at_three_fifths)
    have h_marked_energy_cutoff_reduction := @Z6.marked_energy_cutoff_reduction_of_inputs
        (@h_marked_and_two_point_fourier_envelopes)
    have h_marked_energy_centered_forcing := @Z6.marked_energy_centered_forcing_of_inputs_v4
        (@h_even_kernel_four_vertex_test) (@h_two_point_fourier_energy_feedback)
        (@h_stopped_scale_window) (@h_marked_energy_cutoff_reduction)
        (@h_scale_exponent_lower_bound)
    have h_marked_energy_forcing := @Z6.marked_energy_forcing_of_inputs_v2
        (@h_marked_row_crude_square_bound) (@h_two_point_fourier_energy_feedback)
        (@h_marked_energy_cutoff_reduction) (@h_scale_exponent_lower_bound)
    have h_stopped_marked_energy_barrier := @Z6.stopped_marked_energy_barrier_of_inputs
        (@h_marked_energy_multiplier_flow) (@h_marked_energy_cutoff_reduction)
        (@h_marked_energy_centered_forcing) (@h_marked_energy_forcing)
    have h_stopped_late_fourier_bounds := @Z6.stopped_late_fourier_bounds_of_inputs
        (@h_stopped_marked_energy_barrier) (@h_endpoint_and_fourier_energy_feedback)
    have h_stopped_marked_energy_and_late_fourier := @Z6.stopped_marked_energy_and_late_fourier_of_inputs
        (@h_stopped_marked_energy_barrier) (@h_stopped_late_fourier_bounds)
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
    have h_entry_strict_variance_bounded_moments_and_quantitative_profiles := @Z6.entry_strict_variance_bounded_moments_and_quantitative_profiles_of_inputs
        (@h_entry_coarse_early_regime) (@h_entry_early_alternating_operator)
        (@h_entry_early_analytic_estimates) (@h_entry_early_finite_marked_profiles)
    have h_entry_coarse_early_regime_v2 := @Z6.entry_coarse_early_regime_v2_of_inputs
        (@h_entry_stopped_drift_decay_and_stop_improvement)
        (@h_entry_stopped_variance_bounds_before_and_after_transient)
        (@h_entry_stopped_volume_and_spatial_moments)
        (@h_entry_stopped_fourier_envelope_from_logistic) (@h_entry_coarse_square_stop_closes)
        (@h_entry_coarse_energy_and_smoothed_weak_norm)
    have h_triple_contact_exponent_gains := @Z6.triple_contact_exponent_gains_of_inputs
        (@h_separated_triple_damped_transport) (@h_stopped_marked_energy_and_late_fourier)
        (@h_entry_coarse_early_regime_v2) (@h_entry_early_analytic_estimates)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles)
    have h_higher_triple_contact_pair_moment := @Z6.higher_triple_contact_pair_moment_of_inputs
        (@h_triple_contact_exponent_gains) (@h_pair_normalized_contact_moment)
        (@h_stopped_normalized_volume_moments)
    have h_triple_contact_pair_moments := @Z6.triple_contact_pair_moments_of_inputs
        (@h_triple_contact_exponent_gains) (@h_higher_triple_contact_pair_moment)
    have h_pair_weighted_attachment_contact_bound := @Z6.pair_weighted_attachment_contact_bound_of_inputs
        (@h_triple_contact_pair_moments) (@h_large_attachment_row_event_bounds)
        (@h_normalized_attachment_pair_row_tail) (@h_joining_pair_moments_and_power_tails)
        (@h_attachment_row_marginal_and_loss_bounds)
    have h_conditional_contact_row_second_moment := @Z6.conditional_contact_row_second_moment_of_inputs
        (@h_pair_weighted_attachment_contact_bound) (@h_attachment_row_marginal_and_loss_bounds)
    have h_first_attachment_pair_contact_error := @Z6.first_attachment_pair_contact_error_of_inputs
        (@h_conditional_contact_row_second_moment) (@h_pair_first_deletion_mean_identity)
        (@h_pair_weighted_attachment_contact_bound) (@h_attachment_row_marginal_and_loss_bounds)
    have h_second_attachment_pair_contact_error := @Z6.second_attachment_pair_contact_error_of_inputs
        (@h_conditional_contact_row_second_moment) (@h_second_deletion_capped_by_first_deletion)
        (@h_first_attachment_pair_contact_error) (@h_marked_attachment_means)
        (@h_stopped_scale_window) (@h_attachment_row_marginal_and_loss_bounds)
    have h_cycle_generator_root_residual_bound := @Z6.cycle_generator_root_residual_bound_of_inputs
        (@h_two_seeded_cycle_switching) (@h_joining_pair_moments_and_power_tails)
        (@h_first_attachment_pair_contact_error) (@h_second_attachment_pair_contact_error)
        (@h_attachment_row_marginal_and_loss_bounds)
    have h_cycle_generator_chord_bound := @Z6.cycle_generator_chord_bound_of_inputs
        (@h_two_seeded_cycle_switching) (@h_triple_contact_pair_moments)
        (@h_joining_pair_moments_and_power_tails)
    have h_marked_cycle_generator_with_remainder := @Z6.marked_cycle_generator_with_remainder_of_inputs_v2
        (@h_marked_cycle_exact_merger_expansion) (@h_cycle_generator_root_residual_bound)
        (@h_cycle_generator_chord_bound)
    @Z6.scalar_two_mark_cycle_normalized_hierarchy_of_inputs
        (@h_marked_cycle_generator_with_remainder) (@h_stopped_scale_window)
        (@h_fixed_rank_crude_cycle_bound) r _ hr Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay
        rowWindow rowPower rowWidth

end Z6
