module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
import Z6.Assembly.AlternatingMarkedTraceProfiles
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.BoxTruncation
import Z6.Assembly.CappedCycleExcludedEvenShapes
import Z6.Assembly.CompressedTwoFrequencyMarkedKernel
import Z6.Assembly.EndpointAndFourierEnergyFeedback
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseSquareStopCloses
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryEarlyAnalyticEstimates
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryStrictVarianceBoundedMomentsAndQuantitativeProfiles
import Z6.Assembly.EvenKernelFourVertexTest
import Z6.Assembly.FiniteDecoratedCycleCatalogueBounds
import Z6.Assembly.FinitePositiveRankHierarchy
import Z6.Assembly.FixedRankCrudeCycleBound
import Z6.Assembly.FixedRankScalarCycleLaws
import Z6.Assembly.FixedRankSpatialCycleCrudeBound
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.LeadingMarkedTraceWord
import Z6.Assembly.MarkContractionAtThreeFifths
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MarkedCycleExactMergerExpansion
import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
import Z6.Assembly.MarkedEnergyMultiplierFlow
import Z6.Assembly.MarkedFourierEnvelopeOfContraction
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.MarkedSameEndPairForcingBound
import Z6.Assembly.NormalizedAttachmentPairRowTail
import Z6.Assembly.PairFirstDeletionMeanIdentity
import Z6.Assembly.PhasedAttachmentDeletionLossBound
import Z6.Assembly.PhasedCycleHighDerivativeMomentBounds
import Z6.Assembly.PhasedCycleLaplacianBeta
import Z6.Assembly.PositiveTwoContactKernelAndBoundary
import Z6.Assembly.ScalarTwoMarkCycleNormalizedHierarchy
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.SecondDeletionCappedByFirstDeletion
import Z6.Assembly.SeparatedTripleDampedTransport
import Z6.Assembly.SpatialCycleNormalizedCurvatureEquationOfInputs
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TripleContactExponentGainsOfInputs
import Z6.Assembly.TwoFrequencyMarkedCycleProfileOfInputs
import Z6.Assembly.TwoPointFourierEnergyFeedback
import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
import Z6.Assembly.TwoSeededCycleSwitching
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VolumeMarkedFrequencyChange
import Z6.Assembly.WideBallOperatorProfile
import Z6.Assembly.WideBallOperatorTail
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.AlternatingVolumeBlockHilbertSchmidtAlt
import Z6.Proofs.CappedAlternatingTraceExteriorV2
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Proofs.CycleGeneratorChordBound
import Z6.Proofs.CycleGeneratorRootResidualBound
import Z6.Proofs.EntryCoarseEarlyRegimeV2
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAlt
import Z6.Proofs.FirstAttachmentPairContactError
import Z6.Proofs.FixedRankSpatialCycleDescent
import Z6.Proofs.FixedRankSpatialCycleLawsV2
import Z6.Proofs.GenuineCycleTopRankFourierProfileV2
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAlt
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Proofs.LargeAttachmentRowEventBoundsAlt
import Z6.Proofs.MarkedAndTwoPointFourierEnvelopes
import Z6.Proofs.MarkedCycleGeneratorWithRemainderV2
import Z6.Proofs.MarkedEnergyCenteredForcingV4
import Z6.Proofs.MarkedEnergyDirectForcingV2
import Z6.Proofs.PairNormalizedContactMomentAlt
import Z6.Proofs.PairWeightedAttachmentContactBound
import Z6.Proofs.PhasedCycleGeneratorRemainderOfInputs
import Z6.Proofs.PhasedCycleMergerEquationAndError
import Z6.Proofs.ScalarCycleHierarchyOnEntryHistoryV2
import Z6.Proofs.ScalarCycleTopRankValuesOfInputs
import Z6.Proofs.ScalarTwoMarkCycleDescent
import Z6.Proofs.SecondAttachmentPairContactError
import Z6.Proofs.ShiftedRunFrequencyTailsOfInputs
import Z6.Proofs.SpatialCycleHierarchyOnEntryHistoryV2
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.WideBallTraceWordExpansionOfInputs

/-! # `fixed_rank_spatial_cycle_laws` -/

public section

namespace Z6

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

/-- The spatial law combines genuine_cycle_top_rank_fourier_profile with
fixed_rank_spatial_cycle_descent. -/
theorem fixed_rank_spatial_cycle_laws (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ (r : ℕ) [NeZero r], 2 ≤ r → ∀ (R : ℕ) [NeZero R], max r 2700 ≤ R → Even R →
    ∃ c₁ : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c₁ ce) ∧
    ∃ c₂ > (0 : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    (∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ i : Fin r, i ≠ 0 →
          |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ C * flowLambda L β ^ (c₁ ce)) ∧
    (∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let ξ := corrLength L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        ∀ i : Fin R, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
          Integrable (fun p => profilePsi p ^ (R - i.val + 1) *
            profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
          ‖phasedCycleSum L β R i (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) -
              (profile R i.val w : ℂ)‖ ≤ C * lam ^ c₂) := by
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
    have h_positive_two_contact_kernel_and_boundary := @Z6.positive_two_contact_kernel_and_boundary
    have h_joining_pair_moments_and_power_tails := @Z6.joining_pair_moments_and_power_tails
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_attachment_row_marginal_and_loss_bounds := @Z6.attachment_row_marginal_and_loss_bounds
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral
    have h_wide_ball_operator_tail := @Z6.wide_ball_operator_tail
    have h_wide_ball_operator_profile := @Z6.wide_ball_operator_profile
    have h_compressed_two_frequency_marked_kernel := @Z6.compressed_two_frequency_marked_kernel
    have h_leading_marked_trace_word := @Z6.leading_marked_trace_word
    have h_volume_marked_frequency_change := @Z6.volume_marked_frequency_change
    have h_capped_cycle_excluded_even_shapes := @Z6.capped_cycle_excluded_even_shapes
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles
    have h_finite_decorated_cycle_catalogue_bounds := @Z6.finite_decorated_cycle_catalogue_bounds
    have h_entry_stopped_drift_decay_and_stop_improvement := @Z6.entry_stopped_drift_decay_and_stop_improvement
    have h_entry_stopped_variance_bounds_before_and_after_transient := @Z6.entry_stopped_variance_bounds_before_and_after_transient
    have h_entry_stopped_volume_and_spatial_moments := @Z6.entry_stopped_volume_and_spatial_moments
    have h_entry_stopped_fourier_envelope_from_logistic := @Z6.entry_stopped_fourier_envelope_from_logistic
    have h_separated_triple_damped_transport := @Z6.separated_triple_damped_transport
    have h_entry_early_analytic_estimates := @Z6.entry_early_analytic_estimates
    have h_entry_strict_variance_bounded_moments_and_quantitative_profiles := @Z6.entry_strict_variance_bounded_moments_and_quantitative_profiles
    have h_pair_normalized_contact_moment := @Z6.pair_normalized_contact_moment
    have h_large_attachment_row_event_bounds := @Z6.large_attachment_row_event_bounds
    have h_normalized_attachment_pair_row_tail := @Z6.normalized_attachment_pair_row_tail
    have h_pair_first_deletion_mean_identity := @Z6.pair_first_deletion_mean_identity
    have h_second_deletion_capped_by_first_deletion := @Z6.second_deletion_capped_by_first_deletion
    have h_marked_attachment_means := @Z6.marked_attachment_means
    have h_two_seeded_cycle_switching := @Z6.two_seeded_cycle_switching
    have h_marked_cycle_exact_merger_expansion := @Z6.marked_cycle_exact_merger_expansion
    have h_marked_same_end_pair_forcing_bound := @Z6.marked_same_end_pair_forcing_bound
    have h_box_truncation := @Z6.box_truncation
    have h_subcritical_uniform_integrability := @Z6.subcritical_uniform_integrability
    have h_phased_attachment_deletion_loss_bound := @Z6.phased_attachment_deletion_loss_bound
    have h_phased_cycle_high_derivative_moment_bounds := @Z6.phased_cycle_high_derivative_moment_bounds
    have h_phased_cycle_laplacian_beta := @Z6.phased_cycle_laplacian_beta
    have h_alternating_marked_trace_profiles := @Z6.alternating_marked_trace_profiles
    have h_scalar_two_mark_cycle_normalized_hierarchy := @Z6.scalar_two_mark_cycle_normalized_hierarchy
    have h_fixed_rank_crude_cycle_bound := @Z6.fixed_rank_crude_cycle_bound
    have h_finite_positive_rank_hierarchy := @Z6.finite_positive_rank_hierarchy
    have h_fixed_rank_spatial_cycle_crude_bound := @Z6.fixed_rank_spatial_cycle_crude_bound
    have h_fixed_rank_scalar_cycle_laws := @Z6.fixed_rank_scalar_cycle_laws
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
    have h_alternating_volume_block_hilbert_schmidt := @Z6.alternating_volume_block_hilbert_schmidt_of_inputs
        (@h_positive_two_contact_kernel_and_boundary) (@h_joining_pair_moments_and_power_tails)
        (@h_stopped_normalized_volume_moments) (@h_attachment_row_marginal_and_loss_bounds)
    have h_even_cycle_trace_and_volume_truncation := @Z6.even_cycle_trace_and_volume_truncation_of_inputs
        (@h_alternating_volume_block_hilbert_schmidt) (@h_global_operator_norm_and_square_integral)
        (@h_stopped_normalized_volume_moments) (@h_stopped_scale_window)
    have h_capped_alternating_trace_exterior := @Z6.capped_alternating_trace_exterior_of_inputs_v2
        (@h_wide_ball_operator_tail) (@h_global_operator_norm_and_square_integral)
    have h_wide_ball_trace_word_expansion := @Z6.wide_ball_trace_word_expansion_of_inputs
        (@h_wide_ball_operator_profile) (@h_compressed_two_frequency_marked_kernel)
        (@h_capped_alternating_trace_exterior)
    have h_shifted_run_frequency_tails := @Z6.shifted_run_frequency_tails_of_inputs
        (@h_wide_ball_operator_profile) (@h_wide_ball_operator_tail)
        (@h_global_operator_norm_and_square_integral) (@h_capped_alternating_trace_exterior)
        (@h_leading_marked_trace_word)
    have h_two_frequency_marked_cycle_profile := @Z6.two_frequency_marked_cycle_profile_of_inputs
        (@h_even_cycle_trace_and_volume_truncation) (@h_compressed_two_frequency_marked_kernel)
        (@h_volume_marked_frequency_change) (@h_capped_cycle_excluded_even_shapes)
        (@h_wide_ball_trace_word_expansion) (@h_shifted_run_frequency_tails)
        (@h_unmarked_cycle_attachment_profiles)
    have h_genuine_cycle_top_rank_fourier_profile := @Z6.genuine_cycle_top_rank_fourier_profile_of_inputs_v2
        (@h_finite_decorated_cycle_catalogue_bounds) (@h_two_frequency_marked_cycle_profile)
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
    have h_phased_cycle_merger_equation_and_error := @Z6.phased_cycle_merger_equation_and_error_of_inputs
        (@h_marked_cycle_exact_merger_expansion) (@h_cycle_generator_root_residual_bound)
        (@h_marked_same_end_pair_forcing_bound) (@h_joining_pair_moments_and_power_tails)
        (@h_two_seeded_cycle_switching) (@h_cycle_generator_chord_bound)
        (@h_attachment_row_marginal_and_loss_bounds) (@h_box_truncation)
        (@h_subcritical_uniform_integrability) (@h_phased_attachment_deletion_loss_bound)
    have h_spatial_cycle_normalized_curvature_equation := @Z6.spatial_cycle_normalized_curvature_equation_of_inputs
        (@h_phased_cycle_merger_equation_and_error) (@h_phased_cycle_high_derivative_moment_bounds)
        (@h_phased_cycle_laplacian_beta)
    have h_phased_cycle_generator_remainder := @Z6.phased_cycle_generator_remainder_of_inputs
        (@h_phased_cycle_merger_equation_and_error) (@h_phased_cycle_high_derivative_moment_bounds)
        (@h_spatial_cycle_normalized_curvature_equation)
    have h_genuine_cycle_top_rank_profile_curvature := @Z6.genuine_cycle_top_rank_profile_curvature_of_inputs
        (@h_genuine_cycle_top_rank_fourier_profile) (@h_phased_cycle_generator_remainder)
    have h_scalar_cycle_top_rank_values := @Z6.scalar_cycle_top_rank_values_of_inputs
        (@h_finite_decorated_cycle_catalogue_bounds) (@h_alternating_marked_trace_profiles)
    have h_marked_cycle_generator_with_remainder := @Z6.marked_cycle_generator_with_remainder_of_inputs_v2
        (@h_marked_cycle_exact_merger_expansion) (@h_cycle_generator_root_residual_bound)
        (@h_cycle_generator_chord_bound)
    have h_scalar_cycle_hierarchy_on_entry_history := @Z6.scalar_cycle_hierarchy_on_entry_history_of_inputs_v2
        (@h_marked_cycle_generator_with_remainder) (@h_scalar_two_mark_cycle_normalized_hierarchy)
        (@h_scalar_cycle_top_rank_values) (@h_fixed_rank_crude_cycle_bound)
    have h_scalar_two_mark_cycle_descent := @Z6.scalar_two_mark_cycle_descent_of_inputs
        (@h_scalar_two_mark_cycle_normalized_hierarchy) (@h_scalar_cycle_top_rank_values)
        (@h_scalar_cycle_hierarchy_on_entry_history) (@h_finite_positive_rank_hierarchy)
        (@h_stopped_scale_window) (@h_fixed_rank_crude_cycle_bound)
    have h_spatial_cycle_hierarchy_on_entry_history := @Z6.spatial_cycle_hierarchy_on_entry_history_of_inputs_v2
        (@h_phased_cycle_generator_remainder) (@h_genuine_cycle_top_rank_profile_curvature)
        (@h_fixed_rank_spatial_cycle_crude_bound) (@h_scalar_two_mark_cycle_descent)
        (@h_scalar_cycle_hierarchy_on_entry_history)
    have h_fixed_rank_spatial_cycle_descent := @Z6.fixed_rank_spatial_cycle_descent_of_inputs
        (@h_finite_positive_rank_hierarchy) (@h_phased_cycle_generator_remainder)
        (@h_fixed_rank_scalar_cycle_laws) (@h_genuine_cycle_top_rank_profile_curvature)
        (@h_fixed_rank_spatial_cycle_crude_bound) (@h_stopped_scale_window)
        (@h_spatial_cycle_hierarchy_on_entry_history)
    @Z6.fixed_rank_spatial_cycle_laws_of_inputs_v2 (@h_genuine_cycle_top_rank_fourier_profile)
        (@h_fixed_rank_spatial_cycle_descent) Cb CopAbs δ c₀ K K' hc₀ hc₀1 hδ rowLoss rowDecay
        rowWindow rowPower rowWidth

end Z6
