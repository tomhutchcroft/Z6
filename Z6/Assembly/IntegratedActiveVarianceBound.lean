module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec2
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.CommonBoundaryBulkArmNorms
import Z6.Assembly.CommonBoundaryEntryAndExceptionalRemainder
import Z6.Assembly.CommonBoundaryScaleSumOfInputs
import Z6.Assembly.CommonBoundaryWeightForm
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.DeletionLossAttachmentBounds
import Z6.Assembly.DyadicSpatialRowRate
import Z6.Assembly.EarlierExplorationTestHypotheses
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
import Z6.Assembly.FourierMarkVarianceDeletionInequality
import Z6.Assembly.GlobalPivotalExponentialAndCut
import Z6.Assembly.MarkContractionAtThreeFifths
import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
import Z6.Assembly.MarkedEnergyMultiplierFlow
import Z6.Assembly.MarkedFourierEnvelopeOfContraction
import Z6.Assembly.MarkedKernelPositiveNormSplitV2
import Z6.Assembly.MarkedMixedEndPairForcingBound
import Z6.Assembly.MarkedPairDeficitDeletionForcing
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.MarkedSameEndPairForcingBound
import Z6.Assembly.PairDeletionSquareLeMarkedContactLoss
import Z6.Assembly.PivotalPairAllPowerTail
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.SecondAttachmentVarianceDeletionInequality
import Z6.Assembly.SigmaOffEqPivotalWeight
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Assembly.StoppedAttachmentOperatorApproximation
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TruncatePairContactLossVolumeMarks
import Z6.Assembly.TwoPointFourierEnergyFeedback
import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
import Z6.Assembly.UnmarkedFirstPairContactLossBound
import Z6.Assembly.UnmarkedMixedReturnGain
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.ActiveFourierVarianceDampedInequality
import Z6.Proofs.CenteredContactContractionV2
import Z6.Proofs.ClippedDeletedSourceBounds
import Z6.Proofs.CommonBoundaryHundredthMoment
import Z6.Proofs.CommonBoundaryRootedRowReduction
import Z6.Proofs.DeletedTwoPointPositiveVariationOfInputs
import Z6.Proofs.DiniSupViaTorusMaximizersV2
import Z6.Proofs.DyadicDeletedSourceBlockBounds
import Z6.Proofs.DyadicEarlierRowRate
import Z6.Proofs.DyadicTwoSourceMajorantsClose
import Z6.Proofs.EarlierExplorationGeneralTestBoundDS
import Z6.Proofs.EarlierExplorationRateAndRefinementOfInputs
import Z6.Proofs.EarlierExplorationTestHypothesesRefinedOfInputs
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.ExplorationKernelPolynomialBoundsOfInputs
import Z6.Proofs.FinalFourierEnvelopesAndContraction
import Z6.Proofs.FixedVolumeMarkPairContactLossBound
import Z6.Proofs.FourierEnvelopesExponentTwoOfInputs
import Z6.Proofs.FourierMarkRefinedBoundaryFormV2
import Z6.Proofs.FourierVarianceThresholdsV2
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.IntegratedActiveVarianceBoundV2
import Z6.Proofs.MarkedAndTwoPointFourierEnvelopes
import Z6.Proofs.MarkedEnergyCenteredForcingV4
import Z6.Proofs.MarkedEnergyDirectForcingV2
import Z6.Proofs.MarkedPairDeletionSquareBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBoundAlt
import Z6.Proofs.MarkedPairSameEndDeletionProductBound
import Z6.Proofs.MixedReturnVolumeMarkTruncation
import Z6.Proofs.PairForcingControlsVarianceDeletionTermsAlt
import Z6.Proofs.PairSecondDeletionVolumeTruncation
import Z6.Proofs.PositiveActiveVarianceUpperDiniBoundOfInputs
import Z6.Proofs.PositivePairForcingBounds
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs

/-! # `integrated_active_variance_bound` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-- The entry bound is the strict H4 variance estimate on the quarter-entry interval. The choice of
sufficiently small λ_* is made through the spread threshold.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem integrated_active_variance_bound (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ K₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let a (b : ℝ) :=
            ⨆ θ : UnitAddTorus (Fin 6),
              max ((markVariance L b.toNNReal θ).toReal - K₀ * flowLambda L b ^ 2) 0
          (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
            markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
          a β ≤ C * lam ^ (1 + ca) ∧
          eta1 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
            ENNReal.ofReal (C * lam ^ (1 + ca)) := by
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
    have h_sigmaOff_eq_pivotal_weight := @Z6.sigmaOff_eq_pivotal_weight
    have h_sigmaOff_le_interaction_mu_convolution := @Z6.sigmaOff_le_interaction_mu_convolution
    have h_global_pivotal_exponential_and_cut := @Z6.global_pivotal_exponential_and_cut
    have h_earlier_exploration_general_test_bound := @Z6.earlier_exploration_general_test_bound
    have h_earlier_exploration_test_hypotheses := @Z6.earlier_exploration_test_hypotheses
    have h_entry_marked_two_point_tree_bounds := @Z6.entry_marked_two_point_tree_bounds
    have h_entry_coarse_stopped_intensity_range := @Z6.entry_coarse_stopped_intensity_range
    have h_entry_coarse_square_stop_closes := @Z6.entry_coarse_square_stop_closes
    have h_entry_stopped_dyadic_history_and_kernel_bounds := @Z6.entry_stopped_dyadic_history_and_kernel_bounds
    have h_entry_coarse_bootstrap_setup := @Z6.entry_coarse_bootstrap_setup
    have h_entry_stopped_drift_decay_and_stop_improvement := @Z6.entry_stopped_drift_decay_and_stop_improvement
    have h_entry_stopped_variance_bounds_before_and_after_transient := @Z6.entry_stopped_variance_bounds_before_and_after_transient
    have h_entry_stopped_volume_and_spatial_moments := @Z6.entry_stopped_volume_and_spatial_moments
    have h_entry_stopped_fourier_envelope_from_logistic := @Z6.entry_stopped_fourier_envelope_from_logistic
    have h_marked_kernel_positive_norm_split_v2 := @Z6.marked_kernel_positive_norm_split_v2
    have h_entry_early_analytic_estimates := @Z6.entry_early_analytic_estimates
    have h_entry_strict_variance_bounded_moments_and_quantitative_profiles := @Z6.entry_strict_variance_bounded_moments_and_quantitative_profiles
    have h_dyadic_spatial_row_rate := @Z6.dyadic_spatial_row_rate
    have h_common_boundary_bulk_arm_norms := @Z6.common_boundary_bulk_arm_norms
    have h_common_boundary_entry_and_exceptional_remainder := @Z6.common_boundary_entry_and_exceptional_remainder
    have h_common_boundary_rooted_row_reduction := @Z6.common_boundary_rooted_row_reduction
    have h_common_boundary_weight_form := @Z6.common_boundary_weight_form
    have h_contactOperator_self_adjoint := @Z6.contactOperator_self_adjoint
    have h_stopped_attachment_operator_approximation := @Z6.stopped_attachment_operator_approximation
    have h_unmarked_mixed_return_gain := @Z6.unmarked_mixed_return_gain
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_deletion_loss_attachment_bounds := @Z6.deletion_loss_attachment_bounds
    have h_stopped_growth_lower_bound := @Z6.stopped_growth_lower_bound
    have h_pivotal_pair_all_power_tail := @Z6.pivotal_pair_all_power_tail
    have h_attachment_row_marginal_and_loss_bounds := @Z6.attachment_row_marginal_and_loss_bounds
    have h_unmarked_first_pair_contact_loss_bound := @Z6.unmarked_first_pair_contact_loss_bound
    have h_truncate_pair_contact_loss_volume_marks := @Z6.truncate_pair_contact_loss_volume_marks
    have h_pair_deletion_square_le_marked_contact_loss := @Z6.pair_deletion_square_le_marked_contact_loss
    have h_marked_same_end_pair_forcing_bound := @Z6.marked_same_end_pair_forcing_bound
    have h_marked_mixed_end_pair_forcing_bound := @Z6.marked_mixed_end_pair_forcing_bound
    have h_marked_pair_deficit_deletion_forcing := @Z6.marked_pair_deficit_deletion_forcing
    have h_fourier_mark_variance_deletion_inequality := @Z6.fourier_mark_variance_deletion_inequality
    have h_second_attachment_variance_deletion_inequality := @Z6.second_attachment_variance_deletion_inequality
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
    have h_clipped_deleted_source_bounds := @Z6.clipped_deleted_source_bounds_of_inputs
        (@h_sigmaOff_eq_pivotal_weight) (@h_stopped_late_fourier_bounds) (@h_stopped_scale_window)
        (@h_sigmaOff_le_interaction_mu_convolution) (@h_global_pivotal_exponential_and_cut)
    have h_deleted_two_point_positive_variation := @Z6.deleted_two_point_positive_variation_of_inputs
        (@h_clipped_deleted_source_bounds)
    have h_stopped_marked_energy_and_late_fourier := @Z6.stopped_marked_energy_and_late_fourier_of_inputs
        (@h_stopped_marked_energy_barrier) (@h_stopped_late_fourier_bounds)
    have h_dyadic_deleted_source_block_bounds := @Z6.dyadic_deleted_source_block_bounds_of_inputs
        (@h_deleted_two_point_positive_variation) (@h_clipped_deleted_source_bounds)
        (@h_stopped_marked_energy_and_late_fourier) (@h_stopped_scale_window)
    have h_exploration_kernel_polynomial_bounds := @Z6.exploration_kernel_polynomial_bounds_of_inputs
        (@h_stopped_late_fourier_bounds)
    have h_earlier_exploration_test_hypotheses_refined := @Z6.earlier_exploration_test_hypotheses_refined_of_inputs
        (@h_stopped_late_fourier_bounds) (@h_exploration_kernel_polynomial_bounds)
    have h_earlier_exploration_rate_and_refinement := @Z6.earlier_exploration_rate_and_refinement_of_inputs
        (@h_earlier_exploration_general_test_bound) (@h_earlier_exploration_test_hypotheses)
        (@h_earlier_exploration_test_hypotheses_refined) (@h_exploration_kernel_polynomial_bounds)
        (@h_stopped_late_fourier_bounds)
    have h_dyadic_earlier_row_rate := @Z6.dyadic_earlier_row_rate_of_inputs
        (@h_dyadic_deleted_source_block_bounds) (@h_earlier_exploration_rate_and_refinement)
        (@h_exploration_kernel_polynomial_bounds)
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
    have h_dyadic_two_source_majorants := @Z6.dyadic_two_source_majorants_of_inputs
        (@h_marked_kernel_positive_norm_split_v2) (@h_dyadic_deleted_source_block_bounds)
        (@h_entry_coarse_early_regime) (@h_entry_early_analytic_estimates)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles)
    have h_incoming_two_point_positive_mixture := @Z6.incoming_two_point_positive_mixture_of_inputs
        (@h_deleted_two_point_positive_variation) (@h_clipped_deleted_source_bounds)
        (@h_stopped_scale_window)
    have h_common_boundary_scale_sum := @Z6.common_boundary_scale_sum_of_inputs
        (@h_dyadic_spatial_row_rate) (@h_dyadic_earlier_row_rate) (@h_dyadic_two_source_majorants)
        (@h_common_boundary_bulk_arm_norms) (@h_common_boundary_entry_and_exceptional_remainder)
        (@h_incoming_two_point_positive_mixture) (@h_entry_coarse_early_regime)
        (@h_entry_early_analytic_estimates)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles)
    have h_common_boundary_hundredth_moment := @Z6.common_boundary_hundredth_moment_of_inputs
        (fun δ M c₀ K K' h1 h2 h3 => ((@h_common_boundary_rooted_row_reduction) δ M c₀ K K' h1 h2 h3).elim fun C hC => ⟨C, hC.1, hC.2.elim fun L₀ hL => ⟨L₀, fun L hL₀ T hE β hβ hs ht => (hL L hL₀ T hE β hβ hs ht).2⟩⟩)
        (@h_common_boundary_scale_sum) (@h_stopped_scale_window) (@h_scale_exponent_lower_bound)
    have h_fourier_mark_refined_boundary_form := @Z6.fourier_mark_refined_boundary_form_of_inputs_v2
        (@h_common_boundary_weight_form) (@h_common_boundary_hundredth_moment)
        (@h_contactOperator_self_adjoint)
    have h_fourier_envelopes_exponent_two := @Z6.fourier_envelopes_exponent_two_of_inputs
        (@h_marked_and_two_point_fourier_envelopes) (@h_fourier_mark_refined_boundary_form)
        (@h_stopped_attachment_operator_approximation)
    have h_fourier_variance_thresholds := @Z6.fourier_variance_thresholds_of_inputs_v2
        (@h_fourier_mark_refined_boundary_form) (@h_stopped_attachment_operator_approximation)
    have h_centered_contact_contraction := @Z6.centered_contact_contraction_of_inputs_v2
        (@h_common_boundary_weight_form) (@h_common_boundary_hundredth_moment)
        (@h_stopped_attachment_operator_approximation) (@h_scale_exponent_lower_bound)
    have h_final_fourier_envelopes_and_contraction := @Z6.final_fourier_envelopes_and_contraction_of_inputs
        (@h_fourier_envelopes_exponent_two) (@h_fourier_variance_thresholds)
        (@h_centered_contact_contraction)
    have h_mixed_return_volume_mark_truncation := @Z6.mixed_return_volume_mark_truncation_of_inputs
        (@h_unmarked_mixed_return_gain) (@h_stopped_normalized_volume_moments)
        (@h_deletion_loss_attachment_bounds) (@h_stopped_growth_lower_bound)
    have h_pair_second_deletion_volume_truncation := @Z6.pair_second_deletion_volume_truncation_of_inputs
        (@h_mixed_return_volume_mark_truncation) (@h_pivotal_pair_all_power_tail)
        (@h_attachment_row_marginal_and_loss_bounds)
    have h_fixed_volume_mark_pair_contact_loss_bound := @Z6.fixed_volume_mark_pair_contact_loss_bound_of_inputs
        (@h_unmarked_first_pair_contact_loss_bound) (@h_truncate_pair_contact_loss_volume_marks)
        (@h_pair_second_deletion_volume_truncation)
    have h_marked_pair_deletion_square_bound := @Z6.marked_pair_deletion_square_bound_of_inputs
        (@h_pair_deletion_square_le_marked_contact_loss)
        (@h_fixed_volume_mark_pair_contact_loss_bound)
    have h_marked_pair_opposite_deletion_product_bound := @Z6.marked_pair_opposite_deletion_product_bound_of_inputs
        (@h_marked_pair_deletion_square_bound)
    have h_marked_pair_same_end_deletion_product_bound := @Z6.marked_pair_same_end_deletion_product_bound_of_inputs
        (@h_marked_pair_deletion_square_bound)
    have h_positive_pair_forcing_bounds := @Z6.positive_pair_forcing_bounds_of_inputs
        (@h_marked_same_end_pair_forcing_bound) (@h_marked_mixed_end_pair_forcing_bound)
        (@h_marked_pair_deletion_square_bound) (@h_marked_pair_opposite_deletion_product_bound)
        (@h_marked_pair_same_end_deletion_product_bound) (@h_marked_pair_deficit_deletion_forcing)
    have h_pair_forcing_controls_variance_deletion_terms := @Z6.pair_forcing_controls_variance_deletion_terms_of_inputs
        (@h_positive_pair_forcing_bounds) (@h_final_fourier_envelopes_and_contraction)
        (@h_attachment_row_marginal_and_loss_bounds) (@h_fourier_mark_variance_deletion_inequality)
        (@h_second_attachment_variance_deletion_inequality)
    have h_active_fourier_variance_damped_inequality := @Z6.active_fourier_variance_damped_inequality_of_inputs
        (@h_fourier_mark_variance_deletion_inequality) (@h_final_fourier_envelopes_and_contraction)
        (@h_stopped_scale_window) (@h_centered_contact_contraction)
        (@h_pair_forcing_controls_variance_deletion_terms)
        (@h_attachment_row_marginal_and_loss_bounds)
    have h_dini_sup_via_torus_maximizers := @Z6.dini_sup_via_torus_maximizers_of_inputs_v2
        (@h_active_fourier_variance_damped_inequality) (@h_final_fourier_envelopes_and_contraction)
    have h_positive_active_variance_upper_dini_bound := @Z6.positive_active_variance_upper_dini_bound_of_inputs
        (@h_active_fourier_variance_damped_inequality) (@h_final_fourier_envelopes_and_contraction)
        (@h_dini_sup_via_torus_maximizers)
    @Z6.integrated_active_variance_bound_of_inputs_v2 (@h_positive_active_variance_upper_dini_bound)
        (@h_stopped_scale_window) Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow
        rowPower rowWidth

end Z6
