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
public import Z6.Defs.Sec2
public import Z6.Foundations.Brackets
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.Rerooting
import Z6.Assembly.CommonBoundaryBulkArmNorms
import Z6.Assembly.CommonBoundaryEntryAndExceptionalRemainder
import Z6.Assembly.CommonBoundaryScaleSumOfInputs
import Z6.Assembly.CommonBoundaryWeightForm
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.DyadicSpatialRowRate
import Z6.Assembly.EarlierExplorationTestHypotheses
import Z6.Assembly.EndpointAndFourierEnergyFeedback
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseSquareStopCloses
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryEarlyAnalyticEstimates
import Z6.Assembly.EntryEarlyRowsBoundaryAndMixedReturnEnvelope
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryStrictVarianceBoundedMomentsAndQuantitativeProfiles
import Z6.Assembly.EvenKernelFourVertexTest
import Z6.Assembly.GlobalPivotalExponentialAndCut
import Z6.Assembly.MarkContractionAtThreeFifths
import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
import Z6.Assembly.MarkedEnergyMultiplierFlow
import Z6.Assembly.MarkedFourierEnvelopeOfContraction
import Z6.Assembly.MarkedKernelPositiveNormSplitV2
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.MixedReturnEntryAndExceptionalRows
import Z6.Assembly.MixedReturnHighFrequencyNorms
import Z6.Assembly.MixedReturnInterpolatedBaselinesOfInputs
import Z6.Assembly.MixedReturnThreeRowBoundsOfInputs
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.SigmaOffEqPivotalWeight
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Assembly.StoppedAttachmentOperatorApproximation
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TwoPointFourierEnergyFeedback
import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
import Z6.Proofs.CenteredContactContractionV2
import Z6.Proofs.ClippedDeletedSourceBounds
import Z6.Proofs.CommonBoundaryHundredthMoment
import Z6.Proofs.CommonBoundaryRootedRowReduction
import Z6.Proofs.DeletedTwoPointPositiveVariationOfInputs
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
import Z6.Proofs.FourierEnvelopesExponentTwoOfInputs
import Z6.Proofs.FourierMarkRefinedBoundaryFormV2
import Z6.Proofs.FourierVarianceThresholdsV2
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.MarkedAndTwoPointFourierEnvelopes
import Z6.Proofs.MarkedEnergyCenteredForcingV4
import Z6.Proofs.MarkedEnergyDirectForcingV2
import Z6.Proofs.MixedReturnSmallScaleGain
import Z6.Proofs.MixedReturnSmoothedRowGainOfInputs
import Z6.Proofs.RareShapeReturnReductionAlt
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAlt

/-! # `unmarked_mixed_return_gain` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-- The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem unmarked_mixed_return_gain (C₀ : ℝ) (hC₀ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          pair (fun A B => f B * lossAC 1 A B) ≤
            ENNReal.ofReal (C * d ^ (1 + 1/200 + 5/10000 : ℝ)) := by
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
    have h_rare_shape_return_reduction := @Z6.rare_shape_return_reduction
    have h_mixed_return_entry_and_exceptional_rows := @Z6.mixed_return_entry_and_exceptional_rows
    have h_entry_early_rows_boundary_and_mixed_return_envelope := @Z6.entry_early_rows_boundary_and_mixed_return_envelope
    have h_mixed_return_high_frequency_norms := @Z6.mixed_return_high_frequency_norms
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
    have h_mixed_return_three_row_bounds := @Z6.mixed_return_three_row_bounds_of_inputs
        (@h_incoming_two_point_positive_mixture) (@h_dyadic_two_source_majorants)
        (@h_dyadic_spatial_row_rate) (@h_common_boundary_bulk_arm_norms)
        (@h_dyadic_earlier_row_rate) (@h_entry_coarse_early_regime)
        (@h_entry_early_analytic_estimates)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles)
    have h_mixed_return_interpolated_baselines := @Z6.mixed_return_interpolated_baselines_of_inputs
        (@h_mixed_return_three_row_bounds) (@h_common_boundary_entry_and_exceptional_remainder)
        (@h_incoming_two_point_positive_mixture) (@h_rare_shape_return_reduction)
        (@h_stopped_scale_window) (@h_mixed_return_entry_and_exceptional_rows)
        (@h_entry_coarse_early_regime) (@h_entry_early_analytic_estimates)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles)
    have h_mixed_return_small_scale_gain := @Z6.mixed_return_small_scale_gain_of_inputs
        (@h_mixed_return_three_row_bounds) (@h_stopped_scale_window) (@h_scale_exponent_lower_bound)
    have h_mixed_return_smoothed_row_gain := @Z6.mixed_return_smoothed_row_gain_of_inputs
        (@h_earlier_exploration_rate_and_refinement) (@h_final_fourier_envelopes_and_contraction)
        (@h_dyadic_earlier_row_rate) (@h_common_boundary_bulk_arm_norms)
        (@h_exploration_kernel_polynomial_bounds)
        (@h_entry_early_rows_boundary_and_mixed_return_envelope)
    @Z6.unmarked_mixed_return_gain_of_inputs (@h_mixed_return_interpolated_baselines)
        (@h_mixed_return_small_scale_gain) (@h_mixed_return_smoothed_row_gain)
        (@h_mixed_return_high_frequency_norms) (@h_dyadic_earlier_row_rate)
        (@h_mixed_return_three_row_bounds) (@h_incoming_two_point_positive_mixture)
        (@h_deleted_two_point_positive_variation) C₀ hC₀ Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss
        rowDecay rowWindow rowPower rowWidth

end Z6
