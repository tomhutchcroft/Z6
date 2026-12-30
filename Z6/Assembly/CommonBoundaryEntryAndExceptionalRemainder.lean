module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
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
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.GlobalPivotalExponentialAndCut
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MarkContractionAtThreeFifths
import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
import Z6.Assembly.MarkedEnergyEquationAndTests
import Z6.Assembly.MarkedEnergyMultiplierFlow
import Z6.Assembly.MarkedFourierEnvelopeOfContraction
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.PolynomialAttachmentOnInitialHistory
import Z6.Assembly.RootedTestInterpolatedTreeNorm
import Z6.Assembly.RootedTestTreeNorm
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.ScalarProfileOnInitialHistory
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.SigmaOffEqPivotalWeight
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Assembly.SquareProfileOnInitialHistory
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TwiceVolumeMarkedRatioFlow
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.TwoPointFourierEnergyFeedback
import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VolumeMarkedEvolutionErrorBound
import Z6.Assembly.VolumeMarkedTwoPointRatioFlow
import Z6.Proofs.ClippedDeletedSourceBounds
import Z6.Proofs.CommonBoundaryEntryRemainderDS
import Z6.Proofs.CycleProfilesOnInitialHistory
import Z6.Proofs.DeletedTwoPointPositiveSourceDecomposition
import Z6.Proofs.DeletedTwoPointPositiveVariationOfInputs
import Z6.Proofs.DyadicAttachmentRowCrudeTrace
import Z6.Proofs.DyadicAttachmentRowLargeScaleTrace
import Z6.Proofs.DyadicAttachmentRowMassOfInputsV2
import Z6.Proofs.DyadicDeletedSourceBlockBounds
import Z6.Proofs.EarlierExplorationGeneralTestBoundDS
import Z6.Proofs.EntryCoarseAlternatingHilbertSchmidtIntegral
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseInputsForEarlyAnalyticEstimates
import Z6.Proofs.EntryEarlyAlternatingOperator
import Z6.Proofs.EntryEarlyFiniteMarkedProfiles
import Z6.Proofs.EntryLogarithmicHistoryScaleComparisons
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryOperatorCommonBoundaryMass
import Z6.Proofs.EntryOperatorProfilesAndCoarseLookbacks
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.ExplorationKernelPolynomialBoundsOfInputs
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.MarkedAndTwoPointFourierEnvelopes
import Z6.Proofs.MarkedAttachmentRowTraceBound
import Z6.Proofs.MarkedEnergyCenteredForcingV4
import Z6.Proofs.MarkedEnergyDirectForcingV2
import Z6.Proofs.MarkedEnergyHighFrequencyTail
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.MarkedKernelPositiveNormSplit
import Z6.Proofs.MarkedRowFourierInterpolation
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs
import Z6.Proofs.ThreeMarkProductProfileV2
import Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryV2

/-! # `common_boundary_entry_and_exceptional_remainder` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-- The three arm indices denote entry, bulk, and exceptional contributions. The error power is fixed
before the range. -/
theorem common_boundary_entry_and_exceptional_remainder (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ P cSrc C : ℝ, 0 < P ∧ 0 < cSrc ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let χ := chiReal L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let k : ℝ := 48
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        let e₀ (z : Fin 6 → ℤ) := 2 * d ^ k * normalizedTwoPoint L (atχ x₀) z
        scaledNorm L β 1 e₀ ≤ ENNReal.ofReal (C * d ^ k) ∧
        scaledNorm L β (6/5) e₀ ≤ ENNReal.ofReal (C * Real.log (1/d) ^ C * d ^ (k/2)) ∧
        ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x z, AEMeasurable (fun s => err s A x z) (volume.restrict (Set.Icc x₀ χ))) ∧
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x z, 0 ≤ err s A x z ∧ source s A x z ≤
            cSrc * H s ^ 4 * markedKernel L (atχ s) (z-x) + err s A x z) ∧
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x,
            scaledNorm L (atχ s) 2 (err s A x) ≤ ENNReal.ofReal (C * flowLambda L (atχ s) ^ P)) ∧
          let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x z : Fin 6 → ℤ) : ℝ≥0∞ :=
            if i = 0 then ENNReal.ofReal (factor x₀ A x z * τ x₀ A x z / χ)
            else ∫⁻ s in Set.Icc x₀ χ,
              let g := cSrc * H s ^ 4 * markedKernel L (atχ s) (z-x)
              let e := err s A x z
              ENNReal.ofReal (factor s A x z * source s A x z *
                (if i = 1 then g else e) / ((g+e) * χ))
          let smoothed (i : Fin 3) (x : Fin 6 → ℤ) :=
            ∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x-z)
          let Φ (i j : Fin 3) (x : Fin 6 → ℤ) := ENNReal.ofReal (ξ ^ 6) * smoothed i x *
            ∑' z, smoothed j z * ENNReal.ofReal (markedKernel L β (x-z))
          let row (t i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
            sourceRowRate L β (arm t) (Φ i j) p.1 p.2
          let size (t i j : Fin 3) :=
            (∫⁻ p, (row t i j p) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1/100 : ℝ)
          (∀ t i j, t = 0 ∨ i = 0 ∨ j = 0 →
            size t i j ≤ ENNReal.ofReal (C * d ^ (k/2 - 2 - ε))) ∧
          (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
            if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3) := by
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
    have h_earlier_exploration_general_test_bound := @Z6.earlier_exploration_general_test_bound
    have h_marked_energy_equation_and_tests := @Z6.marked_energy_equation_and_tests
    have h_rooted_test_interpolated_tree_norm := @Z6.rooted_test_interpolated_tree_norm
    have h_rooted_test_tree_norm := @Z6.rooted_test_tree_norm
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
    have h_exploration_kernel_polynomial_bounds := @Z6.exploration_kernel_polynomial_bounds_of_inputs
        (@h_stopped_late_fourier_bounds)
    have h_incoming_two_point_positive_mixture := @Z6.incoming_two_point_positive_mixture_of_inputs
        (@h_deleted_two_point_positive_variation) (@h_clipped_deleted_source_bounds)
        (@h_stopped_scale_window)
    have h_deleted_two_point_positive_source_decomposition := @Z6.deleted_two_point_positive_source_decomposition_of_inputs
        (@h_deleted_two_point_positive_variation) (@h_clipped_deleted_source_bounds)
        (@h_dyadic_deleted_source_block_bounds) (@h_incoming_two_point_positive_mixture)
    have h_dyadic_attachment_row_crude_trace := @Z6.dyadic_attachment_row_crude_trace_of_inputs
        (@h_dyadic_deleted_source_block_bounds) (@h_stopped_marked_energy_and_late_fourier)
        (@h_stopped_late_fourier_bounds)
    have h_dyadic_attachment_row_mass := @Z6.dyadic_attachment_row_mass_of_inputs_v2
        (@h_deleted_two_point_positive_source_decomposition) (@h_stopped_normalized_volume_moments)
        (@h_earlier_exploration_general_test_bound) (@h_dyadic_deleted_source_block_bounds)
    have h_marked_row_fourier_interpolation := @Z6.marked_row_fourier_interpolation_of_inputs
        (@h_marked_and_two_point_fourier_envelopes)
    have h_dyadic_attachment_row_large_scale_trace := @Z6.dyadic_attachment_row_large_scale_trace_of_inputs
        (@h_dyadic_attachment_row_mass) (@h_marked_row_fourier_interpolation)
        (@h_dyadic_deleted_source_block_bounds) (@h_stopped_scale_window)
        (@h_scale_exponent_lower_bound)
    have h_marked_attachment_row_trace_bound := @Z6.marked_attachment_row_trace_bound_of_inputs
        (@h_deleted_two_point_positive_source_decomposition) (@h_marked_energy_equation_and_tests)
        (@h_dyadic_attachment_row_crude_trace) (@h_dyadic_attachment_row_large_scale_trace)
    have h_marked_energy_high_frequency_tail := @Z6.marked_energy_high_frequency_tail_of_inputs
        (@h_marked_energy_multiplier_flow) (@h_stopped_marked_energy_and_late_fourier)
        (@h_stopped_late_fourier_bounds) (@h_marked_attachment_row_trace_bound)
        (@h_marked_and_two_point_fourier_envelopes) (@h_stopped_scale_window)
        (@h_marked_energy_cutoff_reduction) (@h_marked_row_crude_square_bound)
        (@h_even_kernel_four_vertex_test) (@h_scale_exponent_lower_bound)
    have h_marked_kernel_positive_norm_split := @Z6.marked_kernel_positive_norm_split_of_inputs
        (@h_marked_energy_high_frequency_tail) (@h_marked_and_two_point_fourier_envelopes)
    @Z6.common_boundary_entry_and_exceptional_remainder_of_inputs
        (@h_incoming_two_point_positive_mixture) (@h_marked_kernel_positive_norm_split)
        (@h_rooted_test_interpolated_tree_norm) (@h_exploration_kernel_polynomial_bounds)
        (@h_rooted_test_tree_norm) (@h_stopped_late_fourier_bounds)
        (@h_deleted_two_point_positive_source_decomposition) (@h_entry_coarse_early_regime)
        (@h_entry_early_analytic_estimates)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles) ε hε δ M c₀ K K' hδ hc₀
        hc₀₁

end Z6
