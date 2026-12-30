module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.Rerooting
public import Z6.Foundations.TwoPoint
import Z6.Assembly.ContactOperatorBoundaryForm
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
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.PolynomialAttachmentOnInitialHistory
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.ScalarProfileOnInitialHistory
import Z6.Assembly.SquareProfileOnInitialHistory
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TwiceVolumeMarkedRatioFlow
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VolumeMarkedEvolutionErrorBound
import Z6.Assembly.VolumeMarkedTwoPointRatioFlow
import Z6.Proofs.CycleProfilesOnInitialHistory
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
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.ThreeMarkProductProfileV2
import Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryV2

/-! # `entry_strict_variance_bounded_moments_and_quantitative_profiles` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- Both profile families have lookbacks above s₀/4. The asymptotic strictness is relative to the
actual coupling. -/
theorem entry_strict_variance_bounded_moments_and_quantitative_profiles :
    ∃ Cb c Ce Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Ce ∧ 0 < Cabs ∧
    ∀ (Klook : ℝ) (momentOrder profileOrder : ℕ), 0 ≤ Klook →
    ∃ Cprofile Cmark : ℝ, 0 < Cprofile ∧ 0 < Cmark ∧
    ∃ Cform Cmom : ℕ → ℝ,
    ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      Cb * entryR L ≤ entryS0 L / 32 ∧
      EntryStrictVariance Ce L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntryOperatorProfiles Cb Cabs Klook Cprofile L ∧
      EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let lam := flowLambda L β
      let j := entryJ L
      let χ := chiReal L β
      let ζ := zetaReal L β
      let ξ := corrLength L β
      0 < lam ∧ 0 < χ ∧ 0 < ζ ∧ 0 < ξ ∧ 0 < entryQJ L ∧
      c * j ≤ lam ∧ lam ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (ε * lam) ∧
      |flowB L β - 1| ≤ ε ∧ |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ ε ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
      (entryS0 L / 2 ≤ flowTime L β → entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j)) := by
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
    have h_entry_early_analytic_estimates := @Z6.entry_early_analytic_estimates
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
    @Z6.entry_strict_variance_bounded_moments_and_quantitative_profiles_of_inputs
        (@h_entry_coarse_early_regime) (@h_entry_early_alternating_operator)
        (@h_entry_early_analytic_estimates) (@h_entry_early_finite_marked_profiles)

end Z6
