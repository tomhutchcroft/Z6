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
import Z6.Assembly.AlternatingMarkedTraceProfiles
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.CappedCycleExcludedEvenShapes
import Z6.Assembly.ClockAnalyticErrorTransfer
import Z6.Assembly.ClockBiasedClusterShapeFourthMoment
import Z6.Assembly.ClockBoundaryKernelsFilteredCouplingIdentity
import Z6.Assembly.ClockExteriorDisplacementCapAndTail
import Z6.Assembly.ClockExteriorVolumeIncreasingCapSplitAssembled
import Z6.Assembly.ClockExteriorVolumeTailByBiasedMoment
import Z6.Assembly.ClockFilteredBoundaryCoefficientBounds
import Z6.Assembly.ClockFilteredRadialInversePowerBound
import Z6.Assembly.ClockHalvingBlockDiscrepancyBoundOfInputs
import Z6.Assembly.ClockIntegratedScalarTransport
import Z6.Assembly.ClockLabelledDisplacementPolynomialMoment
import Z6.Assembly.ClockSegmentCutEvenRankDecomposition
import Z6.Assembly.ClockStoppedMassesAndTransportErrors
import Z6.Assembly.CompressedTwoFrequencyMarkedKernel
import Z6.Assembly.CutoffCyclePositiveSandwich
import Z6.Assembly.DecoratedCycleClockLaw
import Z6.Assembly.FiniteDecoratedCycleCatalogueBounds
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.LeadingMarkedTraceWord
import Z6.Assembly.PositiveTwoContactKernelAndBoundary
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TwoFrequencyMarkedCycleProfileOfInputs
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VolumeMarkedFrequencyChange
import Z6.Assembly.WideBallOperatorProfile
import Z6.Assembly.WideBallOperatorTail
import Z6.Proofs.AlternatingVolumeBlockHilbertSchmidtAlt
import Z6.Proofs.CappedAlternatingTraceExteriorV2
import Z6.Proofs.ClockAdmissibleErrorOperations
import Z6.Proofs.ClockClosureCutCycleIdentification
import Z6.Proofs.ClockCoupledIntegratedDiscrepancyBoundV2
import Z6.Proofs.ClockEvenSpectatorDominatedCycleComparisonV2
import Z6.Proofs.ClockFilterRadialProductIdentities
import Z6.Proofs.ClockFilteredClosureVolumeVarianceV2
import Z6.Proofs.ClockFilteredDominatedSpectatorBound
import Z6.Proofs.ClockFilteredExteriorVolumeAndDisplacementAlt
import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDS
import Z6.Proofs.ClockFilteredHMassViaClosureDS
import Z6.Proofs.ClockFilteredIntegratedTransportIdentityV2
import Z6.Proofs.ClockFilteredScalarMassAndVolumeClockVarianceV2
import Z6.Proofs.ClockFilteredSpectatorDiagonalProfileV2
import Z6.Proofs.ClockFilteredVolumeClockCauchySchwarz
import Z6.Proofs.ClockFiniteResolventGeometricModelAlt
import Z6.Proofs.ClockFiniteResolventVarianceCoefficient
import Z6.Proofs.ClockGeometricDerivativeAndIntegratedCorrection
import Z6.Proofs.ClockGeometricFilterBinomialMassAlt
import Z6.Proofs.ClockJointVolumeAndClockDerivative
import Z6.Proofs.ClockRadialProfilePushforwardIntegral
import Z6.Proofs.ClockSeedHLePositiveClosure
import Z6.Proofs.ClockStoppedCouplingPowerIntegralAlt
import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.ClockSwitchingAndGeometricCutsAlternate
import Z6.Proofs.ClockTerminalCoefficientCycleTransferV3
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAlt
import Z6.Proofs.ShiftedRunFrequencyTailsOfInputs
import Z6.Proofs.WideBallTraceWordExpansionOfInputs

/-! # `clock_halving_block_discrepancy_bound` -/

public section

namespace Z6

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

/-- The halving blocks apply clock_coupled_integrated_discrepancy_bound on each eligible subinterval. -/
theorem clock_halving_block_discrepancy_bound
    (δ c₀ Ce Cboundary Cb CopAbs : ℝ) (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ (M_B ε ς W P wide : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < Cfixed →
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (h r N : ℕ)
      (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ (a : ℝ), 2 / 3 < a → a < 1 → ∀ mBase ≥ m₀, ∀ j : ℕ,
      ∀ β₀ βs βt : ℝ≥0, β₀ ≤ βs → βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L → flowTime L βt ≤ T - 1 →
        let level := (2 : ℝ) ^ (- (j : ℝ)) * flowLambda L β₀
        flowLambda L βs = level → level / 2 ≤ flowLambda L βt →
        let m : ℕ := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
        let s := flowTime L βs
        let t := flowTime L βt
        IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
          (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
          (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
        |clockIntegralD L s t| ≤ C / (m : ℝ) * |clockIntegralH L s t| +
          (C * (Real.log 2 / 10) * (m : ℝ) ^ (-3 / 2 : ℝ) +
            clockAdmissibleError terms m level) := by
  exact
    have h_positive_two_contact_kernel_and_boundary := @Z6.positive_two_contact_kernel_and_boundary
    have h_joining_pair_moments_and_power_tails := @Z6.joining_pair_moments_and_power_tails
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_attachment_row_marginal_and_loss_bounds := @Z6.attachment_row_marginal_and_loss_bounds
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_wide_ball_operator_tail := @Z6.wide_ball_operator_tail
    have h_wide_ball_operator_profile := @Z6.wide_ball_operator_profile
    have h_compressed_two_frequency_marked_kernel := @Z6.compressed_two_frequency_marked_kernel
    have h_leading_marked_trace_word := @Z6.leading_marked_trace_word
    have h_volume_marked_frequency_change := @Z6.volume_marked_frequency_change
    have h_capped_cycle_excluded_even_shapes := @Z6.capped_cycle_excluded_even_shapes
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles
    have h_finite_decorated_cycle_catalogue_bounds := @Z6.finite_decorated_cycle_catalogue_bounds
    have h_cutoff_cycle_positive_sandwich := @Z6.cutoff_cycle_positive_sandwich
    have h_alternating_marked_trace_profiles := @Z6.alternating_marked_trace_profiles
    have h_decorated_cycle_clock_law := @Z6.decorated_cycle_clock_law
    have h_clock_analytic_error_transfer := @Z6.clock_analytic_error_transfer
    have h_clock_closure_cut_cycle_identification := @Z6.clock_closure_cut_cycle_identification
    have h_clock_segment_cut_even_rank_decomposition := @Z6.clock_segment_cut_even_rank_decomposition
    have h_clock_switching_and_geometric_cuts := @Z6.clock_switching_and_geometric_cuts
    have h_clock_filtered_radial_inverse_power_bound := @Z6.clock_filtered_radial_inverse_power_bound
    have h_clock_radial_profile_pushforward_integral := @Z6.clock_radial_profile_pushforward_integral.{0}
    have h_clock_finite_resolvent_variance_coefficient := @Z6.clock_finite_resolvent_variance_coefficient
    have h_clock_filter_radial_product_identities := @Z6.clock_filter_radial_product_identities
    have h_clock_stopped_scale_consequences := @Z6.clock_stopped_scale_consequences
    have h_clock_geometric_filter_binomial_mass := @Z6.clock_geometric_filter_binomial_mass
    have h_clock_seed_H_le_positive_closure := @Z6.clock_seed_H_le_positive_closure
    have h_clock_admissible_error_operations := @Z6.clock_admissible_error_operations
    have h_clock_exterior_volume_increasing_cap_split := @Z6.clock_exterior_volume_increasing_cap_split
    have h_clock_exterior_volume_tail_by_biased_moment := @Z6.clock_exterior_volume_tail_by_biased_moment
    have h_clock_exterior_displacement_cap_and_tail := @Z6.clock_exterior_displacement_cap_and_tail
    have h_clock_labelled_displacement_polynomial_moment := @Z6.clock_labelled_displacement_polynomial_moment
    have h_clock_biased_cluster_shape_fourth_moment := @Z6.clock_biased_cluster_shape_fourth_moment
    have h_clock_integrated_scalar_transport := @Z6.clock_integrated_scalar_transport
    have h_clock_stopped_masses_and_transport_errors := @Z6.clock_stopped_masses_and_transport_errors
    have h_clock_stopped_coupling_power_integral := @Z6.clock_stopped_coupling_power_integral
    have h_clock_joint_volume_and_clock_derivative := @Z6.clock_joint_volume_and_clock_derivative
    have h_clock_boundary_kernels_filtered_coupling_identity := @Z6.clock_boundary_kernels_filtered_coupling_identity
    have h_clock_filtered_boundary_coefficient_bounds := @Z6.clock_filtered_boundary_coefficient_bounds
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
    have h_clock_even_spectator_dominated_cycle_comparison := @Z6.clock_even_spectator_dominated_cycle_comparison_of_inputs_v2
        (@h_finite_decorated_cycle_catalogue_bounds) (@h_cutoff_cycle_positive_sandwich)
        (@h_alternating_marked_trace_profiles) (@h_two_frequency_marked_cycle_profile)
    have h_clock_filtered_H_mass_via_closure := @Z6.clock_filtered_H_mass_via_closure_of_inputs
        (@h_decorated_cycle_clock_law) (@h_clock_analytic_error_transfer)
        (@h_clock_closure_cut_cycle_identification)
    have h_clock_terminal_coefficient_cycle_transfer := @Z6.clock_terminal_coefficient_cycle_transfer_of_inputs_v3
        (@h_clock_segment_cut_even_rank_decomposition) (@h_decorated_cycle_clock_law)
        (@h_clock_switching_and_geometric_cuts) (@h_clock_analytic_error_transfer)
    have h_clock_finite_resolvent_geometric_model := @Z6.clock_finite_resolvent_geometric_model_of_inputs_v2.{0}
        (@h_clock_terminal_coefficient_cycle_transfer)
        (@h_clock_filtered_radial_inverse_power_bound)
        (@h_clock_radial_profile_pushforward_integral)
    have h_clock_filtered_finite_coefficient_comparison := @Z6.clock_filtered_finite_coefficient_comparison_of_inputs
        (@h_clock_terminal_coefficient_cycle_transfer) (@h_clock_finite_resolvent_geometric_model)
        (@h_clock_closure_cut_cycle_identification) (@h_clock_segment_cut_even_rank_decomposition)
    have h_clock_filtered_closure_volume_variance := @Z6.clock_filtered_closure_volume_variance_of_inputs_v2.{0}
        (@h_clock_filtered_finite_coefficient_comparison)
        (@h_clock_finite_resolvent_variance_coefficient) (@h_clock_filter_radial_product_identities)
        (@h_clock_filtered_radial_inverse_power_bound)
        (@h_clock_radial_profile_pushforward_integral) (@h_clock_stopped_scale_consequences)
        (@h_clock_geometric_filter_binomial_mass)
    have h_clock_filtered_scalar_mass_and_volume_clock_variance := @Z6.clock_filtered_scalar_mass_and_volume_clock_variance_of_inputs_v2
        (@h_clock_filtered_H_mass_via_closure) (@h_clock_filtered_closure_volume_variance)
    have h_clock_filtered_volume_clock_cauchy_schwarz := @Z6.clock_filtered_volume_clock_cauchy_schwarz_of_inputs
        (@h_clock_filtered_scalar_mass_and_volume_clock_variance)
        (@h_clock_seed_H_le_positive_closure) (@h_clock_geometric_filter_binomial_mass)
        (@h_clock_admissible_error_operations)
    have h_clock_filtered_spectator_diagonal_profile := @Z6.clock_filtered_spectator_diagonal_profile_of_inputs_v2
        (@h_clock_even_spectator_dominated_cycle_comparison) (@h_decorated_cycle_clock_law)
        (@h_clock_analytic_error_transfer) (@h_alternating_marked_trace_profiles)
    have h_clock_filtered_dominated_spectator_bound := @Z6.clock_filtered_dominated_spectator_bound_of_inputs.{0}
        (@h_clock_filtered_spectator_diagonal_profile) (@h_alternating_marked_trace_profiles)
        (@h_clock_radial_profile_pushforward_integral)
        (@h_clock_filtered_radial_inverse_power_bound)
    have h_clock_filtered_exterior_volume_and_displacement := @Z6.clock_filtered_exterior_volume_and_displacement_of_inputs
        (@h_clock_filtered_dominated_spectator_bound)
        (@h_clock_exterior_volume_increasing_cap_split)
        (@h_clock_exterior_volume_tail_by_biased_moment)
        (@h_clock_exterior_displacement_cap_and_tail)
        (@h_clock_labelled_displacement_polynomial_moment)
        (@h_clock_biased_cluster_shape_fourth_moment) (@h_clock_stopped_scale_consequences)
        (@h_stopped_normalized_volume_moments) (@h_clock_geometric_filter_binomial_mass)
    have h_clock_filtered_integrated_transport_identity := @Z6.clock_filtered_integrated_transport_identity_of_inputs_v2
        (@h_clock_integrated_scalar_transport) (@h_clock_analytic_error_transfer)
        (@h_clock_filter_radial_product_identities) (@h_clock_filtered_radial_inverse_power_bound)
    have h_clock_geometric_derivative_and_integrated_correction := @Z6.clock_geometric_derivative_and_integrated_correction_of_inputs
        (@h_clock_stopped_masses_and_transport_errors) (@h_clock_stopped_scale_consequences)
        (@h_clock_stopped_coupling_power_integral)
    have h_clock_coupled_integrated_discrepancy_bound := @Z6.clock_coupled_integrated_discrepancy_bound_of_inputs_v2
        (@h_clock_filtered_volume_clock_cauchy_schwarz)
        (@h_clock_filtered_exterior_volume_and_displacement)
        (@h_clock_filtered_integrated_transport_identity) (@h_clock_integrated_scalar_transport)
        (@h_clock_joint_volume_and_clock_derivative)
        (@h_clock_geometric_derivative_and_integrated_correction)
        (@h_clock_boundary_kernels_filtered_coupling_identity)
        (@h_clock_filtered_boundary_coefficient_bounds) (@h_clock_admissible_error_operations)
    @Z6.clock_halving_block_discrepancy_bound_of_inputs
        (@h_clock_coupled_integrated_discrepancy_bound) δ c₀ Ce Cboundary Cb CopAbs rankMax K K' q
        hq hrank hδ hc₀ hc₀₁

end Z6
