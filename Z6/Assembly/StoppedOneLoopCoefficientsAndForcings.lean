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
public import Z6.Defs.Sec2
public import Z6.Foundations.FlowVariables
import Z6.Assembly.AdditiveWeightedExteriorDomainChange
import Z6.Assembly.AlternatingMarkedTraceProfiles
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.CollapsedPathDomainChangeTailBounds
import Z6.Assembly.CurvatureIdentity
import Z6.Assembly.DeficitPathExteriorRootPivotalTail
import Z6.Assembly.DeficitPathSwitchingWeightBelowPivotalCap
import Z6.Assembly.DeletionLossAttachmentBounds
import Z6.Assembly.ExactForcingIdentities
import Z6.Assembly.ExactPositiveDeficitPathHierarchy
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.FiniteDecoratedCycleCatalogueBounds
import Z6.Assembly.FinitePositiveRankHierarchy
import Z6.Assembly.FiniteRankPathDeficitCrudeAndWeightedBounds
import Z6.Assembly.FixedRankScalarCycleLaws
import Z6.Assembly.FixedRankSpatialCycleLaws
import Z6.Assembly.InitialNormalizedPathDeficitPolynomialBound
import Z6.Assembly.IntegratedActiveVarianceBound
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.LabelledParityExchange
import Z6.Assembly.MarkedMixedEndPairForcingBound
import Z6.Assembly.MarkedPairDeficitDeletionForcing
import Z6.Assembly.MarkedSameEndPairForcingBound
import Z6.Assembly.MomentGenerator
import Z6.Assembly.NormalizedSpatialPathDeficitEquation
import Z6.Assembly.OneLoopLossConstantsRationalValues
import Z6.Assembly.PairDeletionSquareLeMarkedContactLoss
import Z6.Assembly.PathDeficitFamiliesNonnegAndReflection
import Z6.Assembly.PathDeficitsLeClosingCycle
import Z6.Assembly.PathErrorMajorantsAfterTruncationChoiceOfInputs
import Z6.Assembly.PathSwitchingCollapseIdentity
import Z6.Assembly.PhasedAttachmentDeletionLossBound
import Z6.Assembly.PivotalPairAllPowerTail
import Z6.Assembly.PolynomialTestsOfOneAndTwoContacts
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.StoppedAttachmentAndFourierConcentration
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.TruncatePairContactLossVolumeMarks
import Z6.Assembly.TwoEndDeficitAndPathChordBounds
import Z6.Assembly.UniformSpatialMoments
import Z6.Assembly.UnmarkedFirstPairContactLossBound
import Z6.Assembly.UnmarkedMixedReturnGain
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.AxisMarkProfileCurvatureInterpolationBoundV2
import Z6.Proofs.CappedClosingCycleParityBoundAlt
import Z6.Proofs.CappedClosingCycleTraceBound
import Z6.Proofs.CappedDeficitPathDomainChangeBoundsAlt
import Z6.Proofs.CappedDeficitPathExteriorRootBoundsV2
import Z6.Proofs.ClosingCycleShapeCapTailV2
import Z6.Proofs.ClosingCycleWithShapeWeightBoundOfInputsA272
import Z6.Proofs.DoubleMarkCycleSwitching
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import Z6.Proofs.FiniteDeficitPathPairTestSumV2
import Z6.Proofs.FiniteRankPathDeficitDescentParameterChoiceV2
import Z6.Proofs.FiniteRankPathDescentSourceBounds
import Z6.Proofs.FixedVolumeMarkPairContactLossBound
import Z6.Proofs.IncreasingDistinctClusterComparisonAlt
import Z6.Proofs.LargeOddRankPathBoundaryBoundV2
import Z6.Proofs.MarkedPairDeletionSquareBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBoundAlt
import Z6.Proofs.MarkedPairSameEndDeletionProductBound
import Z6.Proofs.MarkedPathDomainChangeCapAndTailsV2
import Z6.Proofs.MarkedPathRootResidualAfterClosingV3
import Z6.Proofs.MixedReturnVolumeMarkTruncation
import Z6.Proofs.NormalizedScalarPathDeficitEquations
import Z6.Proofs.PairSecondDeletionVolumeTruncation
import Z6.Proofs.PathDescentStationaryIdentities
import Z6.Proofs.PositivePairForcingBounds
import Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Proofs.ScalarAndMarkedPathDeficitDescentBound
import Z6.Proofs.SecondMomentAndSpatialPathDeficitDescentBound
import Z6.Proofs.SpatialForcingFromMarkConcentrationV2
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcingsV2
import Z6.Proofs.StoppedOneLoopLossCoefficientBoundsV3
import Z6.Proofs.StoppedOneLoopScalarForcingBounds
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAlt
import Z6.Proofs.UniformDeficitPathErrorReduction
import Z6.Proofs.UniformFiniteRankPathDeficitDescentV2

/-! # `stopped_one_loop_coefficients_and_forcings` -/

public section

namespace Z6

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open Classical

/-- The joint estimate uses stopped_one_loop_loss_coefficient_bounds and
stopped_one_loop_scalar_forcing_bounds. -/
theorem stopped_one_loop_coefficients_and_forcings (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ M c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      EntryStrictVariance Cvar L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        (
          let U := cycleUnitU L β 2
          let ζ := zetaReal L β
          let P := (lossP L β).toReal
          let Q := lossQ L β
          let P₂ := (lossP2 L β).toReal
          let A := markedPathDeficit L β 1 0
          let H₂ := secondMomentPathDeficit L β 1
          let r₂ := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
          lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧ Summable r₂ ∧
          ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧
          ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
          |P / U - 1| + |Q / U - 1| + |P₂ / (U * ζ) - 3 / 2| +
            |A / (U * ζ) - 1 / 4| + |H₂ / (U * ζ) - 3 / 2| < ε ∧
          |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε ∧
          |(P + 2 * Q) / U - 3| < ε ∧
          |(3 * P₂ + 6 * (A + H₂)) / (U * ζ) - 15| < ε ∧
          |(∑' z, r₂ z) / (U * xiSqReal L β) - 13 / 2| < ε
        ) ∧
        (
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
          let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
          let V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
          let S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          |gRate L β + 3 * lam| < ε * lam ∧
          |V + 15 * lam| < ε * lam ∧
          |S + (13 / 2) * lam| < ε * lam
        ) := by
  exact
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
    have h_uniform_spatial_moments := @Z6.uniform_spatial_moments
    have h_integrated_active_variance_bound := @Z6.integrated_active_variance_bound
    have h_scale_exponent_lower_bound := @Z6.scale_exponent_lower_bound
    have h_curvature_identity := @Z6.curvature_identity
    have h_exterior_deletion_loss_nonneg := @Z6.exterior_deletion_loss_nonneg
    have h_deficit_path_switching_weight_below_pivotal_cap := @Z6.deficit_path_switching_weight_below_pivotal_cap
    have h_exact_positive_deficit_path_hierarchy := @Z6.exact_positive_deficit_path_hierarchy
    have h_phased_attachment_deletion_loss_bound := @Z6.phased_attachment_deletion_loss_bound
    have h_additive_weighted_exterior_domain_change := @Z6.additive_weighted_exterior_domain_change
    have h_exterior_deficits_nonneg_and_domain_order := @Z6.exterior_deficits_nonneg_and_domain_order
    have h_switching_lemma := @Z6.switching_lemma
    have h_path_switching_collapse_identity := @Z6.path_switching_collapse_identity
    have h_joining_pair_moments_and_power_tails := @Z6.joining_pair_moments_and_power_tails
    have h_two_contact_rerooting_with_inverse_collapsed_volume := @Z6.two_contact_rerooting_with_inverse_collapsed_volume
    have h_polynomial_tests_of_one_and_two_contacts := @Z6.polynomial_tests_of_one_and_two_contacts
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_deficit_path_exterior_root_pivotal_tail := @Z6.deficit_path_exterior_root_pivotal_tail
    have h_collapsed_path_domain_change_tail_bounds := @Z6.collapsed_path_domain_change_tail_bounds
    have h_two_end_deficit_and_path_chord_bounds := @Z6.two_end_deficit_and_path_chord_bounds
    have h_moment_generator := @Z6.moment_generator
    have h_finite_decorated_cycle_catalogue_bounds := @Z6.finite_decorated_cycle_catalogue_bounds
    have h_increasing_distinct_cluster_comparison := @Z6.increasing_distinct_cluster_comparison
    have h_labelled_parity_exchange := @Z6.labelled_parity_exchange
    have h_alternating_marked_trace_profiles := @Z6.alternating_marked_trace_profiles
    have h_double_mark_cycle_switching := @Z6.double_mark_cycle_switching
    have h_path_deficits_le_closing_cycle := @Z6.path_deficits_le_closing_cycle
    have h_fixed_rank_scalar_cycle_laws := @Z6.fixed_rank_scalar_cycle_laws
    have h_path_deficit_families_nonneg_and_reflection := @Z6.path_deficit_families_nonneg_and_reflection
    have h_finite_rank_path_deficit_crude_and_weighted_bounds := @Z6.finite_rank_path_deficit_crude_and_weighted_bounds
    have h_normalized_spatial_path_deficit_equation := @Z6.normalized_spatial_path_deficit_equation
    have h_fixed_rank_spatial_cycle_laws := @Z6.fixed_rank_spatial_cycle_laws
    have h_finite_positive_rank_hierarchy := @Z6.finite_positive_rank_hierarchy
    have h_path_descent_stationary_identities := @Z6.path_descent_stationary_identities
    have h_initial_normalized_path_deficit_polynomial_bound := @Z6.initial_normalized_path_deficit_polynomial_bound
    have h_rank_one_path_deficit_loss_identities := @Z6.rank_one_path_deficit_loss_identities
    have h_one_loop_loss_constants_rational_values := @Z6.one_loop_loss_constants_rational_values
    have h_exact_forcing_identities := @Z6.exact_forcing_identities
    have h_stopped_attachment_and_fourier_concentration := @Z6.stopped_attachment_and_fourier_concentration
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
    have h_axis_mark_profile_curvature_interpolation_bound := @Z6.axis_mark_profile_curvature_interpolation_bound_of_inputs_v2
        (@h_uniform_spatial_moments) (@h_integrated_active_variance_bound)
        (@h_scale_exponent_lower_bound)
    have h_spatial_forcing_from_mark_concentration := @Z6.spatial_forcing_from_mark_concentration_of_inputs_v2
        (@h_curvature_identity) (@h_axis_mark_profile_curvature_interpolation_bound)
        (@h_integrated_active_variance_bound)
    have h_finite_deficit_path_pair_test_sum := @Z6.finite_deficit_path_pair_test_sum_of_inputs_v2
        (@h_positive_pair_forcing_bounds) (@h_exterior_deletion_loss_nonneg)
        (@h_attachment_row_marginal_and_loss_bounds)
    have h_capped_deficit_path_exterior_root_bounds := @Z6.capped_deficit_path_exterior_root_bounds_of_inputs_v2
        (@h_deficit_path_switching_weight_below_pivotal_cap) (@h_finite_deficit_path_pair_test_sum)
        (@h_exact_positive_deficit_path_hierarchy) (@h_exterior_deletion_loss_nonneg)
        (@h_phased_attachment_deletion_loss_bound)
    have h_capped_deficit_path_domain_change_bounds := @Z6.capped_deficit_path_domain_change_bounds_of_inputs
        (@h_additive_weighted_exterior_domain_change)
        (@h_deficit_path_switching_weight_below_pivotal_cap) (@h_finite_deficit_path_pair_test_sum)
        (@h_exterior_deletion_loss_nonneg)
    have h_marked_path_root_residual_after_closing := @Z6.marked_path_root_residual_after_closing_of_inputs_v3
        (@h_exterior_deficits_nonneg_and_domain_order) (@h_switching_lemma)
        (@h_finite_deficit_path_pair_test_sum) (@h_exact_positive_deficit_path_hierarchy)
        (@h_exterior_deletion_loss_nonneg)
    have h_marked_path_domain_change_cap_and_tails := @Z6.marked_path_domain_change_cap_and_tails_of_inputs_v2
        (@h_exterior_deficits_nonneg_and_domain_order) (@h_path_switching_collapse_identity)
        (@h_finite_deficit_path_pair_test_sum) (@h_joining_pair_moments_and_power_tails)
        (@h_two_contact_rerooting_with_inverse_collapsed_volume)
        (@h_polynomial_tests_of_one_and_two_contacts) (@h_additive_weighted_exterior_domain_change)
        (@h_exact_positive_deficit_path_hierarchy) (@h_attachment_row_marginal_and_loss_bounds)
        (@h_stopped_scale_window)
    have h_path_error_majorants_after_truncation_choice := @Z6.path_error_majorants_after_truncation_choice_of_inputs
        (@h_capped_deficit_path_exterior_root_bounds) (@h_capped_deficit_path_domain_change_bounds)
        (@h_marked_path_root_residual_after_closing) (@h_deficit_path_exterior_root_pivotal_tail)
        (@h_collapsed_path_domain_change_tail_bounds) (@h_marked_path_domain_change_cap_and_tails)
        (@h_two_end_deficit_and_path_chord_bounds) (@h_finite_deficit_path_pair_test_sum)
    have h_uniform_deficit_path_error_reduction := @Z6.uniform_deficit_path_error_reduction_of_inputs
        (@h_path_error_majorants_after_truncation_choice) (@h_exact_positive_deficit_path_hierarchy)
    have h_normalized_scalar_path_deficit_equations := @Z6.normalized_scalar_path_deficit_equations_of_inputs
        (@h_exact_positive_deficit_path_hierarchy) (@h_moment_generator)
        (@h_uniform_deficit_path_error_reduction)
    have h_capped_closing_cycle_parity_bound := @Z6.capped_closing_cycle_parity_bound_of_inputs
        (@h_finite_decorated_cycle_catalogue_bounds) (@h_increasing_distinct_cluster_comparison)
        (@h_labelled_parity_exchange)
    have h_capped_closing_cycle_trace_bound := @Z6.capped_closing_cycle_trace_bound_of_inputs
        (@h_alternating_marked_trace_profiles) (@h_capped_closing_cycle_parity_bound)
    have h_closing_cycle_shape_cap_tail := @Z6.closing_cycle_shape_cap_tail_of_inputs_v2
        (@h_double_mark_cycle_switching) (@h_polynomial_tests_of_one_and_two_contacts)
        (@h_capped_closing_cycle_trace_bound)
    have h_closing_cycle_with_shape_weight_bound := @Z6.closing_cycle_with_shape_weight_bound_of_inputs
        (@h_capped_closing_cycle_trace_bound) (@h_closing_cycle_shape_cap_tail)
        (@h_capped_closing_cycle_parity_bound)
    have h_large_odd_rank_path_boundary_bound := @Z6.large_odd_rank_path_boundary_bound_of_inputs_v2
        (@h_path_deficits_le_closing_cycle) (@h_closing_cycle_with_shape_weight_bound)
        (@h_fixed_rank_scalar_cycle_laws) (@h_path_deficit_families_nonneg_and_reflection)
    have h_finite_rank_path_descent_source_bounds := @Z6.finite_rank_path_descent_source_bounds_of_inputs_v2
        (@h_finite_rank_path_deficit_crude_and_weighted_bounds) (@h_stopped_scale_window)
        (@h_normalized_scalar_path_deficit_equations) (@h_normalized_spatial_path_deficit_equation)
        (@h_fixed_rank_scalar_cycle_laws) (@h_fixed_rank_spatial_cycle_laws)
        (@h_large_odd_rank_path_boundary_bound)
    have h_scalar_and_marked_path_deficit_descent_bound := @Z6.scalar_and_marked_path_deficit_descent_bound_of_inputs
        (@h_finite_rank_path_descent_source_bounds) (@h_large_odd_rank_path_boundary_bound)
        (@h_finite_positive_rank_hierarchy) (@h_path_descent_stationary_identities)
        (@h_initial_normalized_path_deficit_polynomial_bound) (@h_stopped_scale_window)
    have h_second_moment_and_spatial_path_deficit_descent_bound := @Z6.second_moment_and_spatial_path_deficit_descent_bound_of_inputs
        (@h_scalar_and_marked_path_deficit_descent_bound) (@h_large_odd_rank_path_boundary_bound)
        (@h_finite_rank_path_descent_source_bounds) (@h_finite_positive_rank_hierarchy)
        (@h_path_descent_stationary_identities)
        (@h_initial_normalized_path_deficit_polynomial_bound)
    have h_finite_rank_path_deficit_descent_parameter_choice := @Z6.finite_rank_path_deficit_descent_parameter_choice_of_inputs_v2
        (@h_second_moment_and_spatial_path_deficit_descent_bound)
        (@h_scalar_and_marked_path_deficit_descent_bound) (@h_stopped_scale_window)
    have h_uniform_finite_rank_path_deficit_descent := @Z6.uniform_finite_rank_path_deficit_descent_of_inputs_v2
        (@h_finite_rank_path_deficit_descent_parameter_choice)
    have h_stopped_one_loop_loss_coefficient_bounds := @Z6.stopped_one_loop_loss_coefficient_bounds_of_inputs_v3
        (@h_fixed_rank_scalar_cycle_laws) (@h_fixed_rank_spatial_cycle_laws)
        (@h_uniform_finite_rank_path_deficit_descent) (@h_rank_one_path_deficit_loss_identities)
        (@h_one_loop_loss_constants_rational_values)
    have h_stopped_one_loop_scalar_forcing_bounds := @Z6.stopped_one_loop_scalar_forcing_bounds_of_inputs
        (@h_stopped_one_loop_loss_coefficient_bounds) (@h_exact_forcing_identities)
        (@h_stopped_attachment_and_fourier_concentration)
        (@h_spatial_forcing_from_mark_concentration)
    @Z6.stopped_one_loop_coefficients_and_forcings_of_inputs_v2
        (@h_stopped_one_loop_loss_coefficient_bounds) (@h_stopped_one_loop_scalar_forcing_bounds)
        Cboundary hCboundary Cb CopAbs δ M c₀ Cvar K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow
        rowPower rowWidth

end Z6
