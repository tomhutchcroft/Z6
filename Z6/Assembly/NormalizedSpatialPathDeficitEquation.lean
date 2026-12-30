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
import Z6.Assembly.AdditiveWeightedExteriorDomainChange
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.CollapsedPathDomainChangeTailBounds
import Z6.Assembly.CycleRayleighRateCurvature
import Z6.Assembly.DeficitPathExteriorRootPivotalTail
import Z6.Assembly.DeficitPathSwitchingWeightBelowPivotalCap
import Z6.Assembly.DeletionLossAttachmentBounds
import Z6.Assembly.ExactPositiveDeficitPathHierarchy
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.MarkedMixedEndPairForcingBound
import Z6.Assembly.MarkedPairDeficitDeletionForcing
import Z6.Assembly.MarkedSameEndPairForcingBound
import Z6.Assembly.MomentGenerator
import Z6.Assembly.PairDeletionSquareLeMarkedContactLoss
import Z6.Assembly.PathDeficitFamiliesNonnegAndReflection
import Z6.Assembly.PathErrorMajorantsAfterTruncationChoiceOfInputs
import Z6.Assembly.PathSwitchingCollapseIdentity
import Z6.Assembly.PhasedAttachmentDeletionLossBound
import Z6.Assembly.PhasedPathRemainderTermDerivativeBounds
import Z6.Assembly.PivotalPairAllPowerTail
import Z6.Assembly.PolynomialTestsOfOneAndTwoContacts
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.TruncatePairContactLossVolumeMarks
import Z6.Assembly.TwoEndDeficitAndPathChordBounds
import Z6.Assembly.UnmarkedFirstPairContactLossBound
import Z6.Assembly.UnmarkedMixedReturnGain
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.CappedDeficitPathDomainChangeBoundsAlt
import Z6.Proofs.CappedDeficitPathExteriorRootBoundsV2
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import Z6.Proofs.FiniteDeficitPathPairTestSumV2
import Z6.Proofs.FixedVolumeMarkPairContactLossBound
import Z6.Proofs.MarkedPairDeletionSquareBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBoundAlt
import Z6.Proofs.MarkedPairSameEndDeletionProductBound
import Z6.Proofs.MarkedPathDomainChangeCapAndTailsV2
import Z6.Proofs.MarkedPathRootResidualAfterClosingV3
import Z6.Proofs.MixedReturnVolumeMarkTruncation
import Z6.Proofs.NormalizedScalarPathDeficitEquations
import Z6.Proofs.NormalizedSpatialPathDeficitEquation
import Z6.Proofs.PairSecondDeletionVolumeTruncation
import Z6.Proofs.PhasedPathRemainderCurvatureBound
import Z6.Proofs.PhasedPathRemainderSpatialBounds
import Z6.Proofs.PositivePairForcingBounds
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAlt
import Z6.Proofs.UniformDeficitPathErrorReduction

/-! # `normalized_spatial_path_deficit_equation` -/

public section

namespace Z6

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

/-- The coefficient of the scalar path uses the curvature at physical frequency zero.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in the
continuation. The exponent is chosen before `M`, `τe₀` and the later constants, so it does not
depend on them. -/
theorem normalized_spatial_path_deficit_equation (nMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (n : ℕ) [NeZero n], n ≤ nMax →
        let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β
        let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
        let hξ (b : ℝ) (r : ℕ) [NeZero r] := spatialPathDeficitCoeff L b.toNNReal r
        let u := uRate L β
        let eξ := timeDeriv L (fun b => hξ b n) β + (a + 1 + u) * hξ β n -
          (((n : ℝ) + 2) * hξ β (n + 1) + spatialCycleCoeff L β (n + 2) 1 +
            2 * (1 + u) * h β n)
        DifferentiableAt ℝ (fun b => hξ b n) (β : ℝ) ∧
        ContDiffAt ℝ 2 (phasedCycleSum L β (n + 2) 1) 0 ∧
        |eξ| ≤ C * flowLambda L β ^ c := by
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
    have h_phased_path_remainder_term_derivative_bounds := @Z6.phased_path_remainder_term_derivative_bounds
    have h_path_deficit_families_nonneg_and_reflection := @Z6.path_deficit_families_nonneg_and_reflection
    have h_cycle_rayleigh_rate_curvature := @Z6.cycle_rayleigh_rate_curvature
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
    have h_phased_path_remainder_curvature_bound := @Z6.phased_path_remainder_curvature_bound_of_inputs
        (@h_uniform_deficit_path_error_reduction) (@h_phased_path_remainder_term_derivative_bounds)
    have h_phased_path_remainder_spatial_bounds := @Z6.phased_path_remainder_spatial_bounds_of_inputs
        (@h_phased_path_remainder_term_derivative_bounds) (@h_phased_path_remainder_curvature_bound)
    @Z6.normalized_spatial_path_deficit_equation_of_inputs
        (@h_exact_positive_deficit_path_hierarchy) (@h_path_deficit_families_nonneg_and_reflection)
        (@h_normalized_scalar_path_deficit_equations) (@h_phased_path_remainder_spatial_bounds)
        (@h_cycle_rayleigh_rate_curvature) nMax Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay
        rowWindow rowPower rowWidth

end Z6
