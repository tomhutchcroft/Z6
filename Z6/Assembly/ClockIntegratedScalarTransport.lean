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
import Z6.Assembly.AdditiveWeightedExteriorDomainChange
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ClockGeneratorRawVolumeEquation
import Z6.Assembly.ClockGeometricCutRemainderRecursion
import Z6.Assembly.ClockStationarySolutionsAndBoundaryKernels
import Z6.Assembly.ClockStoppedMassesAndTransportErrors
import Z6.Assembly.CollapsedPathDomainChangeTailBounds
import Z6.Assembly.DecoratedCycleClockLaw
import Z6.Assembly.DeficitPathExteriorRootPivotalTail
import Z6.Assembly.DeficitPathSwitchingWeightBelowPivotalCap
import Z6.Assembly.DeletionLossAttachmentBounds
import Z6.Assembly.ExactPositiveDeficitPathHierarchy
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.FiniteDecoratedCycleCatalogueBounds
import Z6.Assembly.FixedRankScalarCycleLaws
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.MarkedMixedEndPairForcingBound
import Z6.Assembly.MarkedPairDeficitDeletionForcing
import Z6.Assembly.MarkedSameEndPairForcingBound
import Z6.Assembly.PairDeletionSquareLeMarkedContactLoss
import Z6.Assembly.PathErrorMajorantsAfterTruncationChoiceOfInputs
import Z6.Assembly.PathSwitchingCollapseIdentity
import Z6.Assembly.PhasedAttachmentDeletionLossBound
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
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.CappedDeficitPathDomainChangeBoundsAlt
import Z6.Proofs.CappedDeficitPathExteriorRootBoundsV2
import Z6.Proofs.ClockGeneratorFixedSeedExteriorDerivative
import Z6.Proofs.ClockGeneratorInternalBondBoundAlt
import Z6.Proofs.ClockGeneratorLatticeIntegralIdentities
import Z6.Proofs.ClockGeneratorNormalizedErrorBound
import Z6.Proofs.ClockGeneratorSeedMergerTermsAlt
import Z6.Proofs.ClockGeometricFiniteCut
import Z6.Proofs.ClockIntegratedScalarTransportV2
import Z6.Proofs.ClockIntegratedTransportOdeError
import Z6.Proofs.ClockNormalizedHomogeneousBoundaryKernels
import Z6.Proofs.ClockOrderedContactSwitchingAlt
import Z6.Proofs.ClockRadialProfilePushforwardIntegral
import Z6.Proofs.ClockRankOneAttachmentAndPairErrors
import Z6.Proofs.ClockScalarAndVolumeMergerGenerator
import Z6.Proofs.ClockStoppedCouplingPowerIntegralAlt
import Z6.Proofs.ClockStoppedScalarTransport
import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.ClockTransportIntegralsContDiffNearZero
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import Z6.Proofs.FiniteDeficitPathPairTestSumV2
import Z6.Proofs.FixedVolumeMarkPairContactLossBound
import Z6.Proofs.MarkedPairDeletionSquareBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBoundAlt
import Z6.Proofs.MarkedPairSameEndDeletionProductBound
import Z6.Proofs.MarkedPathDomainChangeCapAndTailsV2
import Z6.Proofs.MarkedPathRootResidualAfterClosingV3
import Z6.Proofs.MixedReturnVolumeMarkTruncation
import Z6.Proofs.PairSecondDeletionVolumeTruncation
import Z6.Proofs.PositivePairForcingBounds
import Z6.Proofs.StoppedClockCycleSourceProfileV2
import Z6.Proofs.StoppedClockScalarSourcesProfileAlt
import Z6.Proofs.StoppedClockVolumeSourceExteriorMarkProfileV2
import Z6.Proofs.StoppedClockVolumeSourceSeedMarkProfileV2
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAlt
import Z6.Proofs.UniformDeficitPathErrorReduction

/-! # `clock_integrated_scalar_transport` -/

public section

namespace Z6

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

/-- The integrated transport formula uses clock_integrated_transport_ode_error. -/
theorem clock_integrated_scalar_transport (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
        let m (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
        let JH (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
        let JM (z : ℝ) := F18.weightedTimeIntegral L s t (m z)
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          DifferentiableAt ℝ JH z ∧ DifferentiableAt ℝ K₁ z ∧
          |JH z - K₁ z * JH 0| ≤ C * z * flowLambda L βs ^ c ∧
          |JM z - K₂ z * JM 0| ≤ C * z * flowLambda L βs ^ c ∧
          |deriv JH z - deriv K₁ z * JH 0| ≤ C * flowLambda L βs ^ c := by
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
    have h_box_truncation := @Z6.box_truncation
    have h_subcritical_uniform_integrability := @Z6.subcritical_uniform_integrability
    have h_clock_generator_internal_bond_bound := @Z6.clock_generator_internal_bond_bound
    have h_clock_generator_raw_volume_equation := @Z6.clock_generator_raw_volume_equation
    have h_clock_generator_seed_merger_terms := @Z6.clock_generator_seed_merger_terms
    have h_clock_generator_fixed_seed_exterior_derivative := @Z6.clock_generator_fixed_seed_exterior_derivative
    have h_clock_stopped_scale_consequences := @Z6.clock_stopped_scale_consequences
    have h_clock_geometric_finite_cut := @Z6.clock_geometric_finite_cut
    have h_clock_ordered_contact_switching := @Z6.clock_ordered_contact_switching
    have h_fixed_rank_scalar_cycle_laws := @Z6.fixed_rank_scalar_cycle_laws
    have h_clock_geometric_cut_remainder_recursion := @Z6.clock_geometric_cut_remainder_recursion
    have h_decorated_cycle_clock_law := @Z6.decorated_cycle_clock_law
    have h_clock_radial_profile_pushforward_integral := @Z6.clock_radial_profile_pushforward_integral.{0}
    have h_finite_decorated_cycle_catalogue_bounds := @Z6.finite_decorated_cycle_catalogue_bounds
    have h_clock_stopped_masses_and_transport_errors := @Z6.clock_stopped_masses_and_transport_errors
    have h_clock_stationary_solutions_and_boundary_kernels := @Z6.clock_stationary_solutions_and_boundary_kernels
    have h_clock_stopped_coupling_power_integral := @Z6.clock_stopped_coupling_power_integral
    have h_clock_transport_integrals_contDiff_near_zero := @Z6.clock_transport_integrals_contDiff_near_zero
    have h_clock_normalized_homogeneous_boundary_kernels := @Z6.clock_normalized_homogeneous_boundary_kernels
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
    have h_clock_generator_lattice_integral_identities := @Z6.clock_generator_lattice_integral_identities_of_inputs
        (@h_box_truncation) (@h_subcritical_uniform_integrability)
    have h_clock_rank_one_attachment_and_pair_errors := @Z6.clock_rank_one_attachment_and_pair_errors_of_inputs
        (@h_uniform_deficit_path_error_reduction) (@h_two_end_deficit_and_path_chord_bounds)
    have h_clock_generator_normalized_error_bound := @Z6.clock_generator_normalized_error_bound_of_inputs
        (@h_clock_rank_one_attachment_and_pair_errors) (@h_clock_generator_internal_bond_bound)
        (@h_clock_generator_raw_volume_equation)
    have h_clock_scalar_and_volume_merger_generator := @Z6.clock_scalar_and_volume_merger_generator_of_inputs
        (@h_clock_generator_seed_merger_terms) (@h_clock_generator_fixed_seed_exterior_derivative)
        (@h_clock_generator_internal_bond_bound) (@h_clock_generator_raw_volume_equation)
        (@h_clock_generator_lattice_integral_identities) (@h_clock_generator_normalized_error_bound)
    have h_clock_stopped_scalar_transport := @Z6.clock_stopped_scalar_transport_of_inputs
        (@h_clock_scalar_and_volume_merger_generator) (@h_clock_stopped_scale_consequences)
    have h_stopped_clock_cycle_source_profile := @Z6.stopped_clock_cycle_source_profile_of_inputs_v2.{0}
        (@h_clock_geometric_finite_cut) (@h_clock_ordered_contact_switching)
        (@h_fixed_rank_scalar_cycle_laws) (@h_clock_geometric_cut_remainder_recursion)
        (@h_decorated_cycle_clock_law) (@h_clock_radial_profile_pushforward_integral)
    have h_stopped_clock_volume_source_exterior_mark_profile := @Z6.stopped_clock_volume_source_exterior_mark_profile_of_inputs_v2.{0}
        (@h_clock_geometric_finite_cut) (@h_clock_geometric_cut_remainder_recursion)
        (@h_fixed_rank_scalar_cycle_laws) (@h_decorated_cycle_clock_law)
        (@h_clock_radial_profile_pushforward_integral) (@h_clock_ordered_contact_switching)
    have h_stopped_clock_volume_source_seed_mark_profile := @Z6.stopped_clock_volume_source_seed_mark_profile_of_inputs_v2.{0}
        (@h_clock_ordered_contact_switching) (@h_clock_geometric_finite_cut)
        (@h_clock_geometric_cut_remainder_recursion) (@h_fixed_rank_scalar_cycle_laws)
        (@h_finite_decorated_cycle_catalogue_bounds) (@h_decorated_cycle_clock_law)
        (@h_clock_radial_profile_pushforward_integral)
    have h_stopped_clock_scalar_sources_profile := @Z6.stopped_clock_scalar_sources_profile_of_inputs
        (@h_stopped_clock_cycle_source_profile)
        (@h_stopped_clock_volume_source_exterior_mark_profile)
        (@h_stopped_clock_volume_source_seed_mark_profile)
    have h_clock_integrated_transport_ode_error := @Z6.clock_integrated_transport_ode_error_of_inputs
        (@h_clock_stopped_scalar_transport) (@h_clock_stopped_masses_and_transport_errors)
        (@h_stopped_clock_scalar_sources_profile)
        (@h_clock_stationary_solutions_and_boundary_kernels) (@h_clock_stopped_scale_consequences)
        (@h_clock_stopped_coupling_power_integral)
    @Z6.clock_integrated_scalar_transport_of_inputs_v2 (@h_clock_integrated_transport_ode_error)
        (@h_clock_transport_integrals_contDiff_near_zero)
        (@h_clock_stationary_solutions_and_boundary_kernels)
        (@h_clock_normalized_homogeneous_boundary_kernels) Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq
        Ce Cboundary rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
