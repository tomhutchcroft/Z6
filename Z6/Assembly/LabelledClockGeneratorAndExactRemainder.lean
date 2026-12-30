module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Assembly.AdditiveWeightedExteriorDomainChange
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ClockGeneratorRawVolumeEquation
import Z6.Assembly.CollapsedPathDomainChangeTailBounds
import Z6.Assembly.DeficitPathExteriorRootPivotalTail
import Z6.Assembly.DeficitPathSwitchingWeightBelowPivotalCap
import Z6.Assembly.DeletionLossAttachmentBounds
import Z6.Assembly.ExactPositiveDeficitPathHierarchy
import Z6.Assembly.ExteriorDeletionLossNonneg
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
import Z6.Proofs.ClockRankOneAttachmentAndPairErrors
import Z6.Proofs.ClockScalarAndVolumeMergerGenerator
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import Z6.Proofs.FiniteDeficitPathPairTestSumV2
import Z6.Proofs.FixedVolumeMarkPairContactLossBound
import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDS
import Z6.Proofs.LabelledClockGeneratorAndExactRemainderFVI
import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFvi
import Z6.Proofs.MarkedPairDeletionSquareBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBoundAlt
import Z6.Proofs.MarkedPairSameEndDeletionProductBound
import Z6.Proofs.MarkedPathDomainChangeCapAndTailsV2
import Z6.Proofs.MarkedPathRootResidualAfterClosingV3
import Z6.Proofs.MixedReturnVolumeMarkTruncation
import Z6.Proofs.PairSecondDeletionVolumeTruncation
import Z6.Proofs.PositivePairForcingBounds
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAlt
import Z6.Proofs.UniformDeficitPathErrorReduction

/-! # `labelled_clock_generator_and_exact_remainder` -/

public section

namespace Z6

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace

/-- Use positive subcritical intensity for the normalizations U₃ and a_β, as in the scalar generator.
The test is one fixed function of N. The exact remainder is a witness tied to both the derivative
and the raw labelled terms. -/
theorem labelled_clock_generator_and_exact_remainder
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let e : (Fin 6 → ℤ) → ℂ := fun z => mFourier z θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let U₃ := cycleUnitU L β 3
    let a := switchingFactor L β
    ∃ hθ : torusFreqNorm θ * corrLength L β ≤ 1,
      0 < chiReal L β * phi L β θ ∧ 0 < a ∧ 0 < U₃ ∧
      (∀ z, e z = Complex.exp (Complex.I * (inner ℝ k (latticeEuclid z) : ℝ))) ∧
      DifferentiableWithinAt ℝ logTau (Set.Ici 0) β ∧
      (∀ ψ ∈ [φ, clockGeneratorTest φ],
        (Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
            (Fin 6 → ℤ) × (Fin 6 → ℤ) => e (p.2.2.2 - p.2.2.1) * ψ p.2.1)
          (clockLabelledMeasure L β)) ∧
        labelledPhasedClockH L β θ ψ = clockLabelledH L β e ψ) ∧
      Integrable (fun p : ℕ × ℕ × (Fin 6 → ℤ) =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
        (F18.sourceLaw L β) ∧
      let Λ := (logTwoPointFourierDeriv L β θ hθ : ℂ)
      ∃ R : ℂ,
        HasDerivWithinAt μ
          (2 * Λ * μ β + (a : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
            (U₃ : ℂ) * clockPhasedSource L β φ k + R) (Set.Ici 0) β ∧
        R = labelledAttachmentX L β e φ + labelledAttachmentY L β e φ -
          2 * Λ * clockLabelledH L β e φ - labelledDomainLoss L β e φ +
          labelledInternalOpening L β e φ := by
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
    have h_labelled_clock_finite_volume_generator_identity := @Z6.labelled_clock_finite_volume_generator_identity_of_inputs
        (@h_clock_scalar_and_volume_merger_generator)
    have h_labelled_clock_lattice_integral_and_derivative := @Z6.labelled_clock_lattice_integral_and_derivative_of_inputs
        (@h_labelled_clock_finite_volume_generator_identity)
    @Z6.labelled_clock_generator_and_exact_remainder_of_inputs_v3
        (@h_labelled_clock_finite_volume_generator_identity)
        (@h_labelled_clock_lattice_integral_and_derivative) L hL β hβpos hβ k hk φ hφ

end Z6
