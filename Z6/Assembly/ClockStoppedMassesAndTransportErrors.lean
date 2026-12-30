module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.FlowVariables
import Z6.Assembly.AdditiveWeightedExteriorDomainChange
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ClockGeneratorRawVolumeEquation
import Z6.Assembly.ClockStoppedHMassBound
import Z6.Assembly.ClockStoppedMMassBoundOfInputs
import Z6.Assembly.CollapsedPathDomainChangeTailBounds
import Z6.Assembly.DeficitPathExteriorRootPivotalTail
import Z6.Assembly.DeficitPathSwitchingWeightBelowPivotalCap
import Z6.Assembly.DeletionLossAttachmentBounds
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
import Z6.Assembly.ExactForcingIdentities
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
import Z6.Assembly.ScalarEvolution
import Z6.Assembly.StoppedAttachmentAndFourierConcentration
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
import Z6.Proofs.ClockStoppedMassesAndTransportErrors
import Z6.Proofs.ClockStoppedScalarTransport
import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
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
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAlt
import Z6.Proofs.UniformDeficitPathErrorReduction

/-! # `clock_stopped_masses_and_transport_errors` -/

public section

namespace Z6

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

/-- H is bounded through T and M through T-1. On the shorter window, the same transport residuals have
a direct power bound.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in the
continuation. The error exponent is chosen before `τe₀` and the later constants, so it does not
depend on them. -/
theorem clock_stopped_masses_and_transport_errors (Cb CopAbs : ℝ) (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 ∧
        (flowTime L β ≤ T - 1 →
          clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C ∧
          ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
            let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
            let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
            let ez := clockTest (clockScale L β) z
            let lam := flowLambda L β
            DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
            DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
            Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
            ∃ ρ₁ ρ₂ : ℝ,
              timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
                2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
              timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
                2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
              |ρ₁| ≤ C * lam ^ c ∧ |ρ₂| ≤ C * lam ^ c) := by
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
    have h_exact_forcing_identities := @Z6.exact_forcing_identities
    have h_stopped_attachment_and_fourier_concentration := @Z6.stopped_attachment_and_fourier_concentration
    have h_scalar_evolution := @Z6.scalar_evolution
    have h_clock_stopped_scale_consequences := @Z6.clock_stopped_scale_consequences
    have h_entry_early_analytic_estimates := @Z6.entry_early_analytic_estimates
    have h_entry_strict_variance_bounded_moments_and_quantitative_profiles := @Z6.entry_strict_variance_bounded_moments_and_quantitative_profiles
    have h_clock_stopped_H_mass_bound := @Z6.clock_stopped_H_mass_bound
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
    have h_clock_stopped_M_mass_bound := @Z6.clock_stopped_M_mass_bound_of_inputs
        (@h_exact_forcing_identities) (@h_stopped_attachment_and_fourier_concentration)
        (@h_scalar_evolution) (@h_clock_stopped_scale_consequences)
        (@h_clock_scalar_and_volume_merger_generator) (@h_entry_coarse_early_regime)
        (@h_entry_early_analytic_estimates)
        (@h_entry_strict_variance_bounded_moments_and_quantitative_profiles)
    have h_clock_stopped_scalar_transport := @Z6.clock_stopped_scalar_transport_of_inputs
        (@h_clock_scalar_and_volume_merger_generator) (@h_clock_stopped_scale_consequences)
    @Z6.clock_stopped_masses_and_transport_errors_of_inputs (@h_clock_stopped_H_mass_bound)
        (@h_clock_stopped_M_mass_bound) (@h_clock_stopped_scalar_transport) Cb CopAbs δ M_B c₀ Ce K
        K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
