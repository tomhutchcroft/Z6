module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Assembly.EndpointAndFourierEnergyFeedback
import Z6.Assembly.EntryAnalyticInitialPolynomialBoundsAndTimeMargins
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseScalarReciprocalAndAttachmentProfiles
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryEarlyPivotalCutAndPositiveSource
import Z6.Assembly.EntryEarlyRowsBoundaryAndMixedReturnOfInputs
import Z6.Assembly.EntryEarlyTripleWeightedAndPositivePairContacts
import Z6.Assembly.EntryEarlyWindowCommonBoundaryHundredthMoment
import Z6.Assembly.EntryEarlyWindowMixedReturn
import Z6.Assembly.EntryEarlyWindowPositiveVariation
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
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.EvenKernelFourVertexTest
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.GlobalPivotalExponentialAndCut
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MarkContractionAtThreeFifths
import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
import Z6.Assembly.MarkedEnergyEquationAndTests
import Z6.Assembly.MarkedEnergyMultiplierFlow
import Z6.Assembly.MarkedFourierEnvelopeOfContraction
import Z6.Assembly.MarkedKernelHatLocalRegularity
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.PolynomialAttachmentOnInitialHistory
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
import Z6.Concentration.FirstEdge
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.ClippedDeletedSourceBounds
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
import Z6.Proofs.EntryCoarseEarlyRegimeV2
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseInputsForEarlyAnalyticEstimates
import Z6.Proofs.EntryCoarseSquareStopCloses
import Z6.Proofs.EntryEarlyAlternatingOperator
import Z6.Proofs.EntryEarlyAnalyticEstimatesOfInputsV2
import Z6.Proofs.EntryEarlyFiniteMarkedProfiles
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates
import Z6.Proofs.EntryEarlyWindowClippedSourceBoundsOfInputs
import Z6.Proofs.EntryEarlyWindowKappaTwoEnvelopesDS
import Z6.Proofs.EntryEarlyWindowLateFourierBoundsOfInputs
import Z6.Proofs.EntryEarlyWindowMarkedEnergyHighFrequencyTailOfInputs
import Z6.Proofs.EntryEarlyWindowMarkedEnergyMultiplierFlowOfInputs
import Z6.Proofs.EntryEarlyWindowPivotalCutOfInputs
import Z6.Proofs.EntryEarlyWindowQEnvelopeDS
import Z6.Proofs.EntryEarlyWindowRowsAndHeightOfInputsV2
import Z6.Proofs.EntryEarlyWindowSourceBlockBoundsOfInputs
import Z6.Proofs.EntryLogarithmicHistoryScaleComparisons
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryOperatorCommonBoundaryMass
import Z6.Proofs.EntryOperatorProfilesAndCoarseLookbacks
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.MarkedAndTwoPointFourierEnvelopes
import Z6.Proofs.MarkedAttachmentRowTraceBound
import Z6.Proofs.MarkedEnergyCenteredForcingV4
import Z6.Proofs.MarkedEnergyDirectForcingV2
import Z6.Proofs.MarkedEnergyHighFrequencyTail
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.MarkedKernelPositiveNormSplit
import Z6.Proofs.MarkedRowFourierInterpolation
import Z6.Proofs.MarkedRowTraceAndKernelSplit
import Z6.Proofs.SmallSeedIntensityAndLikelihoodAlt
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs
import Z6.Proofs.ThreeMarkProductProfileV2
import Z6.Proofs.UniformPivotalTailBoundsAlt
import Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryV2

/-! # `entry_early_analytic_estimates` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- Use H3 for the spatial history, cut, positive source and marked contact bounds. The L¹⁰⁰ boundary,
mixed-return, triple and weighted pair bounds are in the same j units. The finite initial cycle
and deficit sums are in actual cycle units and their exponents are fixed before L. -/
theorem entry_early_analytic_estimates :
    ∃ Cabs > (0 : ℝ),
    ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook →
      0 ≤ C₀ → 1 ≤ h → 1 ≤ r →
    ∃ Cb C radius a cut A : ℝ,
      0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧
      EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
      let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let j₀ := entryJ L
      let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let ell (m : ℕ) (A D : Finset Site) :=
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ D) m x)
      let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
        ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
      (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
        ∀ f : Set Site → ℝ≥0∞,
          (∀ (x : Site) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
          E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) ∧
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let D (m : ℕ) := finLift (attachRate L β m)
      let Dstar := fun A => 1 + D 1 A + D 2 A
      let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) *
            mergeRate L A D * f D ∂percolationMeasure L β) /
          ENNReal.ofReal (G * χ * A.card)
      let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
      let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
      let κ : ℝ := (1 / 250 : ℝ) / 8
      let ca := κ / 4
      E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧
      (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
      (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
      (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧
      (∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
        ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
          (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
          (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
      (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
        E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧
        E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
      (flowTime L β = entryS0 L / 32 →
        let bound := entryJ L ^ (-A)
        (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
          (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
            |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
          ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
            cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
            |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
        (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
          |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
            |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)) := by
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
    have h_entry_stopped_fourier_envelope_from_logistic := @Z6.entry_stopped_fourier_envelope_from_logistic
    have h_entry_walk_heat_kernel := @Z6.entry_walk_heat_kernel
    have h_entry_walk_initial_bounds := @Z6.entry_walk_initial_bounds
    have h_entry_stopped_drift_decay_and_stop_improvement := @Z6.entry_stopped_drift_decay_and_stop_improvement
    have h_entry_coarse_bootstrap_setup := @Z6.entry_coarse_bootstrap_setup
    have h_box_truncation := @Z6.box_truncation
    have h_subcritical_uniform_integrability := @Z6.subcritical_uniform_integrability
    have h_entry_marked_two_point_tree_bounds := @Z6.entry_marked_two_point_tree_bounds
    have h_entry_coarse_stopped_intensity_range := @Z6.entry_coarse_stopped_intensity_range
    have h_entry_stopped_dyadic_history_and_kernel_bounds := @Z6.entry_stopped_dyadic_history_and_kernel_bounds
    have h_entry_stopped_variance_bounds_before_and_after_transient := @Z6.entry_stopped_variance_bounds_before_and_after_transient
    have h_entry_stopped_volume_and_spatial_moments := @Z6.entry_stopped_volume_and_spatial_moments
    have h_entry_positive_tree_contractions := @Z6.entry_positive_tree_contractions
    have h_lambda_flow := @Z6.lambda_flow
    have h_uniform_pivotal_tail_bounds := @Z6.uniform_pivotal_tail_bounds
    have h_small_seed_intensity_and_likelihood := @Z6.small_seed_intensity_and_likelihood
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_earlier_exploration_general_test_bound := @Z6.earlier_exploration_general_test_bound
    have h_marked_energy_equation_and_tests := @Z6.marked_energy_equation_and_tests
    have h_first_edge_bound := @Z6.first_edge_bound
    have h_entry_early_window_positive_variation := @Z6.entry_early_window_positive_variation
    have h_marked_kernel_hat_local_regularity := @Z6.marked_kernel_hat_local_regularity
    have h_contact_operator_boundary_form := @Z6.contact_operator_boundary_form
    have h_entry_positive_scale_decomposition := @Z6.entry_positive_scale_decomposition
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral
    have h_entry_coarse_scalar_reciprocal_and_attachment_profiles := @Z6.entry_coarse_scalar_reciprocal_and_attachment_profiles
    have h_entry_restored_alternating_kernel_comparison := @Z6.entry_restored_alternating_kernel_comparison
    have h_entry_stopped_forcing_before_variance_transient := @Z6.entry_stopped_forcing_before_variance_transient
    have h_entry_initial_walk_comparison := @Z6.entry_initial_walk_comparison
    have h_entry_early_window_common_boundary_hundredth_moment := @Z6.entry_early_window_common_boundary_hundredth_moment
    have h_fourier_attachment_second_evolution := @Z6.fourier_attachment_second_evolution
    have h_entry_early_pivotal_cut_and_positive_source := @Z6.entry_early_pivotal_cut_and_positive_source
    have h_entry_early_window_mixed_return := @Z6.entry_early_window_mixed_return
    have h_three_mark_normalized_evolution_bound := @Z6.three_mark_normalized_evolution_bound
    have h_marked_kernel_displacement_second_moment := @Z6.marked_kernel_displacement_second_moment
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles
    have h_volume_marked_two_point_ratio_flow := @Z6.volume_marked_two_point_ratio_flow
    have h_twice_volume_marked_ratio_flow := @Z6.twice_volume_marked_ratio_flow
    have h_scalar_profile_on_initial_history := @Z6.scalar_profile_on_initial_history
    have h_polynomial_attachment_on_initial_history := @Z6.polynomial_attachment_on_initial_history
    have h_volume_marked_evolution_error_bound := @Z6.volume_marked_evolution_error_bound
    have h_marked_kernel_ratio_profile := @Z6.marked_kernel_ratio_profile
    have h_twice_volume_marked_ratio_profile := @Z6.twice_volume_marked_ratio_profile
    have h_square_profile_on_initial_history := @Z6.square_profile_on_initial_history
    have h_entry_pivotal_pointwise_inequalities := @Z6.entry_pivotal_pointwise_inequalities
    have h_entry_early_triple_weighted_and_positive_pair_contacts := @Z6.entry_early_triple_weighted_and_positive_pair_contacts
    have h_entry_analytic_initial_polynomial_bounds_and_time_margins := @Z6.entry_analytic_initial_polynomial_bounds_and_time_margins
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
    have h_entry_coarse_square_stop_closes := @Z6.entry_coarse_square_stop_closes_of_inputs
        (@h_entry_stopped_fourier_envelope_from_logistic) (@h_entry_walk_heat_kernel)
        (@h_entry_walk_initial_bounds) (@h_entry_stopped_drift_decay_and_stop_improvement)
        (@h_entry_coarse_bootstrap_setup) (@h_box_truncation) (@h_subcritical_uniform_integrability)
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
    have h_entry_logarithmic_history_scale_comparisons := @Z6.entry_logarithmic_history_scale_comparisons_of_inputs
        (@h_entry_coarse_early_regime)
    have h_entry_coarse_inputs_for_early_analytic_estimates := @Z6.entry_coarse_inputs_for_early_analytic_estimates_of_inputs
        (@h_entry_coarse_early_regime) (@h_entry_logarithmic_history_scale_comparisons)
        (@h_entry_positive_tree_contractions) (@h_entry_stopped_dyadic_history_and_kernel_bounds)
        (@h_lambda_flow) (@h_entry_coarse_stopped_intensity_range)
    have h_entry_early_pivotal_and_small_seed_estimates := @Z6.entry_early_pivotal_and_small_seed_estimates_of_inputs
        (@h_uniform_pivotal_tail_bounds) (@h_small_seed_intensity_and_likelihood)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_coarse_stopped_intensity_range)
    have h_entry_coarse_early_regime_v2 := @Z6.entry_coarse_early_regime_v2_of_inputs
        (@h_entry_stopped_drift_decay_and_stop_improvement)
        (@h_entry_stopped_variance_bounds_before_and_after_transient)
        (@h_entry_stopped_volume_and_spatial_moments)
        (@h_entry_stopped_fourier_envelope_from_logistic) (@h_entry_coarse_square_stop_closes)
        (@h_entry_coarse_energy_and_smoothed_weak_norm)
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
    have h_marked_row_trace_and_kernel_split := @Z6.marked_row_trace_and_kernel_split_of_inputs
        (@h_marked_attachment_row_trace_bound) (@h_marked_kernel_positive_norm_split)
    have h_entry_early_window_q_envelope := @Z6.entry_early_window_q_envelope_of_inputs
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
    have h_entry_early_window_pivotal_cut := @Z6.entry_early_window_pivotal_cut_of_inputs
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
        (@h_uniform_pivotal_tail_bounds)
    have h_entry_early_window_clipped_source_bounds := @Z6.entry_early_window_clipped_source_bounds_of_inputs
        (@h_entry_early_window_pivotal_cut) (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_coarse_early_regime_v2) (@h_sigmaOff_eq_pivotal_weight)
        (@h_sigmaOff_le_interaction_mu_convolution) (@h_first_edge_bound)
    have h_entry_early_window_source_block_bounds := @Z6.entry_early_window_source_block_bounds_of_inputs
        (@h_entry_early_window_clipped_source_bounds) (@h_entry_early_window_positive_variation)
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
    have h_entry_early_window_marked_energy_multiplier_flow := @Z6.entry_early_window_marked_energy_multiplier_flow_of_inputs
        (@h_marked_kernel_hat_local_regularity)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
    have h_entry_early_window_late_fourier_bounds := @Z6.entry_early_window_late_fourier_bounds_of_inputs
        (@h_entry_coarse_early_regime_v2) (@h_entry_coarse_inputs_for_early_analytic_estimates)
    have h_entry_early_window_marked_energy_high_frequency_tail := @Z6.entry_early_window_marked_energy_high_frequency_tail_of_inputs
        (@h_entry_early_window_marked_energy_multiplier_flow)
        (@h_entry_early_window_late_fourier_bounds) (@h_entry_early_window_q_envelope)
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
    have h_entry_early_window_rows_and_height := @Z6.entry_early_window_rows_and_height_of_inputs
        (@h_entry_early_window_q_envelope) (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_coarse_early_regime_v2) (@h_entry_early_window_source_block_bounds)
        (@h_entry_early_window_marked_energy_high_frequency_tail)
        (@h_entry_early_window_late_fourier_bounds)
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
    have h_entry_early_window_kappa_two_envelopes := @Z6.entry_early_window_kappa_two_envelopes_of_inputs
        (@h_entry_early_window_common_boundary_hundredth_moment) (@h_entry_early_window_q_envelope)
        (@h_entry_early_alternating_operator) (@h_entry_coarse_early_regime_v2)
        (@h_fourier_attachment_second_evolution)
    have h_entry_early_rows_boundary_and_mixed_return := @Z6.entry_early_rows_boundary_and_mixed_return_of_inputs
        (@h_entry_early_pivotal_cut_and_positive_source)
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
        (@h_marked_row_trace_and_kernel_split) (@h_entry_early_window_q_envelope)
        (@h_entry_early_window_rows_and_height)
        (@h_entry_early_window_common_boundary_hundredth_moment)
        (@h_entry_early_window_kappa_two_envelopes) (@h_entry_early_window_mixed_return)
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
    have h_entry_early_finite_marked_profiles := @Z6.entry_early_finite_marked_profiles_of_inputs
        (@h_cycle_profiles_on_initial_history) (@h_entry_coarse_early_regime)
        (@h_entry_early_alternating_operator) (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_pivotal_pointwise_inequalities)
    @Z6.entry_early_analytic_estimates_of_inputs_v2
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_early_pivotal_and_small_seed_estimates)
        (@h_entry_early_pivotal_cut_and_positive_source)
        (@h_entry_early_rows_boundary_and_mixed_return)
        (@h_entry_early_triple_weighted_and_positive_pair_contacts)
        (@h_entry_early_finite_marked_profiles)
        (@h_entry_analytic_initial_polynomial_bounds_and_time_margins)
        (@h_entry_early_window_kappa_two_envelopes)

end Z6
