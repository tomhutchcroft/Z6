module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
import Z6.Assembly.EndpointAndFourierEnergyFeedback
import Z6.Assembly.EvenKernelFourVertexTest
import Z6.Assembly.GlobalPivotalExponentialAndCut
import Z6.Assembly.MarkContractionAtThreeFifths
import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
import Z6.Assembly.MarkedEnergyEquationAndTests
import Z6.Assembly.MarkedEnergyMultiplierFlow
import Z6.Assembly.MarkedFourierEnvelopeOfContraction
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.SigmaOffEqPivotalWeight
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TwoPointFourierEnergyFeedback
import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
import Z6.Proofs.ClippedDeletedSourceBounds
import Z6.Proofs.DeletedTwoPointPositiveSourceDecomposition
import Z6.Proofs.DeletedTwoPointPositiveVariationOfInputs
import Z6.Proofs.DyadicAttachmentRowCrudeTrace
import Z6.Proofs.DyadicAttachmentRowLargeScaleTrace
import Z6.Proofs.DyadicAttachmentRowMassOfInputsV2
import Z6.Proofs.DyadicDeletedSourceBlockBounds
import Z6.Proofs.EarlierExplorationGeneralTestBoundDS
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.MarkedAndTwoPointFourierEnvelopes
import Z6.Proofs.MarkedAttachmentRowTraceBound
import Z6.Proofs.MarkedEnergyCenteredForcingV4
import Z6.Proofs.MarkedEnergyDirectForcingV2
import Z6.Proofs.MarkedEnergyHighFrequencyTail
import Z6.Proofs.MarkedKernelPositiveNormSplitV2DS
import Z6.Proofs.MarkedRowFourierInterpolation
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs

/-! # `marked_kernel_positive_norm_split_v2` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

/-- Set q^(0) = min(q,|b|) and q^(1) = q - q^(0). Then |q^(1)| ≤ |q-b|, giving its stated L^2 norm.
The statement has the same form as the early-window version in `EntryEarlyRows`, including the
integrability of the cut integrand. The contraction tolerance is fixed small before the entry
constants: ∃ τe₀ precedes them, as in the continuation. -/
theorem marked_kernel_positive_norm_split_v2 (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤
        flowLambda L β ^ (-(1/8) : ℝ)}
      let low (x : Fin 6 → ℤ) :=
        min (markedKernel L β x) ‖∫ θ in cut, markedKernelHat L β θ * conj (mFourier x θ)‖
      (∀ x, IntegrableOn (fun θ => markedKernelHat L β θ * conj (mFourier x θ)) cut ∧
        0 ≤ low x ∧ low x ≤ markedKernel L β x) ∧
        scaledNorm L β 3 low ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (-ε / 8)) ∧
        scaledNorm L β 2 (fun x => markedKernel L β x - low x) ≤
          ENNReal.ofReal (C₁ * flowLambda L β ^ (7 / 100 : ℝ)) := by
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
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_earlier_exploration_general_test_bound := @Z6.earlier_exploration_general_test_bound
    have h_marked_energy_equation_and_tests := @Z6.marked_energy_equation_and_tests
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
    have h_stopped_marked_energy_and_late_fourier := @Z6.stopped_marked_energy_and_late_fourier_of_inputs
        (@h_stopped_marked_energy_barrier) (@h_stopped_late_fourier_bounds)
    have h_clipped_deleted_source_bounds := @Z6.clipped_deleted_source_bounds_of_inputs
        (@h_sigmaOff_eq_pivotal_weight) (@h_stopped_late_fourier_bounds) (@h_stopped_scale_window)
        (@h_sigmaOff_le_interaction_mu_convolution) (@h_global_pivotal_exponential_and_cut)
    have h_deleted_two_point_positive_variation := @Z6.deleted_two_point_positive_variation_of_inputs
        (@h_clipped_deleted_source_bounds)
    have h_dyadic_deleted_source_block_bounds := @Z6.dyadic_deleted_source_block_bounds_of_inputs
        (@h_deleted_two_point_positive_variation) (@h_clipped_deleted_source_bounds)
        (@h_stopped_marked_energy_and_late_fourier) (@h_stopped_scale_window)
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
    @Z6.marked_kernel_positive_norm_split_v2_of_inputs (@h_marked_energy_high_frequency_tail)
        (@h_marked_and_two_point_fourier_envelopes) ε hε Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss
        rowDecay rowWindow rowPower rowWidth

end Z6
