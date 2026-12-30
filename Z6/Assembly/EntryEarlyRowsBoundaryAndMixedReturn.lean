module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Assembly.EndpointAndFourierEnergyFeedback
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseScalarReciprocalAndAttachmentProfiles
import Z6.Assembly.EntryCoarseSquareStopCloses
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryEarlyPivotalCutAndPositiveSource
import Z6.Assembly.EntryEarlyRowsBoundaryAndMixedReturnOfInputs
import Z6.Assembly.EntryEarlyWindowCommonBoundaryHundredthMoment
import Z6.Assembly.EntryEarlyWindowMixedReturn
import Z6.Assembly.EntryEarlyWindowPositiveVariation
import Z6.Assembly.EntryInitialWalkComparison
import Z6.Assembly.EntryPositiveScaleDecomposition
import Z6.Assembly.EntryPositiveTreeContractions
import Z6.Assembly.EntryRestoredAlternatingKernelComparison
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedForcingBeforeVarianceTransient
import Z6.Assembly.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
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
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.SigmaOffEqPivotalWeight
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TwoPointFourierEnergyFeedback
import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
import Z6.Concentration.FirstEdge
import Z6.Proofs.ClippedDeletedSourceBounds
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
import Z6.Proofs.EntryEarlyAlternatingOperator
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
import Z6.Proofs.MarkedKernelPositiveNormSplit
import Z6.Proofs.MarkedRowFourierInterpolation
import Z6.Proofs.MarkedRowTraceAndKernelSplit
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyAndLateFourier
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs
import Z6.Proofs.UniformPivotalTailBoundsAlt

/-! # `entry_early_rows_boundary_and_mixed_return` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- The high-frequency energy in the proof of ana:row-tail includes the j^(-1/8) cutoff. The two
majorants are for the proportional split of the same positive rows. -/
theorem entry_early_rows_boundary_and_mixed_return (W cSrc ς τ wide C₀ : ℝ)
    (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hτ : 0 < τ)
    (hwide : 0 < wide) (hC₀ : 0 < C₀) :
    ∃ Cb C radius a : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      let row (θ : UnitAddTorus (Fin 6)) :=
        volumeBiased L β (fun A => ENNReal.ofReal
          (((A.encard : ℝ≥0∞).toReal / zetaReal L β) * ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
      let ball := {θ | w θ ≤ j ^ (-(1 / 8) : ℝ)}
      let low (z : Fin 6 → ℤ) := min (markedKernel L β z)
        ‖∫ θ in ball, markedKernelHat L β θ * star (mFourier z θ)‖
      (∫⁻ θ, row θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C * j ^ (-(1 / 1000) : ℝ) *
        flowG L β ^ (-(3 / 2) : ℝ)) ∧
      tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧
        0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧
      scaledNorm L β 3 low ≤ ENNReal.ofReal (C * j ^ (-ς / 8)) ∧
      scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
        ENNReal.ofReal (C * j ^ (7 / 100 : ℝ)) ∧
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
      (entryS0 L / 2 ≤ flowTime L β →
        ∀ θ : UnitAddTorus (Fin 6),
          (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / j) / 2 ≤ flowTime L b →
            radius ≤ torusFreqNorm θ * corrLength L b → a * j ^ 2 ≤ phi L b θ →
            ‖markRayleigh L b θ‖ ≤ τ) ∧
          (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) ∧
          phi L β θ ≤ C * ((1 + min (w θ) (j ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + j ^ 2) ∧
          (w θ ≤ wide * j ^ (-(9 / 40) : ℝ) →
            (markedKernelHat L β θ).re ≤ C * (1 + w θ) ^ (-4 + ς) ∧
            phi L β θ ≤ C * (1 + w θ) ^ (-2 + ς))) ∧
      (
      let χ := chiReal L β
      let d := entryJ L
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let x₀ := d ^ W * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
      let H := Real.log (1 / d)
      let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        (twoPointOff L (atχ s) A x y).toReal
      let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
          (s * sigmaOff L (atχ s) A x y / τ s A x y)
      let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
      let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
        Real.exp (∫ r in s..χ, coeff r A x y / r)
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
      (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
        IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
          {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)}) ∧
      let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
      ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
        (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
          source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
        ∀ z ∈ Set.Icc x₀ χ,
        let u := z/χ
        let block := Set.Icc (max x₀ (z/2)) z
        let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
          factor s A x y * source s A x y / χ
        let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
            good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        let major (i : Fin 2) (x : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
        let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
            (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧
        (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
          ENNReal.ofReal (2 * τ z A x y / χ)) ∧
        (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧
        (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * u)) ∧
        scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
          ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
        scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
          ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)) ∧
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
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) := by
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
    have h_entry_positive_tree_contractions := @Z6.entry_positive_tree_contractions
    have h_lambda_flow := @Z6.lambda_flow
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_earlier_exploration_general_test_bound := @Z6.earlier_exploration_general_test_bound
    have h_marked_energy_equation_and_tests := @Z6.marked_energy_equation_and_tests
    have h_uniform_pivotal_tail_bounds := @Z6.uniform_pivotal_tail_bounds
    have h_first_edge_bound := @Z6.first_edge_bound
    have h_entry_early_window_positive_variation := @Z6.entry_early_window_positive_variation
    have h_marked_kernel_hat_local_regularity := @Z6.marked_kernel_hat_local_regularity
    have h_contact_operator_boundary_form := @Z6.contact_operator_boundary_form
    have h_entry_positive_scale_decomposition := @Z6.entry_positive_scale_decomposition
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral
    have h_entry_coarse_scalar_reciprocal_and_attachment_profiles := @Z6.entry_coarse_scalar_reciprocal_and_attachment_profiles
    have h_entry_restored_alternating_kernel_comparison := @Z6.entry_restored_alternating_kernel_comparison
    have h_entry_walk_heat_kernel := @Z6.entry_walk_heat_kernel
    have h_entry_stopped_forcing_before_variance_transient := @Z6.entry_stopped_forcing_before_variance_transient
    have h_entry_initial_walk_comparison := @Z6.entry_initial_walk_comparison
    have h_entry_early_window_common_boundary_hundredth_moment := @Z6.entry_early_window_common_boundary_hundredth_moment
    have h_fourier_attachment_second_evolution := @Z6.fourier_attachment_second_evolution
    have h_entry_early_pivotal_cut_and_positive_source := @Z6.entry_early_pivotal_cut_and_positive_source
    have h_entry_early_window_mixed_return := @Z6.entry_early_window_mixed_return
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
    have h_entry_logarithmic_history_scale_comparisons := @Z6.entry_logarithmic_history_scale_comparisons_of_inputs
        (@h_entry_coarse_early_regime)
    have h_entry_coarse_inputs_for_early_analytic_estimates := @Z6.entry_coarse_inputs_for_early_analytic_estimates_of_inputs
        (@h_entry_coarse_early_regime) (@h_entry_logarithmic_history_scale_comparisons)
        (@h_entry_positive_tree_contractions) (@h_entry_stopped_dyadic_history_and_kernel_bounds)
        (@h_lambda_flow) (@h_entry_coarse_stopped_intensity_range)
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
    @Z6.entry_early_rows_boundary_and_mixed_return_of_inputs
        (@h_entry_early_pivotal_cut_and_positive_source)
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
        (@h_marked_row_trace_and_kernel_split) (@h_entry_early_window_q_envelope)
        (@h_entry_early_window_rows_and_height)
        (@h_entry_early_window_common_boundary_hundredth_moment)
        (@h_entry_early_window_kappa_two_envelopes) (@h_entry_early_window_mixed_return) W cSrc ς τ
        wide C₀ hW hcSrc hς hτ hwide hC₀

end Z6
