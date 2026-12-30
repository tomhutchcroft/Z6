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
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import Z6.Assembly.BoxTruncation
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryEarlyWindowPositiveVariation
import Z6.Assembly.EntryFourierLogisticInequality
import Z6.Assembly.EntryPositiveTreeContractions
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.LambdaFlow
import Z6.Assembly.SigmaOffEqPivotalWeight
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Concentration.FirstEdge
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEarlyRegimeV2
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseInputsForEarlyAnalyticEstimates
import Z6.Proofs.EntryCoarseSquareStopCloses
import Z6.Proofs.EntryEarlyWindowClippedSourceBoundsOfInputs
import Z6.Proofs.EntryEarlyWindowIncomingMixtureOfInputs
import Z6.Proofs.EntryEarlyWindowLateFourierBoundsOfInputs
import Z6.Proofs.EntryEarlyWindowMixedReturnEntryAndExceptionalRowsOfInputs
import Z6.Proofs.EntryEarlyWindowPivotalCutOfInputs
import Z6.Proofs.EntryEarlyWindowRootedTestInterpolatedTreeNormOfInputs
import Z6.Proofs.EntryEarlyWindowRootedTestTreeNorm
import Z6.Proofs.EntryFourierGapAtInitialTimeOrCrossing
import Z6.Proofs.EntryInitialSpatialScaleAlt
import Z6.Proofs.EntryLogarithmicHistoryScaleComparisons
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.EntryWalkPathDomination
import Z6.Proofs.UniformPivotalTailBoundsAlt

/-! # `entry_early_window_mixed_return_entry_and_exceptional_rows` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- Indices 0, 1, 2 are entry, combined bulk and error; only bulk-bulk is omitted; the power threshold
P₀ is fixed before the range and every admissible split on [j^48 χ, χ] is tested.
The history scales atχ s, s ∈ [j^48 χ, χ], lie in the window with lookback Klook + 48 (flowTime =
log χ), which is where the inputs are applied, so no separate hypothesis that they lie in the coarse
interval is needed. -/
theorem entry_early_window_mixed_return_entry_and_exceptional_rows
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ (P cSrc Cerr : ℝ), P₀ ≤ P → 0 < cSrc → 0 < Cerr →
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
        let χ := chiReal L β
        let d := entryJ L
        let k : ℝ := 48
        let m : ℕ := 100000
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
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
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ cSrc * H ^ 4 * markedKernel L (atχ s) (y-x) + err s A x y) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
            ENNReal.ofReal (Cerr * d ^ P)) →
          let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
            if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
            else ∫⁻ s in Set.Icc x₀ χ,
              let g := cSrc * H ^ 4 * markedKernel L (atχ s) (y-x)
              let e := err s A x y
              ENNReal.ofReal (factor s A x y * source s A x y *
                (if i = 1 then g else e) / ((g+e) * χ))
          let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
            sourceRowRate L β (arm i)
              (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
          (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
            (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤ ENNReal.ofReal (C * d ^ 3) := by
  exact
    have h_entry_walk_heat_kernel := @Z6.entry_walk_heat_kernel
    have h_entry_initial_spatial_scale := @Z6.entry_initial_spatial_scale
    have h_entry_stopped_volume_and_spatial_moments := @Z6.entry_stopped_volume_and_spatial_moments
    have h_entry_coarse_bootstrap_setup := @Z6.entry_coarse_bootstrap_setup
    have h_entry_walk_path_domination := @Z6.entry_walk_path_domination
    have h_fourier_mark_norm := @Z6.fourier_mark_norm
    have h_entry_walk_initial_bounds := @Z6.entry_walk_initial_bounds
    have h_entry_fourier_logistic_inequality := @Z6.entry_fourier_logistic_inequality
    have h_entry_stopped_drift_decay_and_stop_improvement := @Z6.entry_stopped_drift_decay_and_stop_improvement
    have h_box_truncation := @Z6.box_truncation
    have h_subcritical_uniform_integrability := @Z6.subcritical_uniform_integrability
    have h_entry_marked_two_point_tree_bounds := @Z6.entry_marked_two_point_tree_bounds
    have h_entry_coarse_stopped_intensity_range := @Z6.entry_coarse_stopped_intensity_range
    have h_entry_stopped_dyadic_history_and_kernel_bounds := @Z6.entry_stopped_dyadic_history_and_kernel_bounds
    have h_entry_stopped_variance_bounds_before_and_after_transient := @Z6.entry_stopped_variance_bounds_before_and_after_transient
    have h_entry_positive_tree_contractions := @Z6.entry_positive_tree_contractions
    have h_lambda_flow := @Z6.lambda_flow
    have h_uniform_pivotal_tail_bounds := @Z6.uniform_pivotal_tail_bounds
    have h_sigmaOff_eq_pivotal_weight := @Z6.sigmaOff_eq_pivotal_weight
    have h_sigmaOff_le_interaction_mu_convolution := @Z6.sigmaOff_le_interaction_mu_convolution
    have h_first_edge_bound := @Z6.first_edge_bound
    have h_entry_early_window_positive_variation := @Z6.entry_early_window_positive_variation
    have h_entry_early_window_rooted_test_tree_norm := @Z6.entry_early_window_rooted_test_tree_norm
    have h_entry_fourier_gap_at_initial_time_or_crossing := @Z6.entry_fourier_gap_at_initial_time_or_crossing_of_inputs
        (@h_entry_walk_heat_kernel) (@h_entry_initial_spatial_scale)
        (@h_entry_stopped_volume_and_spatial_moments) (@h_entry_coarse_bootstrap_setup)
        (@h_entry_walk_path_domination) (@h_fourier_mark_norm) (@h_entry_walk_initial_bounds)
    have h_entry_stopped_fourier_envelope_from_logistic := @Z6.entry_stopped_fourier_envelope_from_logistic_of_inputs
        (@h_entry_fourier_logistic_inequality) (@h_entry_fourier_gap_at_initial_time_or_crossing)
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
    have h_entry_coarse_early_regime_v2 := @Z6.entry_coarse_early_regime_v2_of_inputs
        (@h_entry_stopped_drift_decay_and_stop_improvement)
        (@h_entry_stopped_variance_bounds_before_and_after_transient)
        (@h_entry_stopped_volume_and_spatial_moments)
        (@h_entry_stopped_fourier_envelope_from_logistic) (@h_entry_coarse_square_stop_closes)
        (@h_entry_coarse_energy_and_smoothed_weak_norm)
    have h_entry_early_window_pivotal_cut := @Z6.entry_early_window_pivotal_cut_of_inputs
        (@h_entry_coarse_inputs_for_early_analytic_estimates) (@h_entry_coarse_early_regime_v2)
        (@h_uniform_pivotal_tail_bounds)
    have h_entry_early_window_clipped_source_bounds := @Z6.entry_early_window_clipped_source_bounds_of_inputs
        (@h_entry_early_window_pivotal_cut) (@h_entry_coarse_inputs_for_early_analytic_estimates)
        (@h_entry_coarse_early_regime_v2) (@h_sigmaOff_eq_pivotal_weight)
        (@h_sigmaOff_le_interaction_mu_convolution) (@h_first_edge_bound)
    have h_entry_early_window_incoming_mixture := @Z6.entry_early_window_incoming_mixture_of_inputs
        (@h_entry_early_window_clipped_source_bounds) (@h_entry_early_window_positive_variation)
        (@h_entry_coarse_inputs_for_early_analytic_estimates)
    have h_entry_early_window_late_fourier_bounds := @Z6.entry_early_window_late_fourier_bounds_of_inputs
        (@h_entry_coarse_early_regime_v2) (@h_entry_coarse_inputs_for_early_analytic_estimates)
    have h_entry_early_window_rooted_test_interpolated_tree_norm := @Z6.entry_early_window_rooted_test_interpolated_tree_norm_of_inputs
        (@h_entry_early_window_rooted_test_tree_norm) (@h_entry_coarse_early_regime_v2)
    @Z6.entry_early_window_mixed_return_entry_and_exceptional_rows_of_inputs
        (@h_entry_early_window_incoming_mixture) (@h_entry_early_window_clipped_source_bounds)
        (@h_entry_early_window_rooted_test_tree_norm)
        (@h_entry_early_window_rooted_test_interpolated_tree_norm)
        (@h_entry_early_window_late_fourier_bounds)
        (@h_entry_coarse_inputs_for_early_analytic_estimates) Klook hKlook

end Z6
