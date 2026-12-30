module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Assembly.BoxTruncation
import Z6.Assembly.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryCoarseStoppedIntensityRange
import Z6.Assembly.EntryFourierLogisticInequality
import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.EntryAnalyticInitialPolynomialBoundsAndTimeMargins
import Z6.Proofs.EntryCoarseEarlyRegime
import Z6.Proofs.EntryCoarseEnergyAndSmoothedWeakNorm
import Z6.Proofs.EntryCoarseSquareStopCloses
import Z6.Proofs.EntryFourierGapAtInitialTimeOrCrossing
import Z6.Proofs.EntryInitialSpatialScaleAlt
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogistic
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.EntryWalkPathDomination

/-! # `entry_analytic_initial_polynomial_bounds_and_time_margins` -/

public section

namespace Z6

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

/-- The positive initial sums are the fixed cycle and deficit families normalized in Secs. G and V are
bounded below at the starting point. The range is chosen after the fixed fractions and the longest
lookback. -/
theorem entry_analytic_initial_polynomial_bounds_and_time_margins :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ (rankMax : ℕ) (Klook f₁ f₂ : ℝ), 0 ≤ Klook → 0 ≤ f₁ → f₁ < f₂ → f₂ ≤ 1 →
    ∃ A > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - Cb * entryR L
      let fractionGap := f₂ * entryS0 L - f₁ * entryS0 L
      entryS0 L / 64 ≤ gap ∧ gap ≤ entryS0 L / 32 ∧
      Klook * H ≤ gap ∧ Klook * H ≤ fractionGap ∧
      (∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = entryS0 L / 32) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L / 32 →
      let bound := entryJ L ^ (-A)
      c ≤ flowG L β ∧ c ≤ flowV L β ∧
      (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
        (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
          ContDiffAt ℝ 2 (phasedCycleSum L β q i) 0 ∧
          |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
        ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
          cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
      (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
        ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
        |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
          |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound) := by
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
    have h_tree_graph_bounds := @Z6.tree_graph_bounds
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
    @Z6.entry_analytic_initial_polynomial_bounds_and_time_margins_of_inputs (@h_tree_graph_bounds)
        (@h_entry_coarse_early_regime)

end Z6
