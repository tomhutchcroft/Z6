module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryStoppedDriftDecayAndStopImprovement
public import Z6.Assembly.EntryStoppedForcingBeforeVarianceTransient
public import Z6.Assembly.VFlow
public import Z6.Assembly.UFlow
public import Z6.Assembly.EntryInitialWalkComparison
public import Z6.Assembly.EntryStoppedVarianceBoundsBeforeAndAfterTransient
public import Z6.Proofs.EntryCoarseEarlyForcingAlt
public import Z6.Assembly.EntryCoarseBootstrapSetup
public import Z6.Assembly.EntryStoppedVolumeAndSpatialMoments
public import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
public import Z6.Proofs.EntryInitialSpatialScaleAlt
public import Z6.Proofs.EntryInitialVolumeDrift

/-! # Entry stopped drift decay and stop improvement -/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The integrals in flow time are pullbacks with the Jacobian Gχ. The uniform integral bound is for
absolute drifts, and the two improvements hold up to the current stopped endpoint. -/
theorem entry_stopped_drift_decay_and_stop_improvement :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ Cearly K₁ K₂ : ℝ, 0 < Cearly ∧ 0 < K₁ ∧ K₁ < K₂ ∧
    ∀ tolerance > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let R := entryR L
      let drift (b : ℝ) := (|gRate L b| + |vRate L b| + |uRate L b|) * (flowG L b * chiReal L b)
      IntervalIntegrable drift volume (βe : ℝ) (β : ℝ) ∧
      (∫ b in (βe : ℝ)..(β : ℝ), drift b) ≤ tolerance ∧
      stop₁ β < ε₀ ∧ stop₂ β < ε₀ ∧
      |vRate L β| + |uRate L β| ≤
        C * Real.exp (-c * (flowTime L β - te)) * j ^ (1 / 100 : ℝ) + Cearly * j * R ∧
      (te + K₁ * R ≤ flowTime L β →
        let χ := chiReal L β
        let G := flowG L β
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
        let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
        volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
        0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β| + |FV| + |FS| ≤ C * j) ∧
      (te + K₂ * R ≤ flowTime L β → stop₂ β ≤ C * j) := by
  exact Z6.entry_stopped_drift_decay_and_stop_improvement_of_inputs
    Z6.entry_stopped_forcing_before_variance_transient
    (fun _L hL _β hβ => Z6.v_flow hL hβ)
    (fun _L hL _β hβ0 hβ => Z6.u_flow hL hβ0 hβ)
    Z6.entry_initial_walk_comparison Z6.entry_stopped_variance_bounds_before_and_after_transient
    Z6.entry_coarse_early_forcing Z6.entry_coarse_bootstrap_setup
    Z6.entry_stopped_volume_and_spatial_moments Z6.entry_stopped_dyadic_history_and_kernel_bounds
    Z6.entry_initial_spatial_scale Z6.entry_initial_volume_drift

end Z6
