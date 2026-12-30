module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FixedRankSpatialCycleCrudeBound
public import Z6.Assembly.PhasedCycleHighDerivativeMomentBounds
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.FixedRankCrudeCycleBound

/-! # Assembly of the fixed-rank spatial cycle crude bound -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

theorem fixed_rank_spatial_cycle_crude_bound (r : ℕ) [NeZero r] (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        ∀ i : Fin r, i ≠ 0 →
          let s := spatialCycleCoeff L β r i
          s ≤ C * lam ^ (-ν) ∧
          |θ r * s| + |uRate L β * s| ≤ C * lam ^ (1 / 2 : ℝ) := by
  exact fixed_rank_spatial_cycle_crude_bound_of_inputs
    phased_cycle_high_derivative_moment_bounds joining_pair_moments_and_power_tails
    fixed_rank_crude_cycle_bound r hr ν hν δ M c₀ K K' hc₀ hc₀1

end Z6
