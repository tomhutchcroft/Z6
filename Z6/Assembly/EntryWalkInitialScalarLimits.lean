module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Proofs.EntryInitialSpatialScaleAlt
import Z6.Proofs.EntryInitialVolumeDrift
import Z6.Assembly.ExplorationScore

/-! # Initial scalar limits at the entry intensity -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The four limits are along natural ranges tending to infinity and at the same intensity βe.
Differentiability and positivity are asserted where the log rates are used. -/
theorem entry_walk_initial_scalar_limits :
    let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    (∀ L : ℕ, 1 ≤ L →
      (βe L : ℝ≥0∞) < criticalIntensity L ∧ 0 < entryQJ L ∧
      0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
    Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0) := by
  exact entry_walk_initial_scalar_limits_of_inputs
    entry_walk_initial_bounds
    entry_initial_spatial_scale
    entry_initial_volume_drift
    (fun L hL => @exploration_score L hL)

end Z6
