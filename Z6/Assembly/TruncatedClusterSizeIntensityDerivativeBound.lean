module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
public import Z6.Proofs.TruncatedClusterSizeIntensityDerivativeBound
public import Z6.Assembly.ExplorationScore

/-! # Assembly of the truncated cluster size intensity derivative bound -/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

/-- The cardinality is truncated before it is converted to a real, so infinite clusters contribute m.
The intensity derivative is the ordinary one even at a finite critical intensity, since the finite
exploration also makes sense above it. -/
theorem truncated_cluster_size_intensity_derivative_bound
    (L : ℕ) (hL : 1 ≤ L) (m : ℕ) (β : ℝ≥0) (hβ : 0 < β)
    (hβc : (β : ℝ≥0∞) ≤ criticalIntensity L) :
    let X := fun ω : Bond → Bool => ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
    let mean := fun b : ℝ => ∫ ω, X ω ∂percolationMeasure L b.toNNReal
    DifferentiableAt ℝ mean (β : ℝ) ∧
    |deriv mean (β : ℝ)| ≤ (β : ℝ)⁻¹ * Real.sqrt m * mean β := by
  exact truncated_cluster_size_intensity_derivative_bound_of_inputs
    (fun _L _hL => exploration_score _hL) L hL m β hβ hβc

end Z6
