module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Assembly.CriticalTruncatedClusterMeanAndTailUpperBoundsOfInputs
import Z6.Assembly.ThreeAmplitudeIntensityAsymptotics
import Z6.Assembly.TruncatedClusterSizeIntensityDerivativeBound
import Z6.Proofs.CriticalOriginClusterIsAlmostSurelyFinite

/-! # `critical_origin_cluster_is_almost_surely_finite` -/

public section

namespace Z6

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

/-- The event refers to the cluster at the origin, as in the critical tail bound. Translation
invariance and countability then exclude any infinite cluster. -/
theorem critical_origin_cluster_is_almost_surely_finite :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      percolationMeasure L βc {ω | (cluster ω 0).encard = ⊤} = 0 := by
  exact
    have h_truncated_cluster_size_intensity_derivative_bound := @Z6.truncated_cluster_size_intensity_derivative_bound
    have h_three_amplitude_intensity_asymptotics := @Z6.three_amplitude_intensity_asymptotics
    have h_critical_truncated_cluster_mean_and_tail_upper_bounds := @Z6.critical_truncated_cluster_mean_and_tail_upper_bounds_of_inputs
        (@h_truncated_cluster_size_intensity_derivative_bound)
        (@h_three_amplitude_intensity_asymptotics)
    @Z6.critical_origin_cluster_is_almost_surely_finite_of_inputs
        (@h_critical_truncated_cluster_mean_and_tail_upper_bounds)

end Z6
