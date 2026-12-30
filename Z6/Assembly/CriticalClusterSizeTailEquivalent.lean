module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Assembly.CriticalOriginClusterIsAlmostSurelyFinite
import Z6.Assembly.ZeroCriticalWindowIntegralLimit
import Z6.Statements.LogarithmicCorrections
import Z6.Proofs.CriticalClusterSizeTailEquivalentOfInputsV2

/-! # `critical_cluster_size_tail_equivalent` -/

public section

namespace Z6

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

/-- The amplitude c_V is fixed jointly with c_G by the susceptibility and volume equivalents. -/
theorem critical_cluster_size_tail_equivalent :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV : ℝ, 0 < cG → 0 < cV →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      (fun n : ℕ =>
        (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
        ~[atTop] (fun n => Real.sqrt (2 / (Real.pi * cV)) *
          (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt n) := by
  exact
    have h_zero_critical_window_integral_limit := @Z6.zero_critical_window_integral_limit
    have h_critical_origin_cluster_is_almost_surely_finite := @Z6.critical_origin_cluster_is_almost_surely_finite
    have h_logarithmic_corrections := @Z6.logarithmic_corrections
    @Z6.critical_cluster_size_tail_equivalent_of_inputs_v2 (@h_zero_critical_window_integral_limit)
        (@h_critical_origin_cluster_is_almost_surely_finite) (@h_logarithmic_corrections)

end Z6
