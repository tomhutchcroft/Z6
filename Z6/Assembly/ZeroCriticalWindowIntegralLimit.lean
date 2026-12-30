module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Assembly.CriticalTruncatedClusterMeanAndTailUpperBoundsOfInputs
import Z6.Assembly.ExplorationScore
import Z6.Assembly.PositiveCriticalWindowIntegralLimit
import Z6.Assembly.ThreeAmplitudeIntensityAsymptotics
import Z6.Assembly.TruncatedClusterSizeIntensityDerivativeBound
import Z6.Proofs.ClusterSizeBandIntensityDerivativeBound
import Z6.Proofs.StoppedWindowTestsCompareWithCriticality
import Z6.Proofs.ZeroCriticalWindowIntegralLimit

/-! # `zero_critical_window_integral_limit` -/

public section

namespace Z6

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

theorem zero_critical_window_integral_limit :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ((fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
      ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
      ∀ b : ℕ → ℝ≥0, (∀ n, b n ≤ βc) →
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 0) →
      ∀ s > (0 : ℝ), ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let η : ℝ → ℝ := fun x => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        let densityTest := fun u : ℝ =>
          (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ *
            ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P
        IntegrableOn densityTest (Set.Ioi s) ∧
        Tendsto (fun n : ℕ => (η n)⁻¹ *
          ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
            (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
            ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)) := by
  exact
    have h_truncated_cluster_size_intensity_derivative_bound := @Z6.truncated_cluster_size_intensity_derivative_bound
    have h_three_amplitude_intensity_asymptotics := @Z6.three_amplitude_intensity_asymptotics
    have h_exploration_score := @Z6.exploration_score
    have h_positive_critical_window_integral_limit := @Z6.positive_critical_window_integral_limit
    have h_critical_truncated_cluster_mean_and_tail_upper_bounds := @Z6.critical_truncated_cluster_mean_and_tail_upper_bounds_of_inputs
        (@h_truncated_cluster_size_intensity_derivative_bound)
        (@h_three_amplitude_intensity_asymptotics)
    have h_cluster_size_band_intensity_derivative_bound := @Z6.cluster_size_band_intensity_derivative_bound_of_inputs
        (@h_exploration_score) (@h_critical_truncated_cluster_mean_and_tail_upper_bounds)
    have h_stopped_window_tests_compare_with_criticality := @Z6.stopped_window_tests_compare_with_criticality_of_inputs
        (@h_cluster_size_band_intensity_derivative_bound)
    @Z6.zero_critical_window_integral_limit_of_inputs (@h_positive_critical_window_integral_limit)
        (@h_stopped_window_tests_compare_with_criticality)
        (@h_critical_truncated_cluster_mean_and_tail_upper_bounds)

end Z6
