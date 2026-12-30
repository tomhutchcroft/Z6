module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Assembly.CriticalClusterSizeTailEquivalent
import Z6.Assembly.CriticalTruncatedClusterMeanAndTailUpperBoundsOfInputs
import Z6.Assembly.ThreeAmplitudeIntensityAsymptotics
import Z6.Assembly.TruncatedClusterSizeIntensityDerivativeBound
import Z6.Assembly.ZeroCriticalWindowIntegralLimit
import Z6.Proofs.CriticalClusterConditionallyConvergesToIse

/-! # `critical_cluster_conditionally_converges_to_ise` -/

public section

namespace Z6

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

set_option linter.unusedVariables false in
/-- The locally uniform radius ratio uses the actual integer mass. -/
theorem critical_cluster_conditionally_converges_to_ise :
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
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        (∀ a A : ℝ, 0 < a → a ≤ A → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
          ∀ u ∈ Set.Icc a A, |r ⌊u * n⌋₊ / r n - u ^ (1 / 4 : ℝ)| < ε) ∧
        (∀ᶠ n : ℕ in atTop, 0 <
          percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}) ∧
        ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
          Tendsto (fun n : ℕ =>
            (∫ ω in {ω | (cluster ω 0).Finite ∧ n ≤ (cluster ω 0).ncard},
              (if h : (cluster ω 0).Finite then
                F (emp (cluster ω 0).ncard (r (cluster ω 0).ncard) (cluster ω 0) h) else 0)
              ∂percolationMeasure L βc) /
              (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
            atTop (𝓝 (∫ m, F m.toFiniteMeasure ∂P)) := by
  exact
    have h_truncated_cluster_size_intensity_derivative_bound := @Z6.truncated_cluster_size_intensity_derivative_bound
    have h_three_amplitude_intensity_asymptotics := @Z6.three_amplitude_intensity_asymptotics
    have h_zero_critical_window_integral_limit := @Z6.zero_critical_window_integral_limit
    have h_critical_cluster_size_tail_equivalent := @Z6.critical_cluster_size_tail_equivalent
    have h_critical_truncated_cluster_mean_and_tail_upper_bounds := @Z6.critical_truncated_cluster_mean_and_tail_upper_bounds_of_inputs
        (@h_truncated_cluster_size_intensity_derivative_bound)
        (@h_three_amplitude_intensity_asymptotics)
    @Z6.critical_cluster_conditionally_converges_to_ise_of_inputs
        (@h_zero_critical_window_integral_limit) (@h_critical_cluster_size_tail_equivalent)
        (@h_critical_truncated_cluster_mean_and_tail_upper_bounds)

end Z6
