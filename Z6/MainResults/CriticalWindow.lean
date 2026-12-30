module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Z6.Statements.CriticalIntensity
public import Z6.Statements.Susceptibility
public import Z6.Statements.VolumeSecondMoment
public import Z6.Statements.SpatialSecondMoment
public import Z6.Statements.IsISELaw
import Z6.Statements.LogarithmicCorrections
import Z6.Assembly.PositiveCriticalWindowIntegralLimit
import Z6.Assembly.ZeroCriticalWindowIntegralLimit
import Z6.Assembly.CriticalClusterSizeTailEquivalent
import Z6.Assembly.CriticalClusterConditionallyConvergesToIse
import Z6.Proofs.CriticalWindowOfInputs

/-!
# Proof of `Z6.critical_window`

This module proves the critical window theorem by combining the results
imported above. The public statement is `Z6.critical_window` in `Z6.Statements`.
-/

public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Z6
namespace MainResults

set_option linter.unusedVariables false in
open Classical in
/-- Theorem `main:ise` (Critical window), jointly with the amplitude asymptotics that fix the
constants `c_G, c_V, c_S` of Theorem `main:amplitudes`. -/
theorem critical_window :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        -- the constants of Theorem `main:amplitudes`
        (fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β))) ∧
        (fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2)) ∧
        (fun β : ℝ≥0 =>
            Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal))
          ~[𝓝[<] βc] (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
            |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ)) ∧
      ∃ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P ∧
        -- `r_n`, `η_n`, and `(1/c) ∑_{x ∈ S} δ_{x/a}` for a finite set `S` of sites
        let r : ℝ → ℝ := fun n =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) * (Real.log n / 2) ^ (5 / 42 : ℝ)
        let η : ℝ → ℝ := fun n => (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        -- the critical window
        (∀ (b : ℕ → ℝ≥0) (w : ℝ), 0 ≤ w → (∀ n, b n ≤ βc) →
          Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) →
          ∀ s : ℝ, 0 < s → ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
            Tendsto (fun n : ℕ => (η n)⁻¹ *
                ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
                  (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
                  ∂percolationMeasure L (b n))
              atTop
              (𝓝 (∫ u in Set.Ioi s,
                Real.exp (-(w * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) *
                  ∫ m, F (u.toNNReal •
                    (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P))) ∧
        -- the critical tail
        ((fun n : ℕ =>
            (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
          ~[atTop] (fun n => Real.sqrt (2 / (Real.pi * cV)) *
            (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt n)) ∧
        -- the conditional limit at criticality
        (∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
          Tendsto (fun n : ℕ =>
              (∫ ω in {ω | (cluster ω 0).Finite ∧ n ≤ (cluster ω 0).ncard},
                  (if h : (cluster ω 0).Finite then
                    F (emp (cluster ω 0).ncard (r (cluster ω 0).ncard) (cluster ω 0) h)
                  else 0)
                  ∂percolationMeasure L βc) /
                (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
            atTop (𝓝 (∫ m, F m.toFiniteMeasure ∂P))) :=
  by
  exact
    have h_logarithmic_corrections := @Z6.logarithmic_corrections
    have h_positive_critical_window_integral_limit :=
      @Z6.positive_critical_window_integral_limit
    have h_zero_critical_window_integral_limit := @Z6.zero_critical_window_integral_limit
    have h_critical_cluster_size_tail_equivalent := @Z6.critical_cluster_size_tail_equivalent
    have h_critical_cluster_conditionally_converges_to_ise :=
      @Z6.critical_cluster_conditionally_converges_to_ise
    @Z6.critical_window_of_inputs (@h_logarithmic_corrections)
      (@h_positive_critical_window_integral_limit) (@h_zero_critical_window_integral_limit)
      (@h_critical_cluster_size_tail_equivalent)
      (@h_critical_cluster_conditionally_converges_to_ise)

end MainResults
end Z6

end
