module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.ENatENNReal
public import Z6.Statements.CriticalIntensity
public import Z6.Statements.Susceptibility
public import Z6.Statements.VolumeSecondMoment
public import Z6.Statements.SpatialSecondMoment
import Z6.Assembly.ThreePositiveLogTimeAmplitudes
import Z6.Assembly.ThreeAmplitudeIntensityAsymptotics
import Z6.Assembly.SubcriticalSusceptibilityTimeBijectionAfterEntry
import Z6.Model.CriticalFinite
import Z6.Assembly.EntryWalkCriticalIntensityLowerBound
import Z6.Foundations.FlowVariables
import Z6.Proofs.LogarithmicCorrectionsOfInputs

/-!
# Proof of `Z6.logarithmic_corrections`

This module proves the logarithmic corrections to the susceptibility, volume and correlation length by combining the results
imported above. The public statement is `Z6.logarithmic_corrections` in `Z6.Statements`.
-/

public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6
namespace MainResults

/-- Theorem `main:amplitudes` (Logarithmic corrections). -/
theorem logarithmic_corrections :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        9 / (2 * Real.pi ^ 3) * (cV ^ 2 / cS ^ 3) = 2 / 21 ∧
        -- χ ~ |log ε|^{2/7} / (c_G ε), with ε = β_c - β
        (fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β))) ∧
        -- ζ = 𝔼|K|²/χ ~ c_V / (c_G² ε²)
        (fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2)) ∧
        -- ξ = (χ⁻¹ 𝔼 ∑_{x∈K} |x|²)^{1/2} ~ (c_S/c_G)^{1/2} ε^{-1/2} |log ε|^{5/42}
        (fun β : ℝ≥0 =>
            Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal))
          ~[𝓝[<] βc] (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
            |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ)) ∧
        -- G = ∂_β χ / χ² ~ c_G t^{-2/7}, with t = log χ
        (fun β : ℝ≥0 =>
            deriv (fun b : ℝ => (susceptibility L b.toNNReal).toReal) β /
              (susceptibility L β).toReal ^ 2)
          ~[𝓝[<] βc] (fun β => cG * Real.log (susceptibility L β).toReal ^ (-(2 / 7) : ℝ)) ∧
        -- V = ζ / χ² ~ c_V t^{-4/7}
        (fun β : ℝ≥0 =>
            (volumeSecondMoment L β).toReal / (susceptibility L β).toReal /
              (susceptibility L β).toReal ^ 2)
          ~[𝓝[<] βc] (fun β => cV * Real.log (susceptibility L β).toReal ^ (-(4 / 7) : ℝ)) ∧
        -- S = ξ² / χ ~ c_S t^{-1/21}
        (fun β : ℝ≥0 =>
            (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
              (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) :=
  by
  exact
    have h_three_positive_log_time_amplitudes := @Z6.three_positive_log_time_amplitudes
    have h_three_amplitude_intensity_asymptotics := @Z6.three_amplitude_intensity_asymptotics
    have h_subcritical_susceptibility_time_bijection_after_entry :=
      @Z6.subcritical_susceptibility_time_bijection_after_entry
    have h_criticalIntensity_lt_top := @Z6.criticalIntensity_lt_top
    have h_entry_walk_critical_intensity_lower_bound :=
      @Z6.entry_walk_critical_intensity_lower_bound
    have h_flow_variables := @Z6.flow_variables
    @Z6.logarithmic_corrections_of_inputs (@h_three_positive_log_time_amplitudes)
      (@h_three_amplitude_intensity_asymptotics)
      (@h_subcritical_susceptibility_time_bijection_after_entry) (@h_criticalIntensity_lt_top)
      (@h_entry_walk_critical_intensity_lower_bound) (@h_flow_variables)

end MainResults
end Z6

end
