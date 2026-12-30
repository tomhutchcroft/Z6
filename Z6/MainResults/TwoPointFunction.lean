module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Z6.Statements.PercolationMeasure
public import Z6.Statements.Cluster
public import Z6.Statements.CriticalIntensity
public import Z6.Statements.Susceptibility
public import Z6.Statements.SpatialSecondMoment
public import Z6.Statements.MassiveProfile
import Z6.TwoPoint.Main

/-!
# Proof of `Z6.two_point_function` and `Z6.two_point_function_relative`

This module takes the asymptotics of the two-point function at every site from `Z6.TwoPoint.Main`. The public statements are
in `Z6.Statements.TwoPointFunction`.
-/

public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6
namespace MainResults

/-- Theorem `main:two-point` (The two-point function). -/
theorem two_point_function :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cS : ℝ, 0 < cS ∧
        let τ : ℝ≥0 → (Fin 6 → ℤ) → ℝ := fun β x => (percolationMeasure L β).real {ω | x ∈ cluster ω 0}
        let r : (Fin 6 → ℤ) → ℝ := fun x => Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)
        let ξ : ℝ≥0 → ℝ := fun β =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)
        -- `c_S` is the amplitude of `S = ξ²/χ`
        (fun β : ℝ≥0 => ξ β ^ 2 / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) ∧
        -- criticality
        (fun x => τ βc x) ~[cofinite] (fun x =>
          3 * 2 ^ (1 / 21 : ℝ) / (Real.pi ^ 3 * cS) * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4) ∧
        -- uniformly below criticality
        (∀ ε > 0, ∃ R : ℝ, 2 ≤ R ∧ ∀ x, R ≤ r x → ∀ β : ℝ≥0, 0 < β → β < βc →
          |cS * r x ^ 4 / (2 * Real.log (r x)) ^ (1 / 21 : ℝ) * τ β x
            - massiveProfile (r x / ξ β)| < ε) ∧
        -- bounds
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, 2 ≤ r x →
          c * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4 ≤ τ βc x ∧
          τ βc x ≤ C * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4 ∧
          ∀ β : ℝ≥0, 0 < β → β < βc →
            τ β x ≤ C * Real.log (r x) ^ (1 / 21 : ℝ) / r x ^ 4 * (1 + (ξ β)⁻¹) ^ (-c * r x) := by
  exact Z6.TwoPoint.two_point_function_clean

/-- Theorem `main:two-point`, the relative form. -/
theorem two_point_function_relative :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cS : ℝ, 0 < cS ∧
        let τ : ℝ≥0 → (Fin 6 → ℤ) → ℝ := fun β x => (percolationMeasure L β).real {ω | x ∈ cluster ω 0}
        let r : (Fin 6 → ℤ) → ℝ := fun x => Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)
        let ξ : ℝ≥0 → ℝ := fun β =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)
        (fun β : ℝ≥0 => ξ β ^ 2 / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) ∧
        ∀ B ε : ℝ, 0 < B → 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ x, R ≤ r x →
          ∀ β : ℝ≥0, 0 < β → β < βc → r x / ξ β ≤ B →
            |cS * r x ^ 4 / (2 * Real.log (r x)) ^ (1 / 21 : ℝ) * τ β x
              / massiveProfile (r x / ξ β) - 1| < ε := by
  exact Z6.TwoPoint.two_point_function_relative

end MainResults
end Z6

end
