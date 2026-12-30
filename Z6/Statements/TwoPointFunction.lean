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
import Z6.MainResults.TwoPointFunction

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6

/-- Theorem `main:two-point` (The two-point function). The pointwise two-point function in six dimensions, stated with public library definitions only.

For every sufficiently large range `L` the critical intensity `β_c` is finite and positive, and
there is a constant `c_S > 0` with the following properties. Here `τ_β(x)` is the probability that
`0` and `x` are connected, `|x|` is the Euclidean norm, `χ` is the susceptibility, and `ξ(β)` is
the correlation length, the root mean square displacement `(χ⁻¹ 𝔼 ∑_{x ∈ K} |x|²)^{1/2}`.

* Amplitude: `ξ² / χ ~ c_S (log χ)^{-1/21}` as `β` increases to `β_c`. This is the last clause of
  `Z6.logarithmic_corrections`, and it determines `c_S`. So `c_S` is the constant of that theorem;
  see `amplitude_unique` and `same_amplitude` in `Z6.TwoPoint.Corollaries`.
* Criticality: `τ_{β_c}(x) ~ 3 · 2^{1/21} / (π³ c_S) · |x|^{-4} (log |x|)^{1/21}` as `|x| → ∞`.
* Below criticality: `c_S |x|⁴ (2 log |x|)^{-1/21} τ_β(x)` differs from `massiveProfile (|x| /
  ξ(β))` by an error which tends to zero as `|x| → ∞`, uniformly over `0 < β < β_c`.
* Bounds: for all `|x| ≥ 2` the critical two-point function lies between two multiples of
  `|x|^{-4} (log |x|)^{1/21}`. For `0 < β < β_c` the upper bound holds with the additional factor
  `(1 + 1/ξ(β))^{-c |x|}`, which is exponentially small when `|x|` is much larger than `ξ(β)`.

The constants `c` and `C` depend on `L` only.  -/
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
  exact Z6.MainResults.two_point_function

/-- The relative form of the main theorem, stated with public library definitions only. For every
bound `B`, the ratio of `c_S |x|⁴ (2 log |x|)^{-1/21} τ_β(x)` to `massiveProfile (|x| / ξ(β))`
tends to one as `|x| → ∞`, uniformly over `0 < β < β_c` with `|x| ≤ B ξ(β)`. The constant `c_S` is
the one of `two_point_function` and of `Z6.logarithmic_corrections`. Source: `main:two-point`.
-/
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
  exact Z6.MainResults.two_point_function_relative

end Z6

end
