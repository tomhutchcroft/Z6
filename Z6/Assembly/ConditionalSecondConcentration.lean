module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.ConditionalSecondConcentration
public import Z6.Assembly.ConditionalSecondInterpolation
public import Z6.Assembly.ConditionalSecondBadEvent

/-! # Assembly of the conditional second-moment concentration -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- **Conditional second-moment concentration.** Under SH, there is `C` (independent of `H`) such that
for every `H ≥ 1` there is `C_H` with: at `t` in the stopped history, `d = λ(t)`, `s = t - 2
log(1/d)`, if `M_24(t) ≤ H ξ(t)^24` then `‖h_2 - 1‖_(L²(P̂_s)) ≤ C H d^(3/10)` and `P_(p,s)(h_2(A)
> 2) ≤ C_H d^(3/5)`.
The range threshold `L₀` is chosen after `H`. -/
theorem conditional_second_concentration
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        volumeBiased L βs (finLift fun A =>
            ENNReal.ofReal (((seedRadialMoment L βs βt 2 A).toReal - 1) ^ 2)) ≤
          ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2) ∧
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  (if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A' then 1 else 0)) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ)) := by
  exact conditional_second_concentration_of_inputs conditional_second_interpolation
    conditional_second_bad_event δ M c₀ K K' hc₀ hc₀1

end Z6
