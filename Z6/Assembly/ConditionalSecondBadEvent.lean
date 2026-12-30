module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.ConditionalSecondBadEvent
public import Z6.Assembly.ConditionalSecondInterpolation
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the conditional second-moment bad event bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- **Chebyshev bound on `h_2 > 2`.** Under SH, for every `H ≥ 1` there is `C_H`: at `t` in the
stopped history, `d = λ(t)`, `s = t - 2 log(1/d)`, if `M_24(t) ≤ H ξ(t)^24` then, with `E = {h_2 >
2}`, `P_(p,s)(E) ≤ P̂_s(E) + √(2d P̂_s(E)) ≤ C_H d^(3/5)`. -/
theorem conditional_second_bad_event
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  (if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A' then 1 else 0)) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          volumeBiased L βs (finLift fun A =>
            if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0) +
            ENNReal.ofReal (Real.sqrt (2 * flowLambda L βt * (volumeBiased L βs (finLift fun A =>
            if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0)).toReal)) ∧
        volumeBiased L βs (finLift fun A =>
            if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0) +
            ENNReal.ofReal (Real.sqrt (2 * flowLambda L βt * (volumeBiased L βs (finLift fun A =>
            if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0)).toReal)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ)) := by

  exact conditional_second_bad_event_of_inputs conditional_second_interpolation
    (fun L hL β hβ => moment_generator hL hβ) stopped_scale_window δ M c₀ K K' hc₀ hc₀1

end Z6
