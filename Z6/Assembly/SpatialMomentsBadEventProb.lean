module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.SpatialMomentsBadEventProb
public import Z6.Assembly.ConditionalSecondConcentration
public import Z6.Assembly.SpatialMomentsStoppingSetup

/-! # Assembly of the bad-event probability before the stop -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **The bad event is rare before the stop.** Under SH, for `N ≥ 12` and every `H ≥ 1` there is
`C_H`: at `t` in the stopped history with `M_(2N)(t) ≤ H ξ(t)^(2N)`, `d = λ(t)`, `s = t - 2
log(1/d)`, the pair probability of the complement of `{h_2(A), h_2(B) ≤ 2}` is at most `C_H
d^(3/5)`. -/
theorem spatial_moments_bad_event_prob (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  (if ¬(seedRadialMoment L βs βt 2 A' ≤ 2 ∧ seedRadialMoment L βs βt 2 B' ≤ 2) then 1 else 0)) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ)) := by
  exact spatial_moments_bad_event_prob_of_inputs conditional_second_concentration
    (fun _L _β hβ _N hN _H hH hY => spatial_moments_stopping_setup hβ hN hH hY) N hN
    δ M c₀ K K' hc₀ hc₀1

end Z6
