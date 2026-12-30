module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry

/-!
# Conditional second-moment concentration

The interpolation and bad-event estimates give the two bounds on a common range of `L`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The interpolation estimate supplies the second-moment bound with `C` independent of `H`. The
bad-event estimate supplies the pair marginal bound. -/
theorem conditional_second_concentration_of_inputs
    (h_conditional_second_interpolation :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        (∀ i : Fin 6,
          volumeBiased L βs (finLift fun A =>
              ‖iteratedDeriv 2 (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ)) 0‖ₑ ^ 2) ≤
            ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2)) ∧
        volumeBiased L βs (finLift fun A =>
            ENNReal.ofReal (((seedRadialMoment L βs βt 2 A).toReal - 1) ^ 2)) ≤
          ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2))
    (h_conditional_second_bad_event :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ)))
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
  obtain ⟨C, hInterpolation⟩ := h_conditional_second_interpolation δ M c₀ K K' hc₀ hc₀1
  refine ⟨C, ?_⟩
  intro H hH
  obtain ⟨LInterpolation, hSecond⟩ := hInterpolation H hH
  obtain ⟨CH, LBadEvent, hBadEvent⟩ := h_conditional_second_bad_event δ M c₀ K K' hc₀ hc₀1 H hH
  refine ⟨CH, max LInterpolation LBadEvent, ?_⟩
  intro L hL T hHistory βt hCritical hEntry hStop βs hTime hMoment
  have hSecondAt := hSecond L ((le_max_left _ _).trans hL) T hHistory
    βt hCritical hEntry hStop βs hTime hMoment
  have hBadEventAt := hBadEvent L ((le_max_right _ _).trans hL) T hHistory
    βt hCritical hEntry hStop βs hTime hMoment
  exact ⟨hSecondAt.2, hBadEventAt.1.trans hBadEventAt.2⟩

end Z6
