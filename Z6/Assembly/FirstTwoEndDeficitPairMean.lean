module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.NormalizedRemovalPivotalMoments
public import Z6.Assembly.PathSwitchingCollapseIdentity
public import Z6.Proofs.FirstTwoEndDeficitPairMean

/-! # Assembly of the first two-end deficit pair mean -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
/-- The pair-law denominator is Gχ², and its cluster volumes cancel those in M₁. -/
theorem first_two_end_deficit_pair_mean (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Md (m : ℕ+) (A F : Set Site) :=
          finLift (fun A' => finLift (clockPairDeficit L β m A') F) A
        (∀ (A F : Finset Site), Disjoint A F → A.Nonempty → F.Nonempty →
          ∀ m : ℕ+, (m = 1 ∨ m = 2) →
            clockPairDeficit L β m A F ≤ attachRate L β 1 A * attachRate L β m F) ∧
        pair (fun A F => ENNReal.ofReal (Md 1 A F)) =
          ENNReal.ofReal (pathDeficit L β 2 / (G ^ 3 * χ ^ 4)) ∧
        pair (fun A F => ENNReal.ofReal (Md 1 A F)) ≤ ENNReal.ofReal (C * lam ^ (1 - ν)) := by
  exact first_two_end_deficit_pair_mean_of_inputs
    path_switching_collapse_identity normalized_removal_pivotal_moments ν hν δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
