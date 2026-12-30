module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.NormalizedRemovalPivotalMoments
public import Z6.Assembly.PathSwitchingCollapseIdentity
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Proofs.FirstTwoEndDeficitPairMean
public import Z6.Proofs.SecondTwoEndDeficitPairMean

/-! # Assembly of the second two-end deficit pair mean -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The pointwise truncation estimate holds for each fixed tail order and all positive cutoffs. The
mean bound uses the cutoff λ to the power minus ν over two and a sufficiently high order chosen
before the range threshold. -/
theorem second_two_end_deficit_pair_mean (ν : ℝ) (hν : 0 < ν) (j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ Cj > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
        let ζ := zetaReal L β
        let Md (m : ℕ+) (A F : Set Site) :=
          finLift (fun A' => finLift (clockPairDeficit L β m A') F) A
        (∀ h a a' : ℝ, 0 < h → 0 ≤ a' → a' ≤ a →
          a ^ 2 - a' ^ 2 ≤ 2 * h * ζ * (a - a') + (if h * ζ < a then a ^ 2 else 0)) ∧
        (∀ (A F : Finset Site), Disjoint A F → A.Nonempty → F.Nonempty →
          ∀ h : ℝ, 0 < h → clockPairDeficit L β 2 A F ≤
            2 * h * clockPairDeficit L β 1 A F + Cj * (G ^ 2)⁻¹ * h ^ (-(j : ℤ))) ∧
        pair (fun A F => ENNReal.ofReal (Md 2 A F)) ≤ ENNReal.ofReal (C * lam ^ (1 - ν)) := by
  exact Z6.second_two_end_deficit_pair_mean_of_inputs
    (Z6.first_two_end_deficit_pair_mean_of_inputs
      Z6.path_switching_collapse_identity
      Z6.normalized_removal_pivotal_moments)
    Z6.stopped_normalized_volume_moments
    Z6.stopped_scale_window ν hν j δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
