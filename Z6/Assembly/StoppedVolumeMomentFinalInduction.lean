module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedVolumeMomentFinalInduction
public import Z6.Assembly.StoppedRefinedPairVolumeMomentBound
public import Z6.Assembly.NormalizedVolumeMomentEvolution
public import Z6.Assembly.StoppedLowNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the stopped volume moment final induction -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- Interpolation is recorded by its upper bound by the larger endpoint moment. The entry volume
bounds are discussed at base:moments. -/
theorem stopped_volume_moment_final_induction
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let Site := Fin 6 → ℤ
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
        rootBracket L b (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
          ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
      let moment := fun b i j =>
        E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
          (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
      ∀ k : ℕ, 3 ≤ k → k ≤ n →
        (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = k - 1 →
          moment βt i j ≤ max (moment βt (k - 2) 1) (moment βt 1 (k - 2))) ∧
        timeDeriv L (fun b : ℝ => z b.toNNReal k) βt + ((k : ℝ) - 2) / 2 * z βt k ≤
          C * z βt (k - 1) ∧
        z βt k ≤ C := by
  exact stopped_volume_moment_final_induction_of_inputs
    stopped_refined_pair_volume_moment_bound
    (fun L hL β hβ k hk => normalized_volume_moment_evolution hL hβ k hk)
    stopped_low_normalized_volume_moments
    stopped_scale_window n δ M c₀ K K' hc₀ hc₀1

end Z6
