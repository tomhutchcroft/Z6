module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedRefinedPairVolumeMomentBound
public import Z6.Assembly.StoppedSingleFutureVolumeMarkEvolution
public import Z6.Assembly.FutureVolumePairMomentUpper
public import Z6.Proofs.FutureSeedVolumeMomentBound
public import Z6.Proofs.FutureSeedMomentRemainderPairs
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the stopped refined pair volume moment bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. -/
theorem stopped_refined_pair_volume_moment_bound
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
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
        let G := flowG L βs
        let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
        E βs (fun A _ => finLift (fun F => if 2 < attachRate L βs 1 F then 1 else 0) A) ≤ 2 * eta1 L βs ∧
        ∀ (i j : ℕ), i < n → j ≤ 1 →
          moment βt i j ≤ ENNReal.ofReal ((1 + C * err) * z βt (i + 1) + C * d) ∧
          moment βt i j ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * z βt (i + 1) + C * d) := by
  exact stopped_refined_pair_volume_moment_bound_of_inputs
    (fun n δ M c₀ K K' hc₀ hc₀1 =>
      stopped_single_future_volume_mark_evolution n δ M c₀ K K' hc₀ hc₀1)
    (fun n δ M c₀ K K' hc₀ hc₀1 => future_volume_pair_moment_upper n δ M c₀ K K' hc₀ hc₀1)
    (fun n i hi δ M c₀ K K' hc₀ hc₀1 =>
      future_seed_volume_moment_bound n i hi δ M c₀ K K' hc₀ hc₀1)
    (fun n Cs hCs δ M c₀ K K' hc₀ hc₀1 =>
      future_seed_moment_remainder_pairs n Cs hCs δ M c₀ K K' hc₀ hc₀1)
    (fun L hL β hβ => moment_generator hL hβ)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 =>
      stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    n δ M c₀ K K' hc₀ hc₀1

end Z6
