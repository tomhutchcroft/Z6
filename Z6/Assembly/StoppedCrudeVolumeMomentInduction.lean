module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedCrudeVolumeMomentInduction
public import Z6.Assembly.NormalizedVolumeMomentEvolution
public import Z6.Assembly.StoppedPairVolumeMomentBounds
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the stopped crude volume moment induction -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The pure terms are the two endpoints of the sum for k ≥ 3. The damping uses the coefficient Cp of
the first one-end estimate. The entry volume bounds are discussed at base:moments. -/
theorem stopped_crude_volume_moment_induction
    (n : ℕ) (Cp : ℝ) (hCp : 0 < Cp)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        (∀ k : ℕ, 3 ≤ k → k ≤ n →
          moment βt (k - 1) 0 < ⊤ ∧ moment βt 0 (k - 1) < ⊤ ∧
          ((k : ℝ) + 1) * ((moment βt 0 (k - 1)).toReal + (moment βt (k - 1) 0).toReal) / 2 =
            ((k : ℝ) + 1) * (moment βt (k - 1) 0).toReal ∧
          ((k : ℝ) - 2) / 2 ≤ 2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L βt -
            ((k : ℝ) + 1) * (1 + Cp * (1 + h) * Real.sqrt (d / G ^ 3))) ∧
        ∀ k : ℕ, 2 ≤ k → k ≤ n →
          z βt k ≤ C k / G ^ (k - 2) := by
  exact stopped_crude_volume_moment_induction_of_inputs
    (fun L hL β hβ k hk => normalized_volume_moment_evolution hL hβ k hk)
    (fun n δ M c₀ K K' hc₀ hc₀1 => stopped_pair_volume_moment_bounds n δ M c₀ K K' hc₀ hc₀1)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    n Cp hCp δ M c₀ K K' hc₀ hc₀1

end Z6
