module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedFutureVolumeMarks
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.FutureVolumeTransport

/-! # Assembly of the stopped future volume marks -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. -/
theorem stopped_future_volume_marks
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let Site := Fin 6 → ℤ
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
          ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
      ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧ flowTime L βs = s ∧
        chiReal L βs = d ^ (10 * (n + 1)) * chiReal L βt ∧
        ∀ i : ℕ,
          (∀ A : Finset Site, A.Nonempty →
            (∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw βs βt) < ⊤) ∧
          volumeBiased L βs (finLift (U βs βt i)) = ENNReal.ofReal (z βt (i + 1)) := by
  exact stopped_future_volume_marks_of_inputs
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    (fun κ hκ => future_volume_transport κ hκ)
    n δ M c₀ K K' hc₀ hc₀1

end Z6
