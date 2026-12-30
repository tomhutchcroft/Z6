module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.FutureSeedVolumeMomentBound
import Z6.Foundations.TreeGraph
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.MomentGenerator
import Z6.Assembly.StoppedScaleWindow
import Z6.Evolution.FutureSeedMomentRemainderPairs

/-! # Future seed moment remainder pairs -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. The bound with one other mark uses the other endpoint of the pair.
Cs is fixed as in the preceding seed bound. -/
theorem future_seed_moment_remainder_pairs
    (n : ℕ) (Cs : ℕ → ℝ) (hCs : ∀ i, i < n → 0 < Cs i)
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
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let Efin := fun b (f : Finset Site → Finset Site → ℝ≥0∞) =>
          E b (fun A B => finLift (fun A' => finLift (f A') B) A)
        let G := flowG L βs
        let R := fun i (A : Finset Site) => ENNReal.ofReal
          (Cs i * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) *
            (1 + normalizedVolume L βs (A : Set Site) ^ i))
        ∀ i : ℕ, i < n →
          Efin βs (fun A _ => R i A) ≤ ENNReal.ofReal (C * d) ∧
          Efin βs (fun _ B => R i B) ≤ ENNReal.ofReal (C * d) ∧
          ∀ j : ℕ, j < n →
            Efin βs (fun A B => R i A * U βs βt j B) ≤ ENNReal.ofReal (C * d) ∧
            Efin βs (fun A B => U βs βt j A * R i B) ≤ ENNReal.ofReal (C * d) := by
  exact future_seed_moment_remainder_pairs_of_inputs
    future_seed_volume_moment_bound @first_second_attach_rate_bounds @moment_generator
    stopped_scale_window n Cs hCs δ M c₀ K K' hc₀ hc₀1

end Z6
