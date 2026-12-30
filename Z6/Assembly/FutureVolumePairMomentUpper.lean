module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureVolumePairMomentUpper
public import Z6.Assembly.FutureWiredSeedPairComparison
public import Z6.Assembly.StoppedFutureVolumeMarks

/-! # Assembly of the future volume pair moment upper bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. -/
theorem future_volume_pair_moment_upper
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        let moment := fun b i j =>
          E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
            (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
        ∀ i j : ℕ,
          Efin βs (fun A B => U βs βt i A * U βs βt j B) < ⊤ ∧
          moment βt i j ≤ ENNReal.ofReal (flowG L βs / flowG L βt) *
            Efin βs (fun A B => U βs βt i A * U βs βt j B) := by
  exact future_volume_pair_moment_upper_of_inputs
    (fun δ M c₀ K K' hc₀ hc₀1 => future_wired_seed_pair_comparison δ M c₀ K K' hc₀ hc₀1)
    (fun n δ M c₀ K K' hc₀ hc₀1 => stopped_future_volume_marks n δ M c₀ K K' hc₀ hc₀1)
    n δ M c₀ K K' hc₀ hc₀1

end Z6
