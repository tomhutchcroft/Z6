module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.StoppedTreeNormalizedVolumeBound

/-! # Future seed volume moment bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. The seed is any nonempty finite wired set. -/
theorem future_seed_volume_moment_bound
    (n i : ℕ) (hi : i < n)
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
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        ∀ A : Finset Site, A.Nonempty →
          let G := flowG L βs
          let Z := normalizedVolume L βs (A : Set Site)
          U βs βt i A ≤ ENNReal.ofReal (C / G * z βt (i + 1) +
            C * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) * (1 + Z ^ i)) := by
  exact future_seed_volume_moment_bound_of_inputs
    @future_volume_exterior_formula @future_volume_sprinkling stopped_scale_window
    stopped_tree_normalized_volume_bound n i hi δ M c₀ K K' hc₀ hc₀1

end Z6
