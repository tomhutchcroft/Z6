module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.BetaDifferenceOnCommonBoundaryWindow
import Z6.Assembly.StoppedScaleWindow

/-! # Intensity difference on the common-boundary window -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem beta_difference_on_common_boundary_window (A : ℝ) (hA : 0 < A)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        ∀ (r : ℝ), d ^ A ≤ r → 0 < r → r < 1 →
        ∀ βr : ℝ≥0, (βr : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L βr → chiReal L βr = r * x →
          (1 - r) / (2 * G * r * x) ≤ (β : ℝ) - (βr : ℝ) ∧
            (β : ℝ) - (βr : ℝ) ≤ 1 / (G * r * x) := by
  exact beta_difference_on_common_boundary_window_of_inputs
    stopped_scale_window A hA δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
