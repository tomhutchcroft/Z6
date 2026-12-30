module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.StoppedFourierSusceptibilityDifference
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.StoppedFourierSquareSublevel

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Stopped Fourier square sublevel estimate -/

public section

namespace Z6

/-- The square stop is imposed throughout the history. The history starts at s₀/2, so x₀ is exp(s₀/2). -/
theorem stopped_fourier_square_sublevel (τ : ℝ) (hτ : 0 < τ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ flowTime L β → |ratio b - 1| ≤ τ) →
    ∀ m ≥ (0 : ℝ), (∫⁻ k in {k | phi L β k ≤ m}, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (C * (Real.exp (entryS0 L / 2) / chiReal L β + m / flowG L β)) := by
  exact stopped_fourier_square_sublevel_of_inputs
    stopped_fourier_susceptibility_difference stopped_scale_window
    τ hτ δ M c₀ K K' hc₀ hc₀₁

end Z6
