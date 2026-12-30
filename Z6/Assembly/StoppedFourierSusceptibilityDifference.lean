module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.StoppedFourierSusceptibilityDifference
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the stopped Fourier susceptibility difference -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The unscaled L² norm is for Haar probability on the unit torus. -/
theorem stopped_fourier_susceptibility_difference (Q : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ flowTime L β → Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
      (∫ k, phi L b k ^ 4 ∂nuMeasure L b) ≤ Q) →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
    let f (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := (chiReal L b : ℂ) * phiHat L b k
    let a (b : ℝ≥0) := chiReal L b ^ 3 / corrLength L b ^ 6
    a βy ≤ a β ∧ eLpNorm (fun k => f β k - f βy k) 2 volume ≤
      ENNReal.ofReal (C * Real.sqrt (a β) / (flowG L β * Real.sqrt (chiReal L βy))) := by
  exact stopped_fourier_susceptibility_difference_of_inputs
    (fun L hL β hβ => @entry_pivotal_pointwise_inequalities L hL β hβ)
    stopped_scale_window Q δ M c₀ K K' hc₀ hc₀₁

end Z6
