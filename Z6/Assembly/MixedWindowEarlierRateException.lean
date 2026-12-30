module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.MixedWindowEarlierRateException
import Z6.Evolution.Generator
import Z6.Assembly.MomentGenerator
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-! # Assembly of the mixed-window earlier-rate exception -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem mixed_window_earlier_rate_exception (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    let Gs := flowG L βs
    let D := attachRate L βs 1
    let f A := max (D A - 3 / 2) 0
    let Y (b : ℝ) := volumeBiasedReal L b.toNNReal (finLift f)
    Y βs ≤ C * (eta1 L βs).toReal ∧
    (∀ b ∈ Set.Icc βs β,
      let v := finLift (fun A => (attachRate L b 1 A - 1) * f A)
      Integrable (fun q => v q.1) (rootedLaw L b) ∧
      DifferentiableWithinAt ℝ Y (Set.Ici 0) b ∧
      timeDeriv L Y b ≤ volumeBiasedReal L b v ∧
      volumeBiasedReal L b v ≤ Real.sqrt ((eta1 L b).toReal * Y b / Gs)) ∧
    volumeBiased L β (finLift fun A => if 2 < D A then 1 else 0) ≤
      ENNReal.ofReal (C * (1 + h) ^ 2 * d / flowG L β) := by
  exact mixed_window_earlier_rate_exception_of_inputs.{0}
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    (fun _L hL _β hβ => moment_generator hL hβ)
    stopped_scale_window
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    δ M c₀ K K' hc₀ hc₀₁

end Z6
