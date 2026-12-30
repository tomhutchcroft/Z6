module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Proofs.AlternatingSmallSeedScale
import Z6.Proofs.SmallSeedIntensityAndLikelihoodAlt
import Z6.Assembly.StoppedScaleWindow

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-! # Alternating small-seed scale -/

public section

namespace Z6

/-- The earlier intensity is chosen by its susceptibility. -/
theorem alternating_small_seed_scale (γ : ℝ) (hγ : 0 < γ) (htr : γ ≤ 2e-6)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let p := volumeBiased L β (fun A =>
          if normalizedVolume L β A < lam ^ γ then 1 else 0)
        ∃ βy : ℝ≥0, βy < β ∧
          chiReal L βy / chiReal L β = flowB L β * lam ^ (γ / 2) ∧
          ((β : ℝ) - βy) * Real.sqrt (lam ^ γ * zetaReal L β) ≤ 2 ∧
          p ≤ ENNReal.ofReal (C * chiReal L βy / chiReal L β) ∧
          C * chiReal L βy / chiReal L β ≤ C * M * lam ^ (γ / 2) := by
  exact alternating_small_seed_scale_of_inputs
    small_seed_intensity_and_likelihood stopped_scale_window
    γ hγ htr δ M c₀ K K' hc₀ hc₁

end Z6
