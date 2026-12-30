module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Proofs.EndpointAndFourierEnergyFeedback
public import Z6.Assembly.SmoothedEndpointWeakFeedback
public import Z6.Assembly.TwoPointFourierEnergyFeedback

/-! # Assembly of the endpoint and Fourier energy feedback -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The suprema start at one fixed entry time. The additional premises spell out the coarse norm and
early scale data. -/
theorem endpoint_and_fourier_energy_feedback (Cb Ce : ℝ) (hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryEarlyG Cb L → EntryWeakThreeHalves Cb Ce L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βe : ℝ≥0, βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let Past := {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}
      let J := 1 + ⨆ b : Past, ENNReal.ofReal (markedSquareIntegral L b.1)
      let H := Real.log (1 / flowLambda L β)
      (⨆ b : Past, (latticeWeakNorm L b.1 (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L b.1 (x - y))) ^ 3) ≤
        ENNReal.ofReal C * (1 + ENNReal.ofReal (H ^ 4) * J) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
        ENNReal.ofReal Cₚ * (1 + ENNReal.ofReal (H ^ 4) * J) := by
  exact endpoint_and_fourier_energy_feedback_of_inputs
    (fun Cb Ce hCe δ M c₀ K K' hc₀ hc₀1 =>
      smoothed_endpoint_weak_feedback Cb Ce hCe δ M c₀ K K' hc₀ hc₀1)
    (fun Cb Ce hCe p hp δ M c₀ K K' hc₀ hc₀1 =>
      two_point_fourier_energy_feedback Cb Ce hCe p hp δ M c₀ K K' hc₀ hc₀1)
    Cb Ce hCe δ M c₀ K K' hc₀ hc₀1

end Z6
