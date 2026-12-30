module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryEarlyVarianceDamping
public import Z6.Assembly.EntryFourierVarianceDampingOde
public import Z6.Assembly.EntrySecondAttachmentDampingOde

/-! # Early variance damping assembly -/

public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Retain the dyadic assumptions all the way back to susceptibility one. The damping interval begins
at tₑ. Uniformity as L tends to infinity allows the range threshold to follow the fixed constants
of the dyadic assumptions. -/
theorem entry_early_variance_damping (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K3 := fun β =>
        let τ := twoPoint L β
        J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
      let K4 := fun β =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      te ≤ T →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
        c₀ ≤ flowG L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
        (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
        |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
        (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal
          (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 2 +
          C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal
          (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 4 +
          C * entryJ L ^ 2 * entryR L ^ 2) := by
  exact entry_early_variance_damping_of_inputs
    entry_fourier_variance_damping_ode
    entry_second_attachment_damping_ode
    c₀ C₀ hc₀ hC₀

end Z6
