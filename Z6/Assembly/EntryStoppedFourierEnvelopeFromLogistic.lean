module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogistic
public import Z6.Assembly.EntryFourierLogisticInequality
public import Z6.Assembly.EntryFourierGapAtInitialTimeOrCrossing

/-! # Entry stopped fourier envelope from logistic -/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The constant in the final envelope precedes the square stop constant. The intermediate inequality
is asserted from the first eligible crossing, or from β = 1/2 when the starting scale already
exceeds ρ. -/
theorem entry_stopped_fourier_envelope_from_logistic :
    ∃ εmax ρ C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < ρ ∧ 0 < C ∧ 0 < c ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let E (b : ℝ≥0) :=
        let τ := twoPoint L b
        let τ2 := τ ⋆ᵣ₊ τ
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
        let U := stop₃ b / susceptibility L b
        (flowG L b)⁻¹ - 1 + (H + 2 * U).toReal / flowG L b
      let βstar : ℝ≥0 := 1 / 2
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → βstar ≤ β → flowTime L β ≤ T →
        ∀ θ,
          let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹
          0 < phi L β θ ∧ 0 ≤ d θ ∧ phi L β θ ≤ C / (1 + chiReal L β * d θ) ∧
          DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
          (1 - E β) * reciprocal β - 1 ≤ timeDeriv L reciprocal β ∧
          (∀ b ∈ Set.Icc βstar β,
            (if ρ ≤ chiReal L βstar * d θ then b = βstar else
              chiReal L b * d θ = ρ ∧ ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < ρ) →
            let pull (a : ℝ) := E a.toNNReal * (flowG L a * chiReal L a)
            let A := ∫ a in (b : ℝ)..(β : ℝ), pull a
            let z (a : ℝ≥0) := (phi L a θ)⁻¹
            IntervalIntegrable pull volume (b : ℝ) (β : ℝ) ∧
            c * ρ ≤ z b - Real.exp A ∧
            Real.exp (flowTime L β - flowTime L b - A) * (z b - Real.exp A) ≤ z β) := by
  exact Z6.entry_stopped_fourier_envelope_from_logistic_of_inputs
    Z6.entry_fourier_logistic_inequality Z6.entry_fourier_gap_at_initial_time_or_crossing

end Z6
