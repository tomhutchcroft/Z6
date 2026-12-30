module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryCoarseSquareStopCloses
public import Z6.Assembly.EntryStoppedFourierEnvelopeFromLogistic
public import Z6.Proofs.EntryWalkHeatKernel
public import Z6.Assembly.EntryWalkInitialBounds
public import Z6.Assembly.EntryStoppedDriftDecayAndStopImprovement
public import Z6.Assembly.EntryCoarseBootstrapSetup
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Entry coarse square stop closes -/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

/-- The absolute Fourier bound precedes the choice Cstar > 2C. The exit time is the infimum with s₀
adjoined. -/
theorem entry_coarse_square_stop_closes :
    ∃ εmax Cenv C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < Cenv ∧ 0 < C ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 2 * C < Cstar →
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
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let exits : Set ℝ := {t | te ≤ t ∧ t ≤ entryS0 L ∧
        ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧ flowTime L b = t ∧ ¬ good b}
      let T := sInf (insert (entryS0 L) exits)
      T = entryS0 L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let χ := chiReal L β
        let f (θ : UnitAddTorus (Fin 6)) := ‖Jhat θ‖ / (1 + χ * d θ) ^ 4
        Integrable f ∧
        stop₃ β ≤ ENNReal.ofReal (Cenv * χ ^ 4 * ∫ θ, f θ) ∧
        Cenv * χ ^ 4 * (∫ θ, f θ) ≤ C * j * χ + C * j * entryR L ^ 6 ∧
        stop₃ β < ENNReal.ofReal (Cstar * j * χ) := by
  exact Z6.entry_coarse_square_stop_closes_of_inputs
    Z6.entry_stopped_fourier_envelope_from_logistic
    Z6.entry_walk_heat_kernel
    Z6.entry_walk_initial_bounds
    Z6.entry_stopped_drift_decay_and_stop_improvement
    Z6.entry_coarse_bootstrap_setup
    Z6.box_truncation
    (fun L hL β₂ hβ₂ =>
      Z6.subcritical_uniform_integrability (L := L) hL (β₂ := β₂) hβ₂)

end Z6
