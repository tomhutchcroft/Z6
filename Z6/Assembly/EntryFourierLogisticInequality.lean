module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryFourierLogisticInequality
public import Z6.Assembly.EntryDeletionSpectrumBounds
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
public import Z6.Assembly.EntryWalkInitialBounds
public import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
public import Z6.Assembly.EntryCoarseBootstrapSetup
public import Z6.Assembly.SigmaTransformEqRayleigh
public import Z6.Assembly.EntryStoppedForcingBeforeVarianceTransient

/-! # Assembly of the entry Fourier logistic inequality -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- R is the real Rayleigh coefficient by reflection. -/
theorem entry_fourier_logistic_inequality :
    ∃ εmax : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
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
      let βstar : ℝ≥0 := 1 / 2
      let E (b : ℝ≥0) :=
        let τ := twoPoint L b
        let τ2 := τ ⋆ᵣ₊ τ
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
        let U := stop₃ b / susceptibility L b
        (flowG L b)⁻¹ - 1 + (H + 2 * U).toReal / flowG L b
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        βstar ≤ β → flowTime L β ≤ T →
        let pull (b : ℝ) := E b.toNNReal * (flowG L b * chiReal L b)
        0 ≤ E β ∧ E β ≤ C * entryJ L * (1 + flowTime L β) ∧
        IntervalIntegrable pull volume (βstar : ℝ) (β : ℝ) ∧
        (∫ b in (βstar : ℝ)..(β : ℝ), pull b) ≤ C * entryJ L * entryR L ^ 4 ∧
        ∀ θ : UnitAddTorus (Fin 6),
          let f (b : ℝ) := Real.log (phi L b.toNNReal θ)
          0 < phi L β θ ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
          susceptibility L β < ⊤ ∧
          (⨆ z, (J ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) < ⊤ ∧
          stop₃ β < ⊤ ∧
          DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
          timeDeriv L f β = (markRayleigh L β θ).re - 1 ∧
          (markRayleigh L β θ).re - 1 ≤ -1 + phi L β θ + E β := by
  exact entry_fourier_logistic_inequality_of_inputs
    entry_deletion_spectrum_bounds
    (fun _L hL _β hβ θ => fourier_attachment_second_evolution hL hβ θ)
    entry_walk_initial_bounds
    entry_stopped_dyadic_history_and_kernel_bounds
    entry_coarse_bootstrap_setup
    (fun _L _β hβ θ => sigma_transform_eq_rayleigh hβ θ)
    entry_stopped_forcing_before_variance_transient

end Z6
