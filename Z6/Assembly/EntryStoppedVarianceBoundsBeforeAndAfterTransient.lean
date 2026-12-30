module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryStoppedVarianceBoundsBeforeAndAfterTransient
public import Z6.Assembly.EntryEarlyVarianceDamping
public import Z6.Assembly.EntryStoppedDyadicHistoryAndKernelBounds
public import Z6.Assembly.EntryCoarseBootstrapSetup

/-! # Entry stopped variance bounds before and after transient -/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The stronger estimates are after a fixed multiple of R past tₑ. The transient constants may depend
on the fixed square stop. -/
theorem entry_stopped_variance_bounds_before_and_after_transient :
    ∃ εmax C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ Cearly K : ℝ, 0 < Cearly ∧ 0 < K ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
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
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let R := entryR L
      let τ := twoPoint L β
      let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z
      let A := ⨆ θ, markVariance L β θ
      H ≤ ENNReal.ofReal (Cearly * j * (1 + flowTime L β)) ∧
      A ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 2) ∧
      eta2 L β ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 4) ∧
      (te + K * R ≤ flowTime L β →
        A + eta1 L β ≤ ENNReal.ofReal (C * j ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * j ^ 2 * R ^ 2)) := by
  exact Z6.entry_stopped_variance_bounds_before_and_after_transient_of_inputs
    Z6.entry_early_variance_damping Z6.entry_stopped_dyadic_history_and_kernel_bounds
    Z6.entry_coarse_bootstrap_setup

end Z6
