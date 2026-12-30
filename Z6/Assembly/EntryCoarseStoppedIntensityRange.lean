module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryCoarseStoppedIntensityRange
public import Z6.Assembly.EntryCoarseBootstrapSetup
public import Z6.Assembly.EntryInitialWalkComparison
public import Z6.Assembly.ChiBijection

/-! # Assembly of the coarse stopped intensity range -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The three stopped bounds hold on the entire interval of integration. -/
theorem entry_coarse_stopped_intensity_range :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ε₀ Cstar T : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 2 → 0 < Cstar →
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
      te ≤ T → T ≤ entryS0 L →
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L γ → flowTime L γ ≤ T → good γ) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        βe ≤ β ∧ (β : ℝ) - βe ≤ 2 * Real.exp (-te) ∧ (β : ℝ) ≤ 2 ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 := by
  exact entry_coarse_stopped_intensity_range_of_inputs
    entry_coarse_bootstrap_setup entry_initial_walk_comparison
    (fun L hL => chi_bijection hL)

end Z6
