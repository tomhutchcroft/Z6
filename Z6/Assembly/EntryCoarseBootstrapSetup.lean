module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryCoarseBootstrapSetup
public import Z6.Assembly.EntryInitialWalkComparison
public import Z6.Assembly.EntryDeletionSpectrumBounds
public import Z6.Assembly.GForcingIdentity
public import Z6.Assembly.EntryPositiveTreeContractions
public import Z6.Assembly.EntryWalkInitialBounds
public import Z6.Assembly.ChiBijection

/-! # Assembly of the entry coarse bootstrap setup -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- The first exit time is the infimum of the violating times with s₀ adjoined. Choose the small
tolerance and square threshold before L. -/
theorem entry_coarse_bootstrap_setup :
    ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
    ∀ Cstar : ℝ, Cmin ≤ Cstar →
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
      let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
        ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
      let T := sInf (insert (entryS0 L) exits)
      (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
      0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
      stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
      stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
      |gRate L βe| ≤ Cg * entryJ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L β → flowTime L β ≤ T → good β) := by
  exact entry_coarse_bootstrap_setup_of_inputs
    entry_initial_walk_comparison entry_deletion_spectrum_bounds
    (fun L _hL β _hβ => g_forcing_identity _hL _hβ)
    entry_positive_tree_contractions entry_walk_initial_bounds
    (fun L _hL => chi_bijection _hL)

end Z6
