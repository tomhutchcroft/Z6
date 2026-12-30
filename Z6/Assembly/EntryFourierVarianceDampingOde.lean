module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryFourierVarianceDampingOde
public import Z6.Assembly.EntryDeletionSpectrumBounds
public import Z6.Proofs.EntryPairEnergyTreeBound
public import Z6.Assembly.EntryPositiveScaleDecomposition
public import Z6.Foundations.TreeGraphBounds
public import Z6.Assembly.EntryWalkInitialBounds
public import Z6.Assembly.FourierResidualUnnormalizedDerivative
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Assembly of the entry Fourier variance damping ODE -/

public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal ComplexConjugate

namespace Z6

/-- Take L large after fixing the dyadic hypothesis constants. -/
theorem entry_fourier_variance_damping_ode (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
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
      (∀ θ, markVariance L βe θ ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2)) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
        let A := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
        DifferentiableWithinAt ℝ A (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L A β + c * A β ≤ C * entryJ L ^ 2 ∧
        markVariance L β θ ≤ ENNReal.ofReal
          (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 2 +
          C * entryJ L ^ 2) := by
  exact entry_fourier_variance_damping_ode_of_inputs
    entry_deletion_spectrum_bounds
    (fun L β hβ b hb => entry_pair_energy_tree_bound hβ b hb)
    entry_positive_scale_decomposition
    tree_graph_bounds
    entry_walk_initial_bounds
    (fun L hL β hβ θ => fourier_residual_unnormalized_derivative hL hβ θ)
    box_truncation
    (fun L hL β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    c₀ C₀ hc₀ hC₀

end Z6
