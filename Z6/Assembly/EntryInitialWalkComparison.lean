module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryInitialWalkComparison
public import Z6.Proofs.EntryWalkHeatKernel
public import Z6.Assembly.EntryWalkInitialBounds
public import Z6.Assembly.EntryWalkInitialScalarLimits

/-! # Assembly of the entry initial walk comparison -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- The two frequency thresholds use one radius and the comparisons use separate absolute constants. -/
theorem entry_initial_walk_comparison :
    ∃ C c radius : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < radius ∧
    let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    (∀ L : ℕ, 1 ≤ L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
      let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d θ := 1 - (Jhat θ).re
      (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
        ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
      Integrable (fun θ => ‖Jhat θ‖) volume ∧
      (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
      (∀ θ, torusFreqNorm θ ≤ radius / L →
        c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
        d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
      (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ) ∧
      (∀ β : ℝ≥0, β ≤ βe L →
        let χ := chiReal L β
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        1 - flowG L β ≤ C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) ∧
      0 < entryQJ L ∧ 0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
    Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0) := by
  exact entry_initial_walk_comparison_of_inputs entry_walk_heat_kernel
    entry_walk_initial_bounds entry_walk_initial_scalar_limits

end Z6
