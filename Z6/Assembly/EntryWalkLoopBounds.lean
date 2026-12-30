module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryWalkLoopBounds
public import Z6.Proofs.EntryWalkHeatKernel

/-!
# Walk loop bounds from the heat kernel estimate
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

private theorem walkLoopHeatKernelInput :
    ∃ C c radius : ℝ, 0 < C ∧ 0 < c ∧ 0 < radius ∧
      ∀ L : ℕ, 1 ≤ L →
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
        (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ) := by
  exact entry_walk_heat_kernel

theorem entry_walk_loop_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, β < 1 →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
      let U2 := U ⋆ᵣ₊ U
      (⨆ z, (J ⋆ᵣ₊ (U ⋆ᵣ₊ U2)) z) ≤
        ENNReal.ofReal (C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))) ∧
      (⨆ z, (J ⋆ᵣ₊ (U2 ⋆ᵣ₊ U2)) z) ≤
        ENNReal.ofReal (C * entryJ L * (1 - (β : ℝ))⁻¹) := by
  exact entry_walk_loop_bounds_of_inputs walkLoopHeatKernelInput

end Z6
