module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryWalkWeightedDyadicBound
import Z6.Assembly.EntryPositiveScaleDecomposition
import Z6.Assembly.EntryWalkInitialBounds

/-! # Weighted dyadic bounds on the walk interval -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- The three dyadic hypotheses hold throughout the walk interval. The display singles out orders 1, 2
and 1. The other dyadic conclusions apply on the same interval, with each set of fixed integer
orders preceding its constants. -/
theorem entry_walk_weighted_dyadic_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K1 := J ⋆ᵣ₊ τ
        let K2 := J ⋆ᵣ₊ τ2
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        (β : ℝ≥0∞) < criticalIntensity L ∧
        c ≤ flowG L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2 ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * K2 z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L * χ) ∧
        (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C * entryJ L) ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal (C * entryJ L * (1 + Real.log χ)) ∧
        (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
          ENNReal.ofReal (C * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
        (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C * entryJ L ^ 2 * χ) ∧
        (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C * entryJ L ^ 2 * χ ^ 2)) ∧
    (∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let χ := chiReal L β
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
          | 0 => atom
          | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
        (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
            (if a = 0 then atom z else 0) +
              ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
          ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
            let Y := (2 : ℝ) ^ n
            (∑' z, pieces n z) ≤ ENNReal.ofReal (C' * Y ^ r) ∧
            (⨆ z, pieces n z) ≤ ENNReal.ofReal (C' * entryJ L * Y ^ r / Y ^ 3) ∧
            ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
              (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
                ENNReal.ofReal (C' * Y ^ r * (entryQJ L * Y) ^ m')) ∧
        (3 < r + s + m →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
            (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
              ENNReal.ofReal (C' * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3)))) := by
  exact entry_walk_weighted_dyadic_bound_of_inputs
    (fun c C₀ hc hC₀ => entry_positive_scale_decomposition c C₀ hc hC₀)
    entry_walk_initial_bounds

end Z6
