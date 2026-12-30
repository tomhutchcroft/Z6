module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryPositiveScaleDecomposition
import Z6.Assembly.EntryDyadicPositivePieces
import Z6.Assembly.EntryDyadicWeightedLoop
import Z6.Assembly.EntryDyadicKernelNorms

/-! # Assembly of the positive scale decomposition -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- The kernel-norm constant is independent of the fixed integer orders. The weighted-loop bound has
its own condition on the sum of the orders. -/
theorem entry_positive_scale_decomposition (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀) :
    ∃ Cnorm : ℝ, 0 < Cnorm ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let χ := chiReal L β
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ χ →
      c ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
      (let τγ := twoPoint L γ
       let τγ2 := τγ ⋆ᵣ₊ τγ
       (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
         ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
    (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
        (if a = 0 then atom z else 0) +
          ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
        let Y := (2 : ℝ) ^ n
        (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
        (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
        ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
            ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')) ∧
    (3 < r + s + m →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
        (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3))) ∧
    (let K1 := J ⋆ᵣ₊ τ
     let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
     let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
     (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * entryJ L) ∧
     (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * entryJ L * (1 + Real.log χ)) ∧
     (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
       ENNReal.ofReal (Cnorm * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
     (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ) ∧
     (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ ^ 2)) := by
  exact entry_positive_scale_decomposition_of_inputs
    (fun c C₀ hc hC₀ a r hr hr' =>
      entry_dyadic_positive_pieces c C₀ hc hC₀ a r hr hr')
    (fun c C₀ hc hC₀ a b r s m hr hr' hs hs' hm hm' horder =>
      entry_dyadic_weighted_loop c C₀ hc hC₀ a b r s m hr hr' hs hs' hm hm' horder)
    (fun c C₀ hc hC₀ => entry_dyadic_kernel_norms c C₀ hc hC₀)
    c C₀ hc hC₀

end Z6
