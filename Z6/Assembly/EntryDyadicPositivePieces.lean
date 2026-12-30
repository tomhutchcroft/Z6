module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePieces
import Z6.Assembly.EntryPivotalPointwiseInequalities

/-! # Assembly of the positive dyadic pieces -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- Pull back 1 ≤ y ≤ x to subcritical intensities using χ. The dyadic index n represents Y = 2ⁿ. -/
theorem entry_dyadic_positive_pieces (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀)
    (a r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) :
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
            ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')) := by
  exact entry_dyadic_positive_pieces_of_inputs
    (fun L hL β hβ => entry_pivotal_pointwise_inequalities (L := L) (β := β) hL hβ)
    c C₀ hc hC₀ a r hr hr'

end Z6
