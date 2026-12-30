module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.ConditionalAlternatingExposureChain
public import Z6.Proofs.LabelledParityExchangeAnyOddPattern

public section

open Classical
open scoped NNReal ENNReal

namespace Z6

/-- At fixed resolved labels, their containment and the cutoff are retained even in untested errors.
The factor b gives the weight of the fixed labels. `Inv` as in cyc:comparison. Enlarging the odd
domains changes an odd root cluster and its weight, so the bounds by I^e need `Inv` or an even
root. The identification bound uses Harris on both parity classes, so it needs `Inv`. Its error is
the odd family only: the identified graphs whose odd partition identifies, with any even
partition. -/
theorem conditional_alternating_exposure_chain (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      let I := exposureI L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      I ≤ Iall ∧
      ((g.odd root = false ∨ Inv F) → Iall ≤ exposureIe L β g root a (cut F)) ∧
      (Inv F → Iall ≤ I +
        ∑ π ∈ (Finset.univ.filter fun π :
            Finpartition (g.parityClass false) ×
            Finpartition (g.parityClass true) => partitionIdentifies π.2),
          identifiedG L β g root a γ π.1 π.2) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureI L β g root a (cut joint) ≤ exposureIe L β g root a (cut joint) := by
  exact conditional_alternating_exposure_chain_of_inputs
    labelled_parity_exchange_any_odd_pattern L hL β hβ γ hγ g hg root a

end Z6
