module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.OddFirstDistinctGraphComparisonC1
import Z6.Proofs.OddFirstDistinctGraphComparisonC21
import Z6.Proofs.OddFirstDistinctGraphComparisonC22
import Z6.Proofs.OddFirstDistinctGraphComparisonC3

/-! # Plain assembly of the odd-first distinct-graph comparison -/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

public section

namespace Z6

theorem odd_first_distinct_graph_comparison (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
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
      exposureG L β g root a (cut F) ≤ exposureJo L β g root a (cut F) ∧
      ((g.odd root = true ∨ Inv F) →
        exposureJo L β g root a (cut F) ≤
          exposureG L β g root a (cut F) +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        exposureG L β g root a (cut joint) ≤ exposureJo L β g root a (cut joint) := by
  intro Shape Labels state cut Inv b hb f hf hf1 F
  refine ⟨odd_first_distinct_graph_comparison_c1 L hL β hβ γ hγ g hg root a b hb f hf hf1,
    fun hh => hh.elim
      (odd_first_distinct_graph_comparison_c2_1 L hL β hβ γ hγ g hg root a b hb f hf hf1)
      (odd_first_distinct_graph_comparison_c2_2 L hL β hβ γ hγ g hg root a b hb f hf hf1),
    fun h hh hh1 =>
      odd_first_distinct_graph_comparison_c3 L hL β hβ γ hγ g hg root a b hb f hf hf1 h hh hh1⟩

end Z6
