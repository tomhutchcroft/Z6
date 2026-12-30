module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PathContactPivotalSubsetBijection
import Z6.Combinatorics.PivotalOrder

/-! # Assembly of the bijection between path splits and subsets of pivotal bonds -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- A split path keeps its selected bonds in order from the first endpoint to the last. Closing their
set fixes the entire split configuration and recovers the tuple and ordered bonds. -/
theorem path_contact_pivotal_subset_bijection
    (η : Bond → Bool) (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ)
    (hF : cluster η b = (F : Set (Fin 6 → ℤ))) (hc : c ∈ F) (d : ℕ) :
    let Site := Fin 6 → ℤ
    let split (E : Finset Bond) (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond) :=
      let σ := fun e => if e ∈ E then false else η e
      pathUnion A = F ∧ Function.Injective A ∧
      (∀ j, (A j : Set Site) ∈ clusters σ) ∧ b ∈ A 0 ∧ c ∈ A (Fin.last d) ∧
      E = Finset.univ.image edge ∧ Function.Injective edge ∧
      ∀ j : Fin d, η (edge j) = true ∧
        ∃ x ∈ A j.castSucc, ∃ y ∈ A j.succ, (edge j).val = s(x, y)
    (∀ (E : Finset Bond) (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond), split E A edge →
      E.card = d ∧ (E : Set Bond) ⊆ pivotalBonds η b c) ∧
    ∀ E : Finset Bond, E.card = d → (E : Set Bond) ⊆ pivotalBonds η b c →
      ∃! p : (Fin (d + 1) → Finset Site) × (Fin d → Bond), split E p.1 p.2 := by
  exact path_contact_pivotal_subset_bijection_of_inputs
    (fun _ _ _ huv => pivotal_path_order huv) η F b c hF hc d

end Z6
