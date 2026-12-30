module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3

/-!
# Finiteness of the odd-first exposure sums of cycles and paths

Connectivity of the contact graphs of cycles and paths and the finiteness of the odd-first
exposure sum for every test bounded by one.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary164

private theorem frot (N k : ℕ) (hk : k + 1 < N) :
    finRotate N ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  cases N with
  | zero => omega
  | succ N => exact finRotate_of_lt (by omega)

/-- Cycles and paths are connected. -/
theorem conn_of_hg (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c)) :
    ∀ i j, Relation.ReflTransGen (fun a b =>
      ∃ k, ((g.ends k).1 = a ∧ (g.ends k).2 = b) ∨ ((g.ends k).1 = b ∧ (g.ends k).2 = a)) i j := by
  have key : ∀ (g : ContactGraph) (r : Fin g.n), (∀ i, Relation.ReflTransGen (fun a b =>
      ∃ k, ((g.ends k).1 = a ∧ (g.ends k).2 = b) ∨ ((g.ends k).1 = b ∧ (g.ends k).2 = a)) r i) →
      ∀ i j, Relation.ReflTransGen (fun a b =>
      ∃ k, ((g.ends k).1 = a ∧ (g.ends k).2 = b) ∨ ((g.ends k).1 = b ∧ (g.ends k).2 = a)) i j := by
    intro g r h i j
    have rev : ∀ a b : Fin g.n, Relation.ReflTransGen (fun a b =>
        ∃ k, ((g.ends k).1 = a ∧ (g.ends k).2 = b) ∨ ((g.ends k).1 = b ∧ (g.ends k).2 = a)) a b →
        Relation.ReflTransGen (fun a b =>
        ∃ k, ((g.ends k).1 = a ∧ (g.ends k).2 = b) ∨ ((g.ends k).1 = b ∧ (g.ends k).2 = a)) b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        obtain ⟨k, hk⟩ := hbc
        exact Relation.ReflTransGen.head ⟨k, hk.symm⟩ ih
    exact (rev _ _ (h i)).trans (h j)
  rcases hg with ⟨m, rfl⟩ | ⟨n, c, rfl⟩
  · intro i j
    have hn : (ContactGraph.cycle m).n = 2 * m := rfl
    have hm : (ContactGraph.cycle m).m = 2 * m := rfl
    have hpos : 0 < 2 * m := by have := i.pos; omega
    refine key _ ⟨0, hpos⟩ ?_ i j
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine (ih (by omega)).tail ⟨⟨k, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
      exact frot (2 * m) k hk
  · refine key _ ⟨0, Nat.succ_pos n⟩ ?_
    intro i
    induction i using Fin.induction with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih => exact ih.tail ⟨i, Or.inl ⟨rfl, rfl⟩⟩

/-- The odd-first exposure sum is finite for tests bounded by one. -/
theorem jo_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (hH : ∀ η A ℓ v, H η A ℓ v ≤ 1) :
    exposureSum L β g root (joLaw g) (joEta g) a H < ⊤ := by
  refine lt_of_le_of_lt (exposure_mono L β g root _ _ a H (fun _ _ _ _ => 1)
    (fun η A ℓ v => hH η A ℓ v)) ?_
  refine raw_finite hβ g root a (conn_of_hg g hg) (joLaw g) (joEta g) (g.parityClass true) ?_
  intro ω A hA
  refine ⟨fun i hi => hA.1 i ?_, fun i hi => hA.2.2 i ?_⟩ <;>
    simpa [ContactGraph.parityClass] using hi

end Auxiliary164
end Z6
