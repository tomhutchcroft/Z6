module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters

/-!
# Counting cuts on two disjoint arcs

Intersecting with the two arcs identifies each cut with a pair of subsets of prescribed sizes.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- Counting the subsets that cut a fixed number of bonds on each side of the volume label. In the
application `P` and `Q` are the pivotal bonds of the two arcs on either side of the volume label. A
bridge has the label on exactly one side, so the two sets are disjoint and `hPQ` holds. -/
theorem split_subset_count {α : Type*} [DecidableEq α] (P Q : Finset α) (hPQ : Disjoint P Q)
    (k a : ℕ) (hak : a ≤ k) :
    ((P ∪ Q).powerset.filter fun E => E.card = k ∧ (E ∩ P).card = a).card =
      P.card.choose a * Q.card.choose (k - a) := by
  have split (E : Finset α) (hE : E ⊆ P ∪ Q) : (E ∩ P) ∪ (E ∩ Q) = E := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hE]
  have join (A B : Finset α) (hA : A ⊆ P) (hB : B ⊆ Q) :
      (A ∪ B) ∩ P = A ∧ (A ∪ B) ∩ Q = B := by
    have hBP := Finset.disjoint_of_subset_left hB hPQ.symm
    have hAQ := Finset.disjoint_of_subset_left hA hPQ
    simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
      Finset.inter_eq_left.mpr hB, Finset.disjoint_iff_inter_eq_empty.mp hBP,
      Finset.disjoint_iff_inter_eq_empty.mp hAQ, Finset.union_empty, Finset.empty_union,
      and_self]
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_bij' (fun E _ => (E ∩ P, E ∩ Q)) (fun s _ => s.1 ∪ s.2)
    ?_ ?_ ?_ ?_
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    have hd : Disjoint (E ∩ P) (E ∩ Q) :=
      hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum := Finset.card_union_of_disjoint hd
    rw [split E hE.1, hE.2.1, hE.2.2] at hsum
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hE.2.2⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,
         by rw [hsum, Nat.add_sub_cancel_left]⟩⟩
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_product, Finset.mem_powersetCard] at h
    obtain ⟨⟨hA, hAc⟩, hB, hBc⟩ := h
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset_union hA hB), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (hPQ.mono hA hB), hAc, hBc, Nat.add_sub_of_le hak]
    · rw [(join A B hA hB).1, hAc]
  · intro E hE
    exact split E (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_product, Finset.mem_powersetCard] at h
    exact Prod.ext (join A B h.1.1 h.2.1).1 (join A B h.1.1 h.2.1).2

end Z6
