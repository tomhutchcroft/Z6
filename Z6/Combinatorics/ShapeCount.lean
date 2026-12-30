module

public import Z6.Statements.BinaryHierarchies
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import PercLib.Combinatorics.DoubleFactorialConvolution

/-!
# Shape count for labelled binary hierarchies

The proof splits a hierarchy at its root into two blocks, one containing a chosen element, and
uses the double factorial convolution of PercLib.
-/

public section

open scoped Nat
open Finset

namespace Z6
namespace ShapeCount

variable {α : Type*} [DecidableEq α]

/-- A laminar family of nonempty subsets of `S` containing `S` and all singletons of `S`. -/
structure Lam (S : Finset α) (H : Finset (Finset α)) : Prop where
  single : ∀ i ∈ S, {i} ∈ H
  top : S ∈ H
  sub : ∀ A ∈ H, A ⊆ S
  ne : ∀ A ∈ H, A.Nonempty
  lam : ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

theorem Lam.restrict_insert {S : Finset α} {H : Finset (Finset α)} (h : Lam S H) {C : Finset α}
    (hCS : C ⊆ S) (hne : C.Nonempty) : Lam C (insert C (H.filter (· ⊆ C))) where
  single i hi := mem_insert_of_mem (mem_filter.2 ⟨h.single i (hCS hi), singleton_subset_iff.2 hi⟩)
  top := mem_insert_self _ _
  sub B hB := by
    rcases mem_insert.1 hB with rfl | hB
    · exact subset_rfl
    · exact (mem_filter.1 hB).2
  ne B hB := by
    rcases mem_insert.1 hB with rfl | hB
    · exact hne
    · exact h.ne B (mem_filter.1 hB).1
  lam B hB D hD := by
    rcases mem_insert.1 hB with rfl | hB
    · rcases mem_insert.1 hD with rfl | hD
      · exact Or.inl subset_rfl
      · exact Or.inr (Or.inl (mem_filter.1 hD).2)
    · rcases mem_insert.1 hD with rfl | hD
      · exact Or.inl (mem_filter.1 hB).2
      · exact h.lam B (mem_filter.1 hB).1 D (mem_filter.1 hD).1

theorem Lam.restrict {S : Finset α} {H : Finset (Finset α)} (h : Lam S H) {A : Finset α}
    (hA : A ∈ H) : Lam A (H.filter (· ⊆ A)) := by
  have := h.restrict_insert (h.sub A hA) (h.ne A hA)
  have hmem : A ∈ H.filter (· ⊆ A) := mem_filter.2 ⟨hA, subset_rfl⟩
  rwa [insert_eq_of_mem hmem] at this

theorem Lam.exists_split {S : Finset α} {H : Finset (Finset α)} (h : Lam S H)
    (hS : 2 ≤ S.card) :
    ∃ A ∈ H, A ≠ S ∧ ∀ B ∈ H, B ≠ S → B ⊆ A ∨ B ⊆ S \ A := by
  obtain ⟨a, ha⟩ : S.Nonempty := card_pos.1 (by omega)
  have hne : (H.erase S).Nonempty := by
    refine ⟨{a}, mem_erase.2 ⟨fun e => ?_, h.single a ha⟩⟩
    have := congrArg Finset.card e
    simp at this
    omega
  obtain ⟨A, hA, hmax⟩ := exists_max_image (H.erase S) Finset.card hne
  have hAH := (mem_erase.1 hA).2
  have hAS := (mem_erase.1 hA).1
  refine ⟨A, hAH, hAS, fun B hB hBS => ?_⟩
  rcases h.lam B hB A hAH with h1 | h1 | h1
  · exact Or.inl h1
  · have := eq_of_subset_of_card_le h1 (hmax B (mem_erase.2 ⟨hBS, hB⟩))
    exact Or.inl (this ▸ subset_rfl)
  · exact Or.inr (subset_sdiff.2 ⟨h.sub B hB, h1⟩)

theorem Lam.erase_eq_union {S : Finset α} {H : Finset (Finset α)} (h : Lam S H) {A : Finset α}
    (hAS : A ⊆ S) (hA : A.Nonempty) (hne : A ≠ S)
    (hB : ∀ B ∈ H, B ≠ S → B ⊆ A ∨ B ⊆ S \ A) :
    H.erase S = H.filter (· ⊆ A) ∪ H.filter (· ⊆ S \ A) := by
  ext B
  simp only [mem_erase, mem_union, mem_filter]
  constructor
  · rintro ⟨hBS, hBH⟩
    rcases hB B hBH hBS with h1 | h1
    · exact Or.inl ⟨hBH, h1⟩
    · exact Or.inr ⟨hBH, h1⟩
  · rintro (⟨hBH, h1⟩ | ⟨hBH, h1⟩)
    · refine ⟨fun e => hne ?_, hBH⟩
      subst e
      exact Subset.antisymm hAS h1
    · refine ⟨fun e => ?_, hBH⟩
      subst e
      obtain ⟨x, hx⟩ := hA
      exact (mem_sdiff.1 (h1 (hAS hx))).2 hx

theorem Lam.card_split {S : Finset α} {H : Finset (Finset α)} (h : Lam S H) {A : Finset α}
    (hAS : A ⊆ S) (hA : A.Nonempty) (hne : A ≠ S)
    (hB : ∀ B ∈ H, B ≠ S → B ⊆ A ∨ B ⊆ S \ A) :
    H.card = (H.filter (· ⊆ A)).card + (H.filter (· ⊆ S \ A)).card + 1 := by
  have hdisj : Disjoint (H.filter (· ⊆ A)) (H.filter (· ⊆ S \ A)) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    have h1 := mem_filter.1 hB1
    have h2 := mem_filter.1 hB2
    obtain ⟨x, hx⟩ := h.ne B h1.1
    exact (mem_sdiff.1 (h2.2 hx)).2 (h1.2 hx)
  have := Finset.card_erase_add_one h.top
  rw [h.erase_eq_union hAS hA hne hB, card_union_of_disjoint hdisj] at this
  omega

theorem Lam.card_succ_le : ∀ (n : ℕ) {S : Finset α} {H : Finset (Finset α)}, S.card = n →
    Lam S H → H.card + 1 ≤ 2 * S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S H hn h
  by_cases hS : 2 ≤ S.card
  · obtain ⟨A, hAH, hAS, hB⟩ := h.exists_split hS
    have hAsub := h.sub A hAH
    have hAne := h.ne A hAH
    have hSA : (S \ A).Nonempty := sdiff_nonempty.2 (fun hh => hAS (Subset.antisymm hAsub hh))
    have hc := h.card_split hAsub hAne hAS hB
    have hlt1 : A.card < n := hn ▸ card_lt_card (ssubset_of_subset_of_ne hAsub hAS)
    have hAcard : (S \ A).card = S.card - A.card := card_sdiff_of_subset hAsub
    have hlt2 : (S \ A).card < n := by
      have := card_pos.2 hAne
      omega
    have h1 := ih A.card hlt1 rfl (h.restrict hAH)
    have h3 := ih (S \ A).card hlt2 rfl (h.restrict_insert sdiff_subset hSA)
    have h4 := card_le_card (subset_insert (S \ A) (H.filter (· ⊆ S \ A)))
    have h5 := card_pos.2 hAne
    have h6 := card_le_card (filter_subset (· ⊆ A) H)
    omega
  · have hS1 : S.card = 1 := by
      have := card_pos.2 (h.ne S h.top)
      omega
    have : H.card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      have h1 := eq_of_subset_of_card_le (h.sub a ha) (by have := card_pos.2 (h.ne a ha); omega)
      have h2 := eq_of_subset_of_card_le (h.sub b hb) (by have := card_pos.2 (h.ne b hb); omega)
      exact h1.trans h2.symm
    omega

theorem Lam.split_binary {S : Finset α} {H : Finset (Finset α)} (h : Lam S H)
    (hS : 2 ≤ S.card) (hc : H.card + 1 = 2 * S.card) {m : α} (hm : m ∈ S) :
    ∃ A, m ∈ A ∧ A ⊆ S ∧ A ≠ S ∧ A ∈ H ∧ S \ A ∈ H ∧
      (∀ B ∈ H, B ≠ S → B ⊆ A ∨ B ⊆ S \ A) := by
  obtain ⟨A, hAH, hAS, hB⟩ := h.exists_split hS
  have hAsub := h.sub A hAH
  have hAne := h.ne A hAH
  have hSA : (S \ A).Nonempty := sdiff_nonempty.2 (fun hh => hAS (Subset.antisymm hAsub hh))
  have hcs := h.card_split hAsub hAne hAS hB
  have hAcard : (S \ A).card = S.card - A.card := card_sdiff_of_subset hAsub
  have hA1 := card_succ_le _ rfl (h.restrict hAH)
  have hSAH : S \ A ∈ H := by
    by_contra hnot
    have hnm : S \ A ∉ H.filter (· ⊆ S \ A) := fun hh => hnot (mem_filter.1 hh).1
    have h3 := card_succ_le _ rfl (h.restrict_insert (sdiff_subset (s := S) (t := A)) hSA)
    rw [card_insert_of_notMem hnm] at h3
    have h5 := card_pos.2 hAne
    omega
  by_cases hmA : m ∈ A
  · exact ⟨A, hmA, hAsub, hAS, hAH, hSAH, hB⟩
  · refine ⟨S \ A, mem_sdiff.2 ⟨hm, hmA⟩, sdiff_subset, ?_, hSAH, ?_, ?_⟩
    · intro e
      obtain ⟨x, hx⟩ := hAne
      have : x ∈ S \ A := by rw [e]; exact hAsub hx
      exact (mem_sdiff.1 this).2 hx
    · rwa [Finset.sdiff_sdiff_eq_self hAsub]
    · intro B hBH hBS
      rw [Finset.sdiff_sdiff_eq_self hAsub]
      exact (hB B hBH hBS).symm

open scoped Classical in
/-- The binary hierarchies of a finite set `S`: laminar families containing `S` and its
singletons, with exactly `2 |S| - 1` members. -/
noncomputable def hierSet (S : Finset α) : Finset (Finset (Finset α)) :=
  (S.powerset.powerset).filter fun H => Lam S H ∧ H.card + 1 = 2 * S.card

omit [DecidableEq α] in
theorem mem_hierSet {S : Finset α} {H : Finset (Finset α)} :
    H ∈ hierSet S ↔ Lam S H ∧ H.card + 1 = 2 * S.card := by
  unfold hierSet
  simp only [mem_filter, mem_powerset]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun A hA => mem_powerset.2 (h.1.sub A hA), h⟩

/-- Glue hierarchies of two complementary blocks under a new root. -/
def compose (S : Finset α) (p : Finset (Finset α) × Finset (Finset α)) : Finset (Finset α) :=
  insert S (p.1 ∪ p.2)

theorem compose_eq (S : Finset α) (p : Finset (Finset α) × Finset (Finset α)) :
    compose S p = insert S (p.1 ∪ p.2) := by simp [compose]

theorem compose_mem {S A : Finset α} (hAS : A ⊆ S) (hA : A.Nonempty) (hSA : (S \ A).Nonempty)
    {p1 p2 : Finset (Finset α)} (h1 : p1 ∈ hierSet A) (h2 : p2 ∈ hierSet (S \ A)) :
    compose S (p1, p2) ∈ hierSet S := by
  rw [mem_hierSet] at h1 h2 ⊢
  obtain ⟨l1, c1⟩ := h1
  obtain ⟨l2, c2⟩ := h2
  have hdis : ∀ X ∈ p1, ∀ Y ∈ p2, Disjoint X Y := fun X hX Y hY =>
    disjoint_of_subset_left (l1.sub X hX)
      (disjoint_of_subset_right (l2.sub Y hY) disjoint_sdiff)
  have hSn1 : S ∉ p1 := fun hh => by
    have := l1.sub S hh
    obtain ⟨x, hx⟩ := hSA
    exact (mem_sdiff.1 hx).2 (this (mem_sdiff.1 hx).1)
  have hSn2 : S ∉ p2 := fun hh => by
    have := l2.sub S hh
    obtain ⟨x, hx⟩ := hA
    exact (mem_sdiff.1 (this (hAS hx))).2 hx
  have hdisj : Disjoint p1 p2 := by
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    obtain ⟨x, hx⟩ := l1.ne X hX1
    exact (mem_sdiff.1 (l2.sub X hX2 hx)).2 (l1.sub X hX1 hx)
  have hcard : A.card + (S \ A).card = S.card := by
    rw [card_sdiff_of_subset hAS]
    have := card_le_card hAS
    omega
  refine ⟨⟨?_, mem_insert_self _ _, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    by_cases hiA : i ∈ A
    · exact mem_insert_of_mem (mem_union_left _ (l1.single i hiA))
    · exact mem_insert_of_mem (mem_union_right _ (l2.single i (mem_sdiff.2 ⟨hi, hiA⟩)))
  · intro X hX
    rcases mem_insert.1 hX with rfl | hX
    · exact subset_rfl
    · rcases mem_union.1 hX with hX | hX
      · exact (l1.sub X hX).trans hAS
      · exact (l2.sub X hX).trans sdiff_subset
  · intro X hX
    rcases mem_insert.1 hX with rfl | hX
    · obtain ⟨x, hx⟩ := hA
      exact ⟨x, hAS hx⟩
    · rcases mem_union.1 hX with hX | hX
      · exact l1.ne X hX
      · exact l2.ne X hX
  · intro X hX Y hY
    have hsub : ∀ Z ∈ insert S (p1 ∪ p2), Z ⊆ S := by
      intro Z hZ
      rcases mem_insert.1 hZ with hZ | hZ
      · exact hZ.le
      · rcases mem_union.1 hZ with hZ | hZ
        · exact (l1.sub Z hZ).trans hAS
        · exact (l2.sub Z hZ).trans sdiff_subset
    rcases mem_insert.1 hX with hXS | hX'
    · exact Or.inr (Or.inl (hXS ▸ hsub Y hY))
    · rcases mem_insert.1 hY with hYS | hY'
      · exact Or.inl (hYS ▸ hsub X hX)
      · rcases mem_union.1 hX' with hX1 | hX1 <;> rcases mem_union.1 hY' with hY1 | hY1
        · exact l1.lam X hX1 Y hY1
        · exact Or.inr (Or.inr (hdis X hX1 Y hY1))
        · exact Or.inr (Or.inr (hdis Y hY1 X hX1).symm)
        · exact l2.lam X hX1 Y hY1
  · have : (insert S (p1 ∪ p2)).card = p1.card + p2.card + 1 := by
      rw [card_insert_of_notMem, card_union_of_disjoint hdisj]
      intro hh
      rcases mem_union.1 hh with hh | hh
      · exact hSn1 hh
      · exact hSn2 hh
    show (insert S (p1 ∪ p2)).card + 1 = 2 * S.card
    omega

theorem filter_compose_left {S A : Finset α} (hAS : A ⊆ S) (hne : A ≠ S)
    (hSA : (S \ A).Nonempty)
    {p1 p2 : Finset (Finset α)} (h1 : p1 ∈ hierSet A) (h2 : p2 ∈ hierSet (S \ A)) :
    (compose S (p1, p2)).filter (· ⊆ A) = p1 := by
  rw [mem_hierSet] at h1 h2
  ext X
  simp only [compose, mem_filter, mem_insert, mem_union]
  constructor
  · rintro ⟨hX | hX | hX, hXA⟩
    · subst hX
      exact absurd (Subset.antisymm hAS hXA) hne
    · exact hX
    · obtain ⟨x, hx⟩ := h2.1.ne X hX
      exact absurd (hXA hx) (mem_sdiff.1 (h2.1.sub X hX hx)).2
  · intro hX
    exact ⟨Or.inr (Or.inl hX), h1.1.sub X hX⟩

theorem filter_compose_right {S A : Finset α} (hAS : A ⊆ S)
    (hA : A.Nonempty) (hSA : (S \ A).Nonempty)
    {p1 p2 : Finset (Finset α)} (h1 : p1 ∈ hierSet A) (h2 : p2 ∈ hierSet (S \ A)) :
    (compose S (p1, p2)).filter (· ⊆ S \ A) = p2 := by
  rw [mem_hierSet] at h1 h2
  ext X
  simp only [compose, mem_filter, mem_insert, mem_union]
  constructor
  · rintro ⟨hX | hX | hX, hXA⟩
    · subst hX
      obtain ⟨x, hx⟩ := hA
      exact absurd hx (mem_sdiff.1 (hXA (hAS hx))).2
    · obtain ⟨x, hx⟩ := h1.1.ne X hX
      exact absurd (h1.1.sub X hX hx) (mem_sdiff.1 (hXA hx)).2
    · exact hX
  · intro hX
    exact ⟨Or.inr (Or.inr hX), h2.1.sub X hX⟩

omit [DecidableEq α] in
theorem card_hierSet_one {S : Finset α} (hS : S.card = 1) : (hierSet S).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨{S}, ?_⟩
  ext H
  rw [mem_hierSet, mem_singleton]
  have key : ∀ X, X ⊆ S → X.Nonempty → X = S := fun X hX hne =>
    eq_of_subset_of_card_le hX (by have := card_pos.2 hne; omega)
  constructor
  · rintro ⟨h, -⟩
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨h.top, fun X hX => ?_⟩
    exact key X (h.sub X hX) (h.ne X hX)
  · rintro rfl
    refine ⟨⟨fun i hi => ?_, mem_singleton_self _, fun X hX => ?_, fun X hX => ?_, fun X hX Y hY => ?_⟩, ?_⟩
    · rw [mem_singleton]
      exact key {i} (singleton_subset_iff.2 hi) (singleton_nonempty i)
    · rw [mem_singleton.1 hX]
    · rw [mem_singleton.1 hX]
      exact card_pos.1 (by omega)
    · rw [mem_singleton.1 hX, mem_singleton.1 hY]
      exact Or.inl subset_rfl
    · simp [hS]

theorem Lam.split_hier {S : Finset α} {H : Finset (Finset α)} (h : Lam S H)
    (hS : 2 ≤ S.card) (hc : H.card + 1 = 2 * S.card) {m : α} (hm : m ∈ S) :
    ∃ A, m ∈ A ∧ A ⊆ S ∧ A ≠ S ∧ H.filter (· ⊆ A) ∈ hierSet A ∧
      H.filter (· ⊆ S \ A) ∈ hierSet (S \ A) ∧
      H = compose S (H.filter (· ⊆ A), H.filter (· ⊆ S \ A)) := by
  obtain ⟨A, hmA, hAS, hAne, hAH, hSAH, hB⟩ := h.split_binary hS hc hm
  have hA : A.Nonempty := ⟨m, hmA⟩
  have hcs := h.card_split hAS hA hAne hB
  have hA1 := card_succ_le _ rfl (h.restrict hAH)
  have hA2 := card_succ_le _ rfl (h.restrict hSAH)
  have hAcard : (S \ A).card = S.card - A.card := card_sdiff_of_subset hAS
  have hle := card_le_card hAS
  refine ⟨A, hmA, hAS, hAne, mem_hierSet.2 ⟨h.restrict hAH, ?_⟩,
    mem_hierSet.2 ⟨h.restrict hSAH, ?_⟩, ?_⟩
  · omega
  · omega
  · rw [compose, ← h.erase_eq_union hAS hA hAne hB]
    exact (insert_erase h.top).symm

theorem card_hierSet : ∀ (n : ℕ) {S : Finset α}, S.card = n + 1 →
    (hierSet S).card = (2 * n - 1)‼ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using card_hierSet_one hn
  obtain ⟨m, hm⟩ : S.Nonempty := card_pos.1 (by omega)
  have hTcard : (S.erase m).card = n := by rw [card_erase_of_mem hm]; omega
  have hprop : ∀ B ∈ (S.erase m).powerset.erase (S.erase m), B ⊆ S.erase m ∧ m ∉ B ∧
      insert m B ⊆ S ∧ insert m B ≠ S ∧ (S \ insert m B).Nonempty := by
    intro B hB
    obtain ⟨hne, hBT⟩ := mem_erase.1 hB
    have hBT := mem_powerset.1 hBT
    have hmB : m ∉ B := fun hh => (mem_erase.1 (hBT hh)).1 rfl
    have hAS : insert m B ⊆ S := insert_subset hm (hBT.trans (erase_subset _ _))
    have hAne : insert m B ≠ S := by
      intro e
      apply hne
      have : (insert m B).erase m = S.erase m := by rw [e]
      rwa [erase_insert hmB] at this
    exact ⟨hBT, hmB, hAS, hAne, sdiff_nonempty.2 (fun hh => hAne (Subset.antisymm hAS hh))⟩
  let Fam : Finset α → Finset (Finset (Finset α)) := fun B =>
    (hierSet (insert m B) ×ˢ hierSet (S \ insert m B)).image (compose S)
  have hset : hierSet S = ((S.erase m).powerset.erase (S.erase m)).biUnion Fam := by
    ext H
    constructor
    · intro hH
      have hH' := mem_hierSet.1 hH
      obtain ⟨A, hmA, hAS, hAne, h1, h2, hEq⟩ := hH'.1.split_hier (by omega) hH'.2 hm
      have hAe : insert m (A.erase m) = A := insert_erase hmA
      refine mem_biUnion.2 ⟨A.erase m, ?_, mem_image.2 ⟨(H.filter (· ⊆ A), H.filter (· ⊆ S \ A)), ?_, ?_⟩⟩
      · refine mem_erase.2 ⟨fun e => hAne ?_, mem_powerset.2 (erase_subset_erase m hAS)⟩
        rw [← hAe, e]
        exact insert_erase hm
      · rw [hAe]
        exact mem_product.2 ⟨h1, h2⟩
      · exact hEq.symm
    · intro hH
      obtain ⟨B, hB, hHB⟩ := mem_biUnion.1 hH
      obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := mem_image.1 hHB
      obtain ⟨-, -, hAS, -, hSA⟩ := hprop B hB
      exact compose_mem hAS (insert_nonempty _ _) hSA (mem_product.1 hp).1 (mem_product.1 hp).2
  have haux : ∀ B ∈ (S.erase m).powerset.erase (S.erase m), ∀ H ∈ Fam B,
      insert m B ∈ H ∧ ∀ X ∈ H, m ∈ X → X ≠ S → X ⊆ insert m B := by
    intro B hB H hH
    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := mem_image.1 hH
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    have h1' := mem_hierSet.1 h1
    have h2' := mem_hierSet.1 h2
    refine ⟨mem_insert_of_mem (mem_union_left _ h1'.1.top), fun X hX hmX hXS => ?_⟩
    rcases mem_insert.1 hX with e | hX
    · exact absurd e hXS
    · rcases mem_union.1 hX with hX | hX
      · exact h1'.1.sub X hX
      · exact absurd (Finset.mem_insert_self m B) (mem_sdiff.1 (h2'.1.sub X hX hmX)).2
  have hdisj : ∀ B ∈ (S.erase m).powerset.erase (S.erase m),
      ∀ B' ∈ (S.erase m).powerset.erase (S.erase m), B ≠ B' → Disjoint (Fam B) (Fam B') := by
    intro B hB B' hB' hne
    rw [Finset.disjoint_left]
    intro H h1 h2
    obtain ⟨a1, a2⟩ := haux B hB H h1
    obtain ⟨b1, b2⟩ := haux B' hB' H h2
    obtain ⟨-, hmB, -, hAne, -⟩ := hprop B hB
    obtain ⟨-, hmB', -, hAne', -⟩ := hprop B' hB'
    apply hne
    have e1 := a2 _ b1 (mem_insert_self _ _) hAne'
    have e2 := b2 _ a1 (mem_insert_self _ _) hAne
    have := Subset.antisymm e1 e2
    rw [← erase_insert hmB, ← erase_insert hmB', this]
  have hcardFam : ∀ B ∈ (S.erase m).powerset.erase (S.erase m), (Fam B).card =
      (hierSet (insert m B)).card * (hierSet (S \ insert m B)).card := by
    intro B hB
    obtain ⟨-, hmB, hAS, hAne, hSA⟩ := hprop B hB
    have hA : (insert m B).Nonempty := insert_nonempty _ _
    rw [card_image_of_injOn, card_product]
    rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq hpq
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    have e1 := congrArg (fun H => H.filter (· ⊆ insert m B)) hpq
    have e2 := congrArg (fun H => H.filter (· ⊆ S \ insert m B)) hpq
    rw [filter_compose_left hAS hAne hSA hp1 hp2, filter_compose_left hAS hAne hSA hq1 hq2] at e1
    rw [filter_compose_right hAS hA hSA hp1 hp2, filter_compose_right hAS hA hSA hq1 hq2] at e2
    exact Prod.ext e1 e2
  have hterm : ∀ B ∈ (S.erase m).powerset.erase (S.erase m), (Fam B).card =
      (2 * B.card - 1)‼ * (2 * (n - B.card - 1) - 1)‼ := by
    intro B hB
    obtain ⟨hBT, hmB, -, -, -⟩ := hprop B hB
    have hlt : B.card < n := hTcard ▸ card_lt_card
      (ssubset_of_subset_of_ne hBT (mem_erase.1 hB).1)
    have hc1 : (insert m B).card = B.card + 1 := card_insert_of_notMem hmB
    have hc2 : (S \ insert m B).card = (n - B.card - 1) + 1 := by
      have hAS : insert m B ⊆ S := (hprop B hB).2.2.1
      rw [card_sdiff_of_subset hAS]
      omega
    rw [hcardFam B hB, ih B.card hlt hc1, ih (n - B.card - 1) (by omega) hc2]
  rw [hset, card_biUnion hdisj, sum_congr rfl hterm]
  have h1 := Finset.sum_powerset_apply_card (fun j => (2 * j - 1)‼ * (2 * (n - j - 1) - 1)‼)
    (x := S.erase m)
  have h2 := Finset.add_sum_erase (S.erase m).powerset
    (fun B : Finset α => (2 * B.card - 1)‼ * (2 * (n - B.card - 1) - 1)‼)
    (mem_powerset.2 (subset_refl (S.erase m)))
  rw [hTcard, sum_range_succ] at h1
  simp only [hTcard, Nat.choose_self, one_smul] at h1 h2
  have h3 := PercLib.Combinatorics.lemma_I_4_23 n hpos
  have h4 : ∑ k ∈ range n, n.choose k • ((2 * k - 1)‼ * (2 * (n - k - 1) - 1)‼) =
      (2 * n - 1)‼ := by
    rw [← h3]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [smul_eq_mul, show 2 * (n - k - 1) - 1 = 2 * n - 2 * k - 3 by omega, mul_assoc]
  omega

end ShapeCount

open ShapeCount in
theorem binaryHierarchies_eq_hierSet (q : ℕ) :
    binaryHierarchies q = hierSet (Finset.univ : Finset (Fin q)) := by
  ext H
  rw [mem_hierSet]
  unfold binaryHierarchies
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨fun i _ => h1 i, h2, fun A _ => Finset.subset_univ A, h3, h4⟩, ?_⟩
    have : 1 ≤ q := by
      by_contra hq
      have hq0 : q = 0 := by omega
      subst hq0
      obtain ⟨x, _⟩ := h3 _ h2
      exact x.elim0
    omega
  · rintro ⟨h, hc⟩
    refine ⟨fun i => h.single i (Finset.mem_univ i), h.top, h.ne, h.lam, ?_⟩
    omega

/-- There are `(2k - 3)!!` of them. The statement is for all `k ≥ 1`. -/
theorem card_binaryHierarchies {k : ℕ} (hk : 1 ≤ k) :
    (binaryHierarchies k).card = (2 * k - 3)‼ := by
  rw [binaryHierarchies_eq_hierSet, ShapeCount.card_hierSet (k - 1) (by simp; omega)]
  congr 1
  omega

end Z6
