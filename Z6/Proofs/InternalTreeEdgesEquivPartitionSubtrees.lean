module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Combinatorics.ShapeCount

/-!
# Internal edges of trivalent trees and partitions into two subtrees

Cutting a trivalent tree at an internal edge `A` gives the hierarchy below `A` and a hierarchy on
the complement with one new leaf `none` standing for `A`.  The helper maps `psi` (expand the new
leaf) and `phi` (contract `A`) are mutually inverse on the relevant families.
-/

public section

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6
namespace Auxiliary788

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The ground set of the second piece: the complement of `A` plus the new leaf `none`. -/
abbrev top (A : Finset α) : Finset (Option α) := insert none (Aᶜ.image some)

/-- Expansion of the new leaf `none` to the block `A`. -/
abbrev psi (A : Finset α) (B : Finset (Option α)) : Finset α :=
  (univ.filter fun i => some i ∈ B) ∪ (if none ∈ B then A else ∅)

/-- Contraction of the block `A` to the new leaf `none`. -/
abbrev phi (A B : Finset α) : Finset (Option α) :=
  (B \ A).image some ∪ (if A ⊆ B then {none} else ∅)

theorem some_mem_top {A : Finset α} {i : α} : some i ∈ top A ↔ i ∉ A := by simp [top]

theorem none_mem_top {A : Finset α} : (none : Option α) ∈ top A := by simp [top]

theorem mem_psi {A : Finset α} {B : Finset (Option α)} {i : α} :
    i ∈ psi A B ↔ some i ∈ B ∨ (none ∈ B ∧ i ∈ A) := by
  unfold psi
  split_ifs with h <;> simp [h]

omit [Fintype α] in
theorem some_mem_phi {A B : Finset α} {i : α} : some i ∈ phi A B ↔ i ∈ B ∧ i ∉ A := by
  unfold phi
  split_ifs with h <;> simp

omit [Fintype α] in
theorem none_mem_phi {A B : Finset α} : (none : Option α) ∈ phi A B ↔ A ⊆ B := by
  unfold phi
  split_ifs with h <;> simp [h]

theorem psi_phi {A B : Finset α} (hgood : B ⊆ Aᶜ ∨ A ⊆ B) :
    psi A (phi A B) = B := by
  ext i
  rw [mem_psi, some_mem_phi, none_mem_phi]
  constructor
  · rintro (h | ⟨h, hi⟩)
    · exact h.1
    · exact h hi
  · intro hi
    by_cases hA : i ∈ A
    · right
      refine ⟨?_, hA⟩
      rcases hgood with h | h
      · exact absurd hA (by simpa using h hi)
      · exact h
    · exact Or.inl ⟨hi, hA⟩

theorem phi_psi {A : Finset α} (hA : A.Nonempty) {B : Finset (Option α)} (hB : B ⊆ top A) :
    phi A (psi A B) = B := by
  ext j
  rcases j with _ | i
  · rw [none_mem_phi]
    constructor
    · intro h
      by_contra hn
      obtain ⟨a, ha⟩ := hA
      have := mem_psi.1 (h ha)
      rcases this with h1 | h1
      · exact (some_mem_top.1 (hB h1)) ha
      · exact hn h1.1
    · intro h a ha
      exact mem_psi.2 (Or.inr ⟨h, ha⟩)
  · rw [some_mem_phi]
    constructor
    · rintro ⟨h1, h2⟩
      rcases mem_psi.1 h1 with h | h
      · exact h
      · exact absurd h.2 h2
    · intro h
      exact ⟨mem_psi.2 (Or.inl h), some_mem_top.1 (hB h)⟩

theorem phi_subset_top (A B : Finset α) : phi A B ⊆ top A := by
  intro j hj
  rcases j with _ | i
  · exact none_mem_top
  · exact some_mem_top.2 (some_mem_phi.1 hj).2

theorem psi_mono {A : Finset α} {B B' : Finset (Option α)} (h : B ⊆ B') :
    psi A B ⊆ psi A B' := by
  intro i hi
  rcases mem_psi.1 hi with h1 | h1
  · exact mem_psi.2 (Or.inl (h h1))
  · exact mem_psi.2 (Or.inr ⟨h h1.1, h1.2⟩)

theorem psi_disjoint {A : Finset α} {B B' : Finset (Option α)} (hB : B ⊆ top A)
    (hB' : B' ⊆ top A) (h : Disjoint B B') : Disjoint (psi A B) (psi A B') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rcases mem_psi.1 hi with h1 | h1 <;> rcases mem_psi.1 hi' with h2 | h2
  · exact Finset.disjoint_left.1 h h1 h2
  · exact (some_mem_top.1 (hB h1)) h2.2
  · exact (some_mem_top.1 (hB' h2)) h1.2
  · exact Finset.disjoint_left.1 h h1.1 h2.1

theorem psi_top (A : Finset α) : psi A (top A) = univ := by
  ext i
  rw [mem_psi]
  simp only [mem_univ, iff_true]
  by_cases h : i ∈ A
  · exact Or.inr ⟨none_mem_top, h⟩
  · exact Or.inl (some_mem_top.2 h)

theorem psi_single_some (A : Finset α) (i : α) : psi A {some i} = {i} := by
  ext j
  simp

theorem psi_single_none (A : Finset α) : psi A {none} = A := by
  ext j
  simp

theorem psi_injOn {A : Finset α} (hA : A.Nonempty) :
    Set.InjOn (psi A) {B | B ⊆ top A} := by
  intro B hB B' hB' h
  rw [← phi_psi hA hB, ← phi_psi hA hB', h]

theorem psi_mixed {A C : Finset α} (hC : C ⊆ A) {B : Finset (Option α)} (hB : B ⊆ top A) :
    C ⊆ psi A B ∨ Disjoint C (psi A B) := by
  by_cases hn : none ∈ B
  · exact Or.inl fun i hi => mem_psi.2 (Or.inr ⟨hn, hC hi⟩)
  · right
    rw [Finset.disjoint_left]
    intro i hi hi'
    rcases mem_psi.1 hi' with h | h
    · exact (some_mem_top.1 (hB h)) (hC hi)
    · exact hn h.1

theorem lam_union {A : Finset α} (hA : A.Nonempty) {H1 : Finset (Finset α)}
    {H2 : Finset (Finset (Option α))} (h1 : ShapeCount.Lam A H1)
    (h2 : ShapeCount.Lam (top A) H2) :
    ShapeCount.Lam univ (H1 ∪ H2.image (psi A)) where
  single i _ := by
    by_cases hi : i ∈ A
    · exact mem_union_left _ (h1.single i hi)
    · exact mem_union_right _ (mem_image.2
        ⟨{some i}, h2.single (some i) (some_mem_top.2 hi), psi_single_some A i⟩)
  top := mem_union_right _ (mem_image.2 ⟨top A, h2.top, psi_top A⟩)
  sub B _ := subset_univ B
  ne B hB := by
    rcases mem_union.1 hB with h | h
    · exact h1.ne B h
    · obtain ⟨B', hB', rfl⟩ := mem_image.1 h
      obtain ⟨j, hj⟩ := h2.ne B' hB'
      rcases j with _ | i
      · obtain ⟨a, ha⟩ := hA
        exact ⟨a, mem_psi.2 (Or.inr ⟨hj, ha⟩)⟩
      · exact ⟨i, mem_psi.2 (Or.inl hj)⟩
  lam B hB C hC := by
    rcases mem_union.1 hB with hB | hB <;> rcases mem_union.1 hC with hC | hC
    · exact h1.lam B hB C hC
    · obtain ⟨C', hC', rfl⟩ := mem_image.1 hC
      rcases psi_mixed (h1.sub B hB) (h2.sub C' hC') with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      rcases psi_mixed (h1.sub C hC) (h2.sub B' hB') with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
    · obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      obtain ⟨C', hC', rfl⟩ := mem_image.1 hC
      rcases h2.lam B' hB' C' hC' with h | h | h
      · exact Or.inl (psi_mono h)
      · exact Or.inr (Or.inl (psi_mono h))
      · exact Or.inr (Or.inr (psi_disjoint (h2.sub B' hB') (h2.sub C' hC') h))

theorem card_top (A : Finset α) : (top A).card = Fintype.card α - A.card + 1 := by
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _),
    card_compl]

theorem inter_eq {A : Finset α} (hA : A.Nonempty) {H1 : Finset (Finset α)}
    {H2 : Finset (Finset (Option α))} (h1 : ShapeCount.Lam A H1)
    (h2 : ShapeCount.Lam (top A) H2) : H1 ∩ H2.image (psi A) = {A} := by
  ext X
  simp only [mem_inter, mem_image, mem_singleton]
  constructor
  · rintro ⟨hX1, B, hB, rfl⟩
    have hsub := h1.sub _ hX1
    have hBs : ∀ i, some i ∉ B := fun i hi =>
      (some_mem_top.1 (h2.sub B hB hi)) (hsub (mem_psi.2 (Or.inl hi)))
    obtain ⟨j, hj⟩ := h2.ne B hB
    rcases j with _ | i
    · have : B = {none} := by
        ext k
        rcases k with _ | i
        · simp [hj]
        · simp [hBs i]
      rw [this, psi_single_none]
    · exact absurd hj (hBs i)
  · rintro rfl
    exact ⟨h1.top, {none}, h2.single none none_mem_top, psi_single_none _⟩

theorem card_union_add {A : Finset α} (hA : A.Nonempty) {H1 : Finset (Finset α)}
    {H2 : Finset (Finset (Option α))} (h1 : ShapeCount.Lam A H1)
    (h2 : ShapeCount.Lam (top A) H2) :
    (H1 ∪ H2.image (psi A)).card + 1 = H1.card + H2.card := by
  have := card_union_add_card_inter H1 (H2.image (psi A))
  rw [inter_eq hA h1 h2, card_singleton,
    card_image_of_injOn ((psi_injOn hA).mono fun B hB => h2.sub B (Finset.mem_coe.1 hB))] at this
  exact this

theorem union_mem_hierSet {A : Finset α} (hA : A.Nonempty) {H1 : Finset (Finset α)}
    {H2 : Finset (Finset (Option α))} (h1 : H1 ∈ ShapeCount.hierSet A)
    (h2 : H2 ∈ ShapeCount.hierSet (top A)) :
    H1 ∪ H2.image (psi A) ∈ ShapeCount.hierSet (univ : Finset α) := by
  rw [ShapeCount.mem_hierSet] at h1 h2 ⊢
  refine ⟨lam_union hA h1.1 h2.1, ?_⟩
  have h3 := card_union_add hA h1.1 h2.1
  have h4 := card_top A
  have h5 : A.card ≤ Fintype.card α := card_le_univ A
  rw [card_univ]
  omega

theorem no_some {A : Finset α} {B : Finset (Option α)} (hB : B ⊆ top A) (h : psi A B ⊆ A)
    (i : α) : some i ∉ B := fun hi =>
  (some_mem_top.1 (hB hi)) (h (mem_psi.2 (Or.inl hi)))

theorem eq_single_none {A : Finset α} (hA : A.Nonempty) {B : Finset (Option α)}
    (hB : B ⊆ top A) (h : psi A B = A) : B = {none} := by
  ext k
  rcases k with _ | i
  · simp only [mem_singleton, iff_true]
    obtain ⟨a, ha⟩ := hA
    rcases mem_psi.1 (by rw [h]; exact ha : a ∈ psi A B) with h' | h'
    · exact absurd ha (some_mem_top.1 (hB h'))
    · exact h'.1
  · simpa using no_some hB h.le i

theorem mem_H2_iff {A : Finset α} (hA : A.Nonempty) {H1 : Finset (Finset α)}
    {H2 : Finset (Finset (Option α))} (h1 : ShapeCount.Lam A H1)
    (h2 : ShapeCount.Lam (top A) H2) {B : Finset (Option α)} :
    B ∈ H2 ↔ B ⊆ top A ∧ psi A B ∈ H1 ∪ H2.image (psi A) ∧ (psi A B ⊆ A → psi A B = A) := by
  constructor
  · intro hB
    refine ⟨h2.sub B hB, mem_union_right _ (mem_image_of_mem _ hB), fun hs => ?_⟩
    obtain ⟨j, hj⟩ := h2.ne B hB
    rcases j with _ | i
    · exact Subset.antisymm hs fun a ha => mem_psi.2 (Or.inr ⟨hj, ha⟩)
    · exact absurd hj (no_some (h2.sub B hB) hs i)
  · rintro ⟨hB, hT, hn⟩
    rcases mem_union.1 hT with h | h
    · have := eq_single_none hA hB (hn (h1.sub _ h))
      rw [this]
      exact h2.single none none_mem_top
    · obtain ⟨B', hB', he⟩ := mem_image.1 h
      have : B' = B := psi_injOn hA (h2.sub B' hB') hB he
      rwa [← this]

theorem pieces_ext {A : Finset α} (hA : A.Nonempty) {H1 H1' : Finset (Finset α)}
    {H2 H2' : Finset (Finset (Option α))} (h1 : ShapeCount.Lam A H1)
    (h1' : ShapeCount.Lam A H1') (h2 : ShapeCount.Lam (top A) H2)
    (h2' : ShapeCount.Lam (top A) H2')
    (h : H1 ∪ H2.image (psi A) = H1' ∪ H2'.image (psi A)) : H1 = H1' ∧ H2 = H2' := by
  have key : ∀ {K : Finset (Finset α)} {K2 : Finset (Finset (Option α))},
      ShapeCount.Lam A K → ShapeCount.Lam (top A) K2 →
      (K ∪ K2.image (psi A)).filter (· ⊆ A) = K := by
    intro K K2 hK hK2
    ext X
    simp only [mem_filter, mem_union, mem_image]
    constructor
    · rintro ⟨hX | ⟨B, hB, rfl⟩, hXA⟩
      · exact hX
      · have := (mem_H2_iff hA hK hK2 (B := B)).1 hB
        rw [this.2.2 hXA]
        exact hK.top
    · intro hX
      exact ⟨Or.inl hX, hK.sub X hX⟩
  have e1 : H1 = H1' := by
    rw [← key h1 h2, ← key h1' h2', h]
  refine ⟨e1, ?_⟩
  subst e1
  ext B
  rw [mem_H2_iff hA h1 h2, mem_H2_iff hA h1 h2', h]

omit [Fintype α] in
theorem phi_self (A : Finset α) : phi A A = {none} := by
  ext j
  rcases j with _ | i
  · simp
  · simp

omit [Fintype α] in
theorem phi_single {A : Finset α} (hA : A.Nonempty) {i : α} (hi : i ∉ A) :
    phi A {i} = {some i} := by
  ext j
  rcases j with _ | j
  · simp only [none_mem_phi, mem_singleton, reduceCtorEq, iff_false]
    intro h
    obtain ⟨a, ha⟩ := hA
    exact hi (by rw [mem_singleton.1 (h ha)] at ha; exact ha)
  · simp only [some_mem_phi, mem_singleton, Option.some.injEq]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, hi⟩

theorem phi_univ (A : Finset α) : phi A univ = top A := by
  ext j
  rcases j with _ | i
  · simp
  · simp

omit [Fintype α] in
theorem phi_mono {A B B' : Finset α} (h : B ⊆ B') : phi A B ⊆ phi A B' := by
  intro j hj
  rcases j with _ | i
  · exact none_mem_phi.2 ((none_mem_phi.1 hj).trans h)
  · exact some_mem_phi.2 ⟨h (some_mem_phi.1 hj).1, (some_mem_phi.1 hj).2⟩

omit [Fintype α] in
theorem phi_disjoint {A : Finset α} (hA : A.Nonempty) {B B' : Finset α} (h : Disjoint B B') :
    Disjoint (phi A B) (phi A B') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  rcases j with _ | i
  · obtain ⟨a, ha⟩ := hA
    exact Finset.disjoint_left.1 h (none_mem_phi.1 hj ha) (none_mem_phi.1 hj' ha)
  · exact Finset.disjoint_left.1 h (some_mem_phi.1 hj).1 (some_mem_phi.1 hj').1

theorem decomp {A : Finset α} {T : Finset (Finset α)} (hT : ShapeCount.Lam univ T)
    (hAT : A ∈ T) (hcard : T.card + 1 = 2 * Fintype.card α) :
    ∃ (H1 : Finset (Finset α)) (H2 : Finset (Finset (Option α))),
      H1 ∈ ShapeCount.hierSet A ∧ H2 ∈ ShapeCount.hierSet (top A) ∧
        H1 ∪ H2.image (psi A) = T := by
  have hA : A.Nonempty := hT.ne A hAT
  set H1 := T.filter (· ⊆ A) with hH1
  set T2 := T.filter (fun B => B ⊆ Aᶜ ∨ A ⊆ B) with hT2
  have hlam1 : ShapeCount.Lam A H1 := hT.restrict hAT
  have hAT2 : A ∈ T2 := mem_filter.2 ⟨hAT, Or.inr subset_rfl⟩
  have hcover : H1 ∪ T2 = T := by
    ext B
    simp only [hH1, hT2, mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hB
      by_cases hBA : B ⊆ A
      · exact Or.inl ⟨hB, hBA⟩
      · refine Or.inr ⟨hB, ?_⟩
        rcases hT.lam B hB A hAT with h | h | h
        · exact absurd h hBA
        · exact Or.inr h
        · left
          intro i hi
          rw [mem_compl]
          exact fun hiA => Finset.disjoint_left.1 h hi hiA
  have hinter : H1 ∩ T2 = {A} := by
    ext X
    simp only [hH1, hT2, mem_inter, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hX, hXA⟩, -, h | h⟩
      · obtain ⟨x, hx⟩ := hT.ne X hX
        exact absurd (hXA hx) (mem_compl.1 (h hx))
      · exact Subset.antisymm hXA h
    · rintro rfl
      exact ⟨⟨hAT, subset_rfl⟩, hAT, Or.inr subset_rfl⟩
  have hinj : Set.InjOn (phi A) (T2 : Set (Finset α)) := by
    intro B hB B' hB' h
    rw [← psi_phi (mem_filter.1 hB).2, ← psi_phi (mem_filter.1 hB').2, h]
  set H2 := T2.image (phi A) with hH2
  have hlam2 : ShapeCount.Lam (top A) H2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases j with _ | i
      · refine mem_image.2 ⟨A, hAT2, ?_⟩
        rw [phi_self]
      · have hi := some_mem_top.1 hj
        refine mem_image.2 ⟨{i}, mem_filter.2 ⟨hT.single i (mem_univ i), Or.inl ?_⟩, ?_⟩
        · intro x hx
          rw [mem_singleton] at hx
          rw [mem_compl, hx]
          exact hi
        · exact phi_single hA hi
    · exact mem_image.2 ⟨univ, mem_filter.2 ⟨hT.top, Or.inr (subset_univ A)⟩, phi_univ A⟩
    · intro B hB
      obtain ⟨B', -, rfl⟩ := mem_image.1 hB
      exact phi_subset_top A B'
    · intro B hB
      obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      obtain ⟨hB'T, hgood⟩ := mem_filter.1 hB'
      obtain ⟨x, hx⟩ := hT.ne B' hB'T
      by_cases hAB : A ⊆ B'
      · exact ⟨none, none_mem_phi.2 hAB⟩
      · have : B' ⊆ Aᶜ := hgood.resolve_right hAB
        exact ⟨some x, some_mem_phi.2 ⟨hx, by simpa using this hx⟩⟩
    · intro B hB C hC
      obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      obtain ⟨C', hC', rfl⟩ := mem_image.1 hC
      rcases hT.lam B' (mem_filter.1 hB').1 C' (mem_filter.1 hC').1 with h | h | h
      · exact Or.inl (phi_mono h)
      · exact Or.inr (Or.inl (phi_mono h))
      · exact Or.inr (Or.inr (phi_disjoint hA h))
  have hc2 : H2.card = T2.card := card_image_of_injOn hinj
  have hb1 := ShapeCount.Lam.card_succ_le _ rfl hlam1
  have hb2 := ShapeCount.Lam.card_succ_le _ rfl hlam2
  have hu := card_union_add_card_inter H1 T2
  rw [hcover, hinter, card_singleton] at hu
  have h4 := card_top A
  have h5 : A.card ≤ Fintype.card α := card_le_univ A
  refine ⟨H1, H2, ShapeCount.mem_hierSet.2 ⟨hlam1, by omega⟩,
    ShapeCount.mem_hierSet.2 ⟨hlam2, by omega⟩, ?_⟩
  rw [hH2, image_image]
  have : T2.image (psi A ∘ phi A) = T2 := by
    exact (image_congr (f := psi A ∘ phi A) (g := id) (s := T2)
      (fun B hB => psi_phi (mem_filter.1 (Finset.mem_coe.1 hB)).2)).trans image_id
  rw [this, hcover]

end Auxiliary788

/-- The block A is the side away from the original root. The other side retains the root and uses none
to mark its new leaf. In the assembled hierarchy every edge containing that new leaf expands it to
A, with the two copies of the joined edge identified by the union. -/
theorem internal_tree_edges_equiv_partition_subtrees (n : ℕ) (hn : 2 ≤ n) :
    let Blocks := {A : Finset (Fin (n + 1)) // 2 ≤ A.card ∧ A ≠ univ}
    let Pieces := Σ A : Blocks,
      ↥(ShapeCount.hierSet A.1) ×
        ↥(ShapeCount.hierSet (insert none ((A.1)ᶜ.image some)))
    let Edge := Σ T : ↥(trivalentTrees n),
      {A : ↥T.1 // 2 ≤ A.1.card ∧ A.1 ≠ univ}
    ∃ e : Pieces ≃ Edge, ∀ x : Pieces,
      (e x).2.1.1 = x.1.1 ∧
      (e x).1.1 = x.2.1.1 ∪ x.2.2.1.image (fun B =>
        (univ.filter fun i => some i ∈ B) ∪ (if none ∈ B then x.1.1 else ∅)) := by
  have _ := hn
  intro Blocks Pieces Edge
  have hmem : ∀ H, H ∈ trivalentTrees n ↔
      H ∈ ShapeCount.hierSet (univ : Finset (Fin (n + 1))) := by
    intro H
    unfold trivalentTrees
    rw [binaryHierarchies_eq_hierSet]
  have hne : ∀ x : Pieces, x.1.1.Nonempty := fun x =>
    Finset.card_pos.1 (by have := x.1.2.1; omega)
  have hunion : ∀ x : Pieces, x.2.1.1 ∪ x.2.2.1.image (Auxiliary788.psi x.1.1) ∈
      ShapeCount.hierSet (univ : Finset (Fin (n + 1))) := fun x =>
    Auxiliary788.union_mem_hierSet (hne x) x.2.1.2 x.2.2.2
  let f : Pieces → Edge := fun x =>
    ⟨⟨x.2.1.1 ∪ x.2.2.1.image (Auxiliary788.psi x.1.1), (hmem _).2 (hunion x)⟩,
      ⟨⟨x.1.1, mem_union_left _ (ShapeCount.mem_hierSet.1 x.2.1.2).1.top⟩, x.1.2⟩⟩
  have hext : ∀ a b : Edge, a.1.1 = b.1.1 → a.2.1.1 = b.2.1.1 → a = b := by
    rintro ⟨⟨T, hT⟩, ⟨⟨A, hA⟩, hc⟩⟩ ⟨⟨T', hT'⟩, ⟨⟨A', hA'⟩, hc'⟩⟩ h1 h2
    simp only at h1 h2
    subst h1 h2
    rfl
  have hinj : Function.Injective f := by
    rintro ⟨⟨A, hA2⟩, ⟨H1, h1⟩, ⟨H2, h2⟩⟩ ⟨⟨A', hA2'⟩, ⟨H1', h1'⟩, ⟨H2', h2'⟩⟩ h
    have hT := congrArg (fun e : Edge => e.1.1) h
    have hA := congrArg (fun e : Edge => e.2.1.1) h
    simp only at hT hA
    subst hA
    obtain ⟨e1, e2⟩ := Auxiliary788.pieces_ext (hne ⟨⟨A, hA2⟩, ⟨H1, h1⟩, ⟨H2, h2⟩⟩)
      (ShapeCount.mem_hierSet.1 h1).1 (ShapeCount.mem_hierSet.1 h1').1
      (ShapeCount.mem_hierSet.1 h2).1 (ShapeCount.mem_hierSet.1 h2').1 hT
    subst e1 e2
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨T, hT⟩, ⟨⟨A, hAT⟩, hc⟩⟩
    have hT' := ShapeCount.mem_hierSet.1 ((hmem T).1 hT)
    obtain ⟨H1, H2, hH1, hH2, heq⟩ := Auxiliary788.decomp hT'.1 hAT (by simpa using hT'.2)
    refine ⟨⟨⟨A, hc⟩, ⟨H1, hH1⟩, ⟨H2, hH2⟩⟩, hext _ _ ?_ rfl⟩
    exact heq
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun x => ⟨rfl, rfl⟩⟩

end Z6
