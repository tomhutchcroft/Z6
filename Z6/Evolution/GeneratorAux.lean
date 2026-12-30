/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Finite/BlockRates.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Finite/BoundaryRate.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Finite/OpeningGenerator.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import PercLib.Probability.CovarianceRusso

/-! # Finite merger generator helpers -/

@[expose] public section
noncomputable section
namespace Z6
namespace Auxiliary27

open Finset PercLib.Probability.FiniteProfile

theorem expectation_increment {E : Type*} [Fintype E] (q : E → ℝ) (e : E)
    (g : (E → Bool) → ℝ) :
    expectation q (fun ω => g (force e true ω) - g ω) =
      (1 - q e) * expectation q (difference e g) := by
  have hdiff : expectation q (difference e g) =
      expectation q (fun ω => g (force e true ω)) -
        expectation q (fun ω => g (force e false ω)) := by
    simp only [expectation, difference, sub_mul, sum_sub_distrib]
  have hincr : expectation q (fun ω => g (force e true ω) - g ω) =
      expectation q (fun ω => g (force e true ω)) - expectation q g := by
    simp only [expectation, sub_mul, sum_sub_distrib]
  rw [hincr, hdiff, expectation_split q e g]
  ring

theorem expectation_opening_deriv {E : Type*} [Fintype E] (J : E → ℝ)
    (β : ℝ) (g : (E → Bool) → ℝ) :
    HasDerivAt (fun b => expectation (fun e => 1 - Real.exp (-b * J e)) g)
      (expectation (fun e => 1 - Real.exp (-β * J e))
        (fun ω => ∑ e, J e * (g (force e true ω) - g ω))) β := by
  apply (expectation_intensity_hasDerivAt J β g).congr_deriv
  let q := fun e => 1 - Real.exp (-β * J e)
  calc
    _ = ∑ e, J e * expectation q (fun ω => g (force e true ω) - g ω) := by
      apply sum_congr rfl
      intro e _
      rw [expectation_increment]
      dsimp only [q]
      ring
    _ = _ := by
      classical
      simp only [expectation, sum_mul, mul_sum, mul_assoc]
      rw [Finset.sum_comm]

abbrev Bond (Λ : Type*) := {e : Sym2 Λ // ¬ e.IsDiag}

def edgeRel {Λ : Type*} (ω : Bond Λ → Bool) (a b : Λ) : Prop :=
  ∃ h : ¬ (s(a, b)).IsDiag, ω ⟨s(a, b), h⟩ = true

theorem edgeRel_symm {Λ : Type*} (ω : Bond Λ → Bool) {a b : Λ}
    (h : edgeRel ω a b) : edgeRel ω b a := by
  obtain ⟨hd, ho⟩ := h
  have hd' : ¬ (s(b, a)).IsDiag := by simpa only [Sym2.eq_swap] using hd
  refine ⟨hd', ?_⟩
  have he : (⟨s(b, a), hd'⟩ : Bond Λ) = ⟨s(a, b), hd⟩ :=
    Subtype.ext Sym2.eq_swap
  simpa only [he] using ho

def components {Λ : Type*} (ω : Bond Λ → Bool) : Setoid Λ :=
  Relation.EqvGen.setoid (edgeRel ω)

theorem components_iff {Λ : Type*} (ω : Bond Λ → Bool) (a b : Λ) :
    components ω a b ↔ Relation.ReflTransGen (edgeRel ω) a b := by
  let : Std.Symm (edgeRel ω) := ⟨fun _ _ => edgeRel_symm ω⟩
  change Relation.EqvGen (edgeRel ω) a b ↔ _
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen]

open Classical in
def partition {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (ω : Bond Λ → Bool) : Finset (Finset Λ) :=
  Finset.univ.image fun x => Finset.univ.filter fun y => components ω x y

theorem partition_eq_draft {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (ω : Bond Λ → Bool) : partition ω =
      (open Classical in Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag,
          ω ⟨s(a, c), h⟩ = true) x y) := by
  classical
  unfold partition
  congr 1
  funext x
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact components_iff ω x y

def edgeSetoid {Λ : Type*} (e : Sym2 Λ) : Setoid Λ :=
  Relation.EqvGen.setoid (fun x y => s(x,y) = e)

theorem edgeRel_force_iff {Λ : Type*} (ω : Bond Λ → Bool) (e : Bond Λ)
    (x y : Λ) :
    edgeRel (force e true ω) x y ↔ edgeRel ω x y ∨ s(x,y) = e.1 := by
  classical
  let : DecidableEq (Bond Λ) := Classical.decEq _
  constructor
  · rintro ⟨hd, ho⟩
    by_cases he : (⟨s(x,y), hd⟩ : Bond Λ) = e
    · exact Or.inr (congrArg Subtype.val he)
    · have hu : force e true ω ⟨s(x,y), hd⟩ = ω ⟨s(x,y), hd⟩ := by
        simp only [force]
        exact Function.update_of_ne he true ω
      exact Or.inl ⟨hd, hu ▸ ho⟩
  · rintro (⟨hd, ho⟩ | he)
    · refine ⟨hd, ?_⟩
      by_cases he : (⟨s(x,y), hd⟩ : Bond Λ) = e
      · simp [force, he]
      · simp only [force]
        rw [Function.update_of_ne he]
        exact ho
    · have hd : ¬ (s(x,y)).IsDiag := by simpa only [he] using e.2
      refine ⟨hd, ?_⟩
      have hs : (⟨s(x,y), hd⟩ : Bond Λ) = e := Subtype.ext he
      simp [force, hs]

def merge {Λ : Type*} (π : Setoid Λ) (e : Sym2 Λ) : Setoid Λ :=
  π ⊔ edgeSetoid e

theorem components_force {Λ : Type*} (ω : Bond Λ → Bool) (e : Bond Λ) :
    components (force e true ω) = merge (components ω) e.1 := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y hxy
    rcases (edgeRel_force_iff ω e x y).mp hxy with h | h
    · have hle : components ω ≤ merge (components ω) e.1 := le_sup_left
      exact Setoid.le_def.mp hle (Relation.EqvGen.rel _ _ h)
    · have hle : edgeSetoid e.1 ≤ merge (components ω) e.1 := le_sup_right
      exact Setoid.le_def.mp hle (Relation.EqvGen.rel _ _ h)
  · apply sup_le
    · apply Setoid.eqvGen_le
      intro x y hxy
      exact Relation.EqvGen.rel _ _ ((edgeRel_force_iff ω e x y).mpr (Or.inl hxy))
    · apply Setoid.eqvGen_le
      intro x y hxy
      exact Relation.EqvGen.rel _ _ ((edgeRel_force_iff ω e x y).mpr (Or.inr hxy))

theorem edgeSetoid_le_iff {Λ : Type*} (r : Setoid Λ) (a b : Λ) :
    edgeSetoid s(a,b) ≤ r ↔ r a b := by
  constructor
  · intro h
    exact Setoid.le_def.mp h (Relation.EqvGen.rel _ _ rfl)
  · intro hab
    apply Setoid.eqvGen_le
    intro x y hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact r.iseqv.symm hab

theorem merge_le_iff {Λ : Type*} (π r : Setoid Λ) (a b : Λ) :
    merge π s(a,b) ≤ r ↔ π ≤ r ∧ r a b := by
  rw [merge, sup_le_iff, edgeSetoid_le_iff]

def joined {Λ : Type*} (π : Setoid Λ) (a b : Λ) : Setoid Λ where
  r x y := π x y ∨ (π x a ∨ π x b) ∧ (π y a ∨ π y b)
  iseqv := by
    constructor
    · intro x
      exact Or.inl (π.iseqv.refl x)
    · intro x y h
      rcases h with h | h
      · exact Or.inl (π.iseqv.symm h)
      · exact Or.inr ⟨h.2, h.1⟩
    · intro x y z hxy hyz
      rcases hxy with hxy | ⟨hx, hy⟩
      · rcases hyz with hyz | ⟨hy, hz⟩
        · exact Or.inl (π.iseqv.trans hxy hyz)
        · exact Or.inr ⟨by
            rcases hy with hya | hyb
            · exact Or.inl (π.iseqv.trans hxy hya)
            · exact Or.inr (π.iseqv.trans hxy hyb), hz⟩
      · rcases hyz with hyz | ⟨hy', hz⟩
        · exact Or.inr ⟨hx, by
            rcases hy with hya | hyb
            · exact Or.inl (π.iseqv.trans (π.iseqv.symm hyz) hya)
            · exact Or.inr (π.iseqv.trans (π.iseqv.symm hyz) hyb)⟩
        · exact Or.inr ⟨hx, hz⟩

theorem merge_iff {Λ : Type*} (π : Setoid Λ) (a b x y : Λ) :
    merge π s(a,b) x y ↔
      π x y ∨ (π x a ∨ π x b) ∧ (π y a ∨ π y b) := by
  have heq : merge π s(a,b) = joined π a b := by
    apply le_antisymm
    · apply (merge_le_iff π (joined π a b) a b).mpr
      constructor
      · intro x y hxy
        exact Or.inl hxy
      · exact Or.inr ⟨Or.inl (π.iseqv.refl a), Or.inr (π.iseqv.refl b)⟩
    · intro x y hxy
      rcases hxy with hxy | ⟨hx, hy⟩
      · exact Setoid.le_def.mp (le_sup_left : π ≤ merge π s(a,b)) hxy
      · have hπ : π ≤ merge π s(a,b) := le_sup_left
        have hab : merge π s(a,b) a b :=
          Setoid.le_def.mp (le_sup_right : edgeSetoid s(a,b) ≤ merge π s(a,b))
            (Relation.EqvGen.rel _ _ rfl)
        have hxa : merge π s(a,b) x a := by
          rcases hx with h | h
          · exact Setoid.le_def.mp hπ h
          · exact (merge π s(a,b)).iseqv.trans (Setoid.le_def.mp hπ h)
              ((merge π s(a,b)).iseqv.symm hab)
        have hay : merge π s(a,b) a y := by
          rcases hy with h | h
          · exact (merge π s(a,b)).iseqv.symm (Setoid.le_def.mp hπ h)
          · exact (merge π s(a,b)).iseqv.trans hab
              ((merge π s(a,b)).iseqv.symm (Setoid.le_def.mp hπ h))
        exact (merge π s(a,b)).iseqv.trans hxa hay
  rw [heq]
  rfl

open Classical in
def classFinset {Λ : Type*} [Fintype Λ] (π : Setoid Λ) (x : Λ) : Finset Λ :=
  Finset.univ.filter fun y => π x y

open Classical in
def blocks {Λ : Type*} [Fintype Λ] (π : Setoid Λ) : Finset (Finset Λ) :=
  Finset.univ.image (classFinset π)

theorem mem_classFinset {Λ : Type*} [Fintype Λ] (π : Setoid Λ) (x y : Λ) :
    y ∈ classFinset π x ↔ π x y := by
  classical
  simp [classFinset]

theorem classFinset_eq_iff {Λ : Type*} [Fintype Λ] (π : Setoid Λ) (x y : Λ) :
    classFinset π x = classFinset π y ↔ π x y := by
  constructor
  · intro h
    have hy : y ∈ classFinset π y := (mem_classFinset π y y).mpr (π.iseqv.refl y)
    exact (mem_classFinset π x y).mp (h ▸ hy)
  · intro h
    ext z
    simp only [mem_classFinset]
    exact ⟨fun hx => π.iseqv.trans (π.iseqv.symm h) hx,
      fun hy => π.iseqv.trans h hy⟩

theorem partition_eq_blocks {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (ω : Bond Λ → Bool) : partition ω = blocks (components ω) := by
  classical
  unfold partition blocks
  ext C
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_classFinset]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_classFinset]

theorem classFinset_merge_same {Λ : Type*} [Fintype Λ] (π : Setoid Λ)
    (a b x : Λ) (hab : π a b) :
    classFinset (merge π s(a,b)) x = classFinset π x := by
  ext y
  simp only [mem_classFinset, merge_iff]
  constructor
  · rintro (hxy | ⟨hx, hy⟩)
    · exact hxy
    · rcases hx with hxa | hxb
      · rcases hy with hya | hyb
        · exact π.iseqv.trans hxa (π.iseqv.symm hya)
        · exact π.iseqv.trans hxa (π.iseqv.trans hab (π.iseqv.symm hyb))
      · rcases hy with hya | hyb
        · exact π.iseqv.trans hxb
            (π.iseqv.trans (π.iseqv.symm hab) (π.iseqv.symm hya))
        · exact π.iseqv.trans hxb (π.iseqv.symm hyb)
  · exact Or.inl

theorem classFinset_merge_left {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (π : Setoid Λ)
    (a b x : Λ) (hxa : π x a) :
    classFinset (merge π s(a,b)) x = classFinset π a ∪ classFinset π b := by
  ext y
  simp only [mem_classFinset, Finset.mem_union, merge_iff]
  constructor
  · rintro (hxy | ⟨hx, hy⟩)
    · exact Or.inl (π.iseqv.trans (π.iseqv.symm hxa) hxy)
    · rcases hy with hya | hyb
      · exact Or.inl (π.iseqv.symm hya)
      · exact Or.inr (π.iseqv.symm hyb)
  · intro hy
    exact Or.inr ⟨Or.inl hxa, by
      rcases hy with hya | hyb
      · exact Or.inl (π.iseqv.symm hya)
      · exact Or.inr (π.iseqv.symm hyb)⟩

theorem classFinset_merge_right {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (π : Setoid Λ)
    (a b x : Λ) (hxb : π x b) :
    classFinset (merge π s(a,b)) x = classFinset π a ∪ classFinset π b := by
  rw [Sym2.eq_swap, classFinset_merge_left π b a x hxb, Finset.union_comm]

theorem classFinset_merge_other {Λ : Type*} [Fintype Λ] (π : Setoid Λ)
    (a b x : Λ) (hxa : ¬π x a) (hxb : ¬π x b) :
    classFinset (merge π s(a,b)) x = classFinset π x := by
  ext y
  simp only [mem_classFinset, merge_iff]
  exact ⟨fun h => h.resolve_right (fun hh => (hh.1.elim hxa hxb)), Or.inl⟩

theorem blocks_merge_distinct {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (π : Setoid Λ)
    (a b : Λ) :
    blocks (merge π s(a,b)) =
      insert (classFinset π a ∪ classFinset π b)
        (((blocks π).erase (classFinset π a)).erase (classFinset π b)) := by
  classical
  ext C
  simp only [blocks, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hxa : π x a
    · exact Or.inl (classFinset_merge_left π a b x hxa)
    · by_cases hxb : π x b
      · exact Or.inl (classFinset_merge_right π a b x hxb)
      · right
        rw [classFinset_merge_other π a b x hxa hxb]
        refine ⟨?_, ?_, x, rfl⟩
        · intro h
          exact hxb ((classFinset_eq_iff π x b).mp h)
        · intro h
          exact hxa ((classFinset_eq_iff π x a).mp h)
  · rintro (hC | ⟨hB, hA, x, rfl⟩)
    · refine ⟨a, ?_⟩
      simpa only [hC] using classFinset_merge_left π a b a (π.iseqv.refl a)
    · have hxa : ¬π x a := fun h => hA ((classFinset_eq_iff π x a).mpr h)
      have hxb : ¬π x b := fun h => hB ((classFinset_eq_iff π x b).mpr h)
      exact ⟨x, classFinset_merge_other π a b x hxa hxb⟩

theorem merge_mono_ends {Λ : Type*} (π : Setoid Λ)
    {x x' y y' : Λ} (hx : π x x') (hy : π y y') :
    merge π s(x,y) ≤ merge π s(x',y') := by
  let r := merge π s(x',y')
  obtain ⟨hπ, hr⟩ := (merge_le_iff π r x' y').mp le_rfl
  exact (merge_le_iff π r x y).mpr
    ⟨hπ, r.iseqv.trans (Setoid.le_def.mp hπ hx)
      (r.iseqv.trans hr (r.iseqv.symm (Setoid.le_def.mp hπ hy)))⟩

def mergeBlocks {Λ : Type*} (π : Setoid Λ) (k : Sym2 (Quotient π)) : Setoid Λ :=
  merge π (k.map Quotient.out)

theorem mergeBlocks_project {Λ : Type*} (π : Setoid Λ) (e : Sym2 Λ) :
    mergeBlocks π (e.map (Quotient.mk π)) = merge π e := by
  induction e using Sym2.ind with
  | _ x y =>
    have hx : π (Quotient.mk π x).out x := Quotient.exact (Quotient.out_eq _)
    have hy : π (Quotient.mk π y).out y := Quotient.exact (Quotient.out_eq _)
    exact le_antisymm (merge_mono_ends π hx hy)
      (merge_mono_ends π (π.iseqv.symm hx) (π.iseqv.symm hy))

theorem mergeBlocks_diag {Λ : Type*} (π : Setoid Λ)
    {k : Sym2 (Quotient π)} (hk : k.IsDiag) : mergeBlocks π k = π := by
  induction k using Sym2.ind with
  | _ A B =>
    obtain rfl := Sym2.mk_isDiag_iff.mp hk
    exact le_antisymm ((merge_le_iff π π _ _).mpr ⟨le_rfl, π.iseqv.refl _⟩)
      le_sup_left

open Classical in
def blockRate {Λ : Type*} [Fintype Λ] (J : Sym2 Λ → ℝ)
    (π : Setoid Λ) (k : Sym2 (Quotient π)) : ℝ :=
  ∑ e : Sym2 Λ, if e.map (Quotient.mk π) = k then J e else 0

open Classical in
def blockKeys {Λ : Type*} [Fintype Λ] (π : Setoid Λ) :
    Finset (Sym2 (Quotient π)) :=
  ((Finset.univ : Finset (Sym2 Λ)).image (Sym2.map (Quotient.mk π))).filter
    (fun k => ¬k.IsDiag)

theorem bondGenerator_block_sum {Λ : Type*} [Fintype Λ] (J : Sym2 Λ → ℝ)
    (f : Finset (Finset Λ) → ℝ) (π : Setoid Λ) :
    ∑ e : Sym2 Λ, J e * (f (blocks (merge π e)) - f (blocks π)) =
      ∑ k ∈ blockKeys π, blockRate J π k *
        (f (blocks (mergeBlocks π k)) - f (blocks π)) := by
  classical
  let keys := (Finset.univ : Finset (Sym2 Λ)).image (Sym2.map (Quotient.mk π))
  let D := fun k => f (blocks (mergeBlocks π k)) - f (blocks π)
  calc
    _ = ∑ k ∈ keys, blockRate J π k * D k := by
      simp only [blockRate, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      have he : e.map (Quotient.mk π) ∈ keys :=
        Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
      simp [he, D, mergeBlocks_project]
    _ = _ := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      have hd : k.IsDiag := by simpa [blockKeys, keys, hk] using hnot
      simp [mergeBlocks_diag π hd]

open Classical in
theorem blockRate_eq_crossing {Λ : Type*} [Fintype Λ]
    (J : Sym2 Λ → ℝ) (π : Setoid Λ) (A B : Quotient π) (hAB : A ≠ B) :
    blockRate J π s(A,B) =
      ∑ x ∈ Finset.univ.filter (fun x => Quotient.mk π x = A),
        ∑ y ∈ Finset.univ.filter (fun y => Quotient.mk π y = B), J s(x,y) := by
  classical
  let a := Finset.univ.filter fun x => Quotient.mk π x = A
  let b := Finset.univ.filter fun y => Quotient.mk π y = B
  let pair := fun p : Λ × Λ => s(p.1,p.2)
  have ha {x : Λ} : x ∈ a ↔ Quotient.mk π x = A := by simp [a]
  have hb {y : Λ} : y ∈ b ↔ Quotient.mk π y = B := by simp [b]
  have hfiber : Finset.univ.filter
      (fun e : Sym2 Λ => e.map (Quotient.mk π) = s(A,B)) =
      (a ×ˢ b).image pair := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Sym2.map_mk, Sym2.eq_iff, Finset.mem_image]
      constructor
      · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
        · exact ⟨(x,y), Finset.mem_product.mpr ⟨ha.mpr hx,hb.mpr hy⟩,rfl⟩
        · exact ⟨(y,x), Finset.mem_product.mpr ⟨ha.mpr hy,hb.mpr hx⟩,Sym2.eq_swap⟩
      · rintro ⟨⟨u,v⟩, huv, he⟩
        obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨ha.mp hu,hb.mp hv⟩
        · exact Or.inr ⟨hb.mp hv,ha.mp hu⟩
  have hinj : Set.InjOn pair (↑(a ×ˢ b) : Set (Λ × Λ)) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (hAB ((ha.mp (Finset.mem_product.mp hxy).1).symm.trans
        (hb.mp (Finset.mem_product.mp huv).2))).elim
  rw [blockRate, ← Finset.sum_filter, hfiber, Finset.sum_image hinj,
    Finset.sum_product]

def qClass {Λ : Type*} [Fintype Λ] (π : Setoid Λ) (A : Quotient π) : Finset Λ :=
  classFinset π A.out

theorem qClass_mk {Λ : Type*} [Fintype Λ] (π : Setoid Λ) (x : Λ) :
    qClass π (Quotient.mk π x) = classFinset π x := by
  apply (classFinset_eq_iff π _ _).mpr
  exact Quotient.exact (Quotient.out_eq _)

theorem qClass_injective {Λ : Type*} [Fintype Λ] (π : Setoid Λ) :
    Function.Injective (qClass π) := by
  intro A B h
  have hab : π A.out B.out := (classFinset_eq_iff π _ _).mp h
  have hq : Quotient.mk π A.out = Quotient.mk π B.out := Quotient.sound hab
  exact (Quotient.out_eq A).symm.trans (hq.trans (Quotient.out_eq B))

theorem quotient_mk_eq_iff {Λ : Type*} (π : Setoid Λ) (A : Quotient π)
    (x : Λ) : Quotient.mk π x = A ↔ π A.out x := by
  constructor
  · intro h
    exact Quotient.exact ((Quotient.out_eq A).trans h.symm)
  · intro h
    exact (Quotient.sound h).symm.trans (Quotient.out_eq A)

open Classical in
theorem qClass_eq_filter {Λ : Type*} [Fintype Λ] (π : Setoid Λ)
    (A : Quotient π) :
    qClass π A = Finset.univ.filter (fun x => Quotient.mk π x = A) := by
  ext x
  simp only [qClass, mem_classFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (quotient_mk_eq_iff π A x).symm

open Classical in
theorem blockKeys_eq_univ {Λ : Type*} [Fintype Λ] (π : Setoid Λ)
    [Fintype (Quotient π)] :
    blockKeys π = (Finset.univ : Finset (Sym2 (Quotient π))).filter
      (fun k => ¬k.IsDiag) := by
  ext k
  simp only [blockKeys, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro hk
    constructor
    · induction k using Sym2.ind with
      | _ A B =>
        apply Finset.mem_image.mpr
        refine ⟨s(A.out,B.out), Finset.mem_univ _, ?_⟩
        simp only [Sym2.map_mk, Quotient.out_eq]
    · exact hk

open Classical in
theorem blocks_eq_image_qClass {Λ : Type*} [Fintype Λ] (π : Setoid Λ)
    [Fintype (Quotient π)] :
    blocks π = Finset.univ.image (qClass π) := by
  ext C
  simp only [blocks, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Quotient.mk π x, qClass_mk π x⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A.out, rfl⟩

theorem half_offDiag_eq_sym2 {α : Type*} [LinearOrder α]
    (s : Finset α) (G : Sym2 α → ℝ) :
    (1 / 2 : ℝ) * ∑ p ∈ s.offDiag, G s(p.1,p.2) =
      ∑ k ∈ s.sym2 with ¬k.IsDiag, G k := by
  classical
  let lo := s.offDiag.filter (fun p => p.1 < p.2)
  let hi := s.offDiag.filter (fun p => p.2 < p.1)
  have hunion : s.offDiag = lo ∪ hi := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨ha,hb,hab⟩
      rcases lt_or_gt_of_ne hab with h | h
      · exact Or.inl ⟨⟨ha,hb,hab⟩, h⟩
      · exact Or.inr ⟨⟨ha,hb,hab⟩, h⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  have hdisj : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
  have hswap : (∑ p ∈ hi, G s(p.1,p.2)) =
      ∑ p ∈ lo, G s(p.1,p.2) := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨a,b⟩
      simp only [lo, hi, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩
    · intro p hp q hq hpq
      exact Prod.swap_injective hpq
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      rcases p with ⟨a,b⟩
      simp only [lo, hi, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩
    · intro p hp
      exact congrArg G Sym2.eq_swap
  have hsym := Finset.sum_sym2_filter_not_isDiag s G
  rw [hunion, Finset.sum_union hdisj, hswap]
  rw [hsym]
  ring

open Classical in
theorem sum_offDiag_qClass {Λ : Type*} [Fintype Λ] (π : Setoid Λ)
    [Fintype (Quotient π)] (H : Finset Λ → Finset Λ → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Quotient π)).offDiag,
        H (qClass π p.1) (qClass π p.2) =
      ∑ p ∈ (blocks π).offDiag, H p.1 p.2 := by
  classical
  let s := (Finset.univ : Finset (Quotient π))
  have hmem (A : Quotient π) : qClass π A ∈ blocks π := by
    rw [blocks_eq_image_qClass]
    exact Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩
  refine Finset.sum_bij (fun p _ => (qClass π p.1, qClass π p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact Finset.mem_offDiag.mpr ⟨hmem p.1, hmem p.2,
      fun h => hne (qClass_injective π h)⟩
  · intro p hp q hq h
    have hpq : qClass π p.1 = qClass π q.1 ∧
        qClass π p.2 = qClass π q.2 := Prod.mk.inj h
    exact Prod.ext (qClass_injective π hpq.1) (qClass_injective π hpq.2)
  · intro p hp
    obtain ⟨A, _, hA⟩ := Finset.mem_image.mp
      ((blocks_eq_image_qClass π).symm ▸ (Finset.mem_offDiag.mp hp).1)
    obtain ⟨B, _, hB⟩ := Finset.mem_image.mp
      ((blocks_eq_image_qClass π).symm ▸ (Finset.mem_offDiag.mp hp).2.1)
    have hAB : A ≠ B := by
      intro h
      exact (Finset.mem_offDiag.mp hp).2.2 (hA.symm.trans (h ▸ hB))
    refine ⟨(A,B), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, hAB⟩, ?_⟩
    exact Prod.ext hA hB
  · intro p hp
    rfl

theorem blockGenerator_eq_offDiag {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Sym2 Λ → ℝ) (f : Finset (Finset Λ) → ℝ) (π : Setoid Λ) :
    ∑ k ∈ blockKeys π, blockRate J π k *
        (f (blocks (mergeBlocks π k)) - f (blocks π)) =
      (1 / 2 : ℝ) * ∑ p ∈ (blocks π).offDiag,
        (∑ a ∈ p.1, ∑ b ∈ p.2, J s(a,b)) *
          (f (insert (p.1 ∪ p.2) (((blocks π).erase p.1).erase p.2)) -
            f (blocks π)) := by
  classical
  let : DecidableRel π.r := Classical.decRel _
  let : Fintype (Quotient π) := Quotient.fintype π
  let : LinearOrder (Quotient π) := linearOrderOfSTO WellOrderingRel
  let G : Sym2 (Quotient π) → ℝ := fun k =>
    blockRate J π k * (f (blocks (mergeBlocks π k)) - f (blocks π))
  let H : Finset Λ → Finset Λ → ℝ := fun A B =>
    (∑ a ∈ A, ∑ b ∈ B, J s(a,b)) *
      (f (insert (A ∪ B) (((blocks π).erase A).erase B)) - f (blocks π))
  have hterm (A B : Quotient π) (hAB : A ≠ B) :
      G s(A,B) = H (qClass π A) (qClass π B) := by
    simp only [G, H, blockRate_eq_crossing J π A B hAB,
      ← qClass_eq_filter π A, ← qClass_eq_filter π B,
      mergeBlocks, Sym2.map_mk]
    exact congrArg (fun C => (∑ a ∈ qClass π A, ∑ b ∈ qClass π B, J s(a,b)) *
      (f C - f (blocks π)))
      (blocks_merge_distinct π A.out B.out)
  calc
    _ = ∑ k ∈ (Finset.univ : Finset (Quotient π)).sym2 with ¬k.IsDiag,
        G k := by
      rw [blockKeys_eq_univ π, Finset.sym2_univ]
    _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.univ : Finset (Quotient π)).offDiag,
        G s(p.1,p.2) := by
      convert (half_offDiag_eq_sym2
        (Finset.univ : Finset (Quotient π)) G).symm using 1
      · apply Finset.sum_congr
        · ext k
          simp only [Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_univ,
            implies_true, true_and]
        · intro k hk
          rfl
    _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.univ : Finset (Quotient π)).offDiag,
        H (qClass π p.1) (qClass π p.2) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      exact hterm p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    _ = _ := by
      rw [sum_offDiag_qClass π H]

theorem merge_diag {Λ : Type*} (π : Setoid Λ) (e : Sym2 Λ)
    (he : e.IsDiag) : merge π e = π := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain rfl := Sym2.mk_isDiag_iff.mp he
    exact le_antisymm ((merge_le_iff π π a a).mpr ⟨le_rfl, π.iseqv.refl a⟩)
      le_sup_left

theorem bond_sum_eq_all {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Sym2 Λ → ℝ) (f : Finset (Finset Λ) → ℝ) (π : Setoid Λ) :
    (∑ e : Bond Λ, J e.1 * (f (blocks (merge π e.1)) - f (blocks π))) =
      ∑ e : Sym2 Λ, J e * (f (blocks (merge π e)) - f (blocks π)) := by
  classical
  let g : Sym2 Λ → ℝ := fun e => J e * (f (blocks (merge π e)) - f (blocks π))
  have hdiag : (∑ e : {e : Sym2 Λ // ¬ (¬e.IsDiag)}, g e.1) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp [g, merge_diag π e.1 (not_not.mp e.2)]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun e : Sym2 Λ => ¬e.IsDiag) g
  rw [hdiag, add_zero] at hsplit
  exact hsplit

open Classical in
theorem opening_sum_eq_block_generator {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J : Sym2 Λ → ℝ) (f : Finset (Finset Λ) → ℝ) (ω : Bond Λ → Bool) :
    (∑ e : Bond Λ, J e.1 *
      (f (partition (force e true ω)) - f (partition ω))) =
      (1 / 2 : ℝ) * ∑ p ∈ (partition ω).offDiag,
        (∑ a ∈ p.1, ∑ b ∈ p.2, J s(a,b)) *
          (f (insert (p.1 ∪ p.2) (((partition ω).erase p.1).erase p.2)) -
            f (partition ω)) := by
  classical
  let π := components ω
  have hfirst : (∑ e : Bond Λ, J e.1 *
      (f (partition (force e true ω)) - f (partition ω))) =
      ∑ e : Sym2 Λ, J e * (f (blocks (merge π e)) - f (blocks π)) := by
    calc
      _ = ∑ e : Bond Λ, J e.1 *
          (f (blocks (merge π e.1)) - f (blocks π)) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [partition_eq_blocks (force e true ω), components_force,
          partition_eq_blocks ω]
      _ = _ := bond_sum_eq_all J f π
  have hsecond := (bondGenerator_block_sum J f π).trans
    (blockGenerator_eq_offDiag J f π)
  simpa only [π, partition_eq_blocks ω] using hfirst.trans hsecond

end Auxiliary27

end Z6
