module

public import Mathlib
public import Z6.Evolution.GeneratorAux

/-! Finite product weights: splitting along a set of coordinates, independence and marginals; cluster
sets restricted to a vertex set. -/

open Classical

@[expose] public section
noncomputable section
namespace Z6
namespace Auxiliary553

open PercLib.Probability.FiniteProfile

section Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_split (p : ι → Prop) [DecidablePred p] (q : ι → ℝ) (Φ : (ι → Bool) → ℝ) :
    ∑ ω, weight q ω * Φ ω =
      ∑ ω1 : {e // p e} → Bool, ∑ ω2 : {e // ¬ p e} → Bool,
        weight (fun e : {e // p e} => q e) ω1 * weight (fun e : {e // ¬ p e} => q e) ω2 *
          Φ ((Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ω1, ω2)) := by
  rw [← (Equiv.piEquivPiSubtypeProd p (fun _ : ι => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω1 _ => Finset.sum_congr rfl fun ω2 _ => ?_
  congr 1
  unfold weight
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  congr 1
  · refine Finset.prod_congr rfl fun x _ => ?_
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, x.2]
  · refine Finset.prod_congr rfl fun x _ => ?_
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, x.2]

omit [Fintype ι] [DecidableEq ι] in
theorem symm_apply_of_p (p : ι → Prop) [DecidablePred p] (ω1 : {e // p e} → Bool)
    (ω2 : {e // ¬ p e} → Bool) (e : ι) (h : p e) :
    (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ω1, ω2) e = ω1 ⟨e, h⟩ := by
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, h]

omit [Fintype ι] [DecidableEq ι] in
theorem symm_apply_of_not (p : ι → Prop) [DecidablePred p] (ω1 : {e // p e} → Bool)
    (ω2 : {e // ¬ p e} → Bool) (e : ι) (h : ¬ p e) :
    (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ω1, ω2) e = ω2 ⟨e, h⟩ := by
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, h]

theorem sum_weight' {κ : Type*} [Fintype κ] [DecidableEq κ] (q : κ → ℝ) :
    ∑ ω : κ → Bool, weight q ω = 1 := by
  convert sum_weight q

/-- Marginal: an observable depending only on the coordinates in `p` has expectation
depending only on the profile on `p`. -/
theorem sum_marginal (p : ι → Prop) [DecidablePred p] (q q' : ι → ℝ)
    (hq : ∀ e, p e → q e = q' e) (F : (ι → Bool) → ℝ)
    (hF : ∀ ω ω', (∀ e, p e → ω e = ω' e) → F ω = F ω') :
    ∑ ω, weight q ω * F ω = ∑ ω, weight q' ω * F ω := by
  have key : ∀ q : ι → ℝ, ∑ ω, weight q ω * F ω =
      ∑ ω1 : {e // p e} → Bool, weight (fun e : {e // p e} => q e) ω1 *
        F ((Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ω1, fun _ => false)) := by
    intro q
    rw [sum_split p q]
    refine Finset.sum_congr rfl fun ω1 _ => ?_
    have : ∀ ω2 : {e // ¬ p e} → Bool,
        F ((Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ω1, ω2)) =
        F ((Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ω1, fun _ => false)) := by
      intro ω2
      refine hF _ _ fun e he => ?_
      rw [symm_apply_of_p p _ _ e he, symm_apply_of_p p _ _ e he]
    simp only [this, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_weight', mul_one]
  rw [key q, key q']
  refine Finset.sum_congr rfl fun ω1 _ => ?_
  have : weight (fun e : {e // p e} => q e) ω1 = weight (fun e : {e // p e} => q' e) ω1 := by
    unfold weight
    exact Finset.prod_congr rfl fun e _ => by dsimp only; rw [hq e e.2]
  rw [this]

/-- Independence of observables depending on complementary coordinate sets. -/
theorem sum_indep (p : ι → Prop) [DecidablePred p] (q : ι → ℝ) (F G : (ι → Bool) → ℝ)
    (hF : ∀ ω ω', (∀ e, p e → ω e = ω' e) → F ω = F ω')
    (hG : ∀ ω ω', (∀ e, ¬ p e → ω e = ω' e) → G ω = G ω') :
    ∑ ω, weight q ω * (F ω * G ω) =
      (∑ ω, weight q ω * F ω) * (∑ ω, weight q ω * G ω) := by
  have hF' : ∀ ω1 ω2, F ((Equiv.piEquivPiSubtypeProd p (fun _ : ι => Bool)).symm (ω1, ω2)) = F ((Equiv.piEquivPiSubtypeProd p (fun _ : ι => Bool)).symm (ω1, fun _ => false)) := by
    intro ω1 ω2
    refine hF _ _ fun e he => ?_
    rw [symm_apply_of_p p _ _ e he, symm_apply_of_p p _ _ e he]
  have hG' : ∀ ω1 ω2, G ((Equiv.piEquivPiSubtypeProd p (fun _ : ι => Bool)).symm (ω1, ω2)) = G ((Equiv.piEquivPiSubtypeProd p (fun _ : ι => Bool)).symm (fun _ => false, ω2)) := by
    intro ω1 ω2
    refine hG _ _ fun e he => ?_
    rw [symm_apply_of_not p _ _ e he, symm_apply_of_not p _ _ e he]
  have hA : ∑ ω, weight q ω * F ω =
      ∑ ω1 : {e // p e} → Bool, weight (fun e : {e // p e} => q e) ω1 *
        F ((Equiv.piEquivPiSubtypeProd p (fun _ : ι => Bool)).symm (ω1, fun _ => false)) := by
    rw [sum_split p q]
    refine Finset.sum_congr rfl fun ω1 _ => ?_
    simp only [hF' ω1, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_weight', mul_one]
  have hB : ∑ ω, weight q ω * G ω =
      ∑ ω2 : {e // ¬ p e} → Bool, weight (fun e : {e // ¬ p e} => q e) ω2 *
        G ((Equiv.piEquivPiSubtypeProd p (fun _ : ι => Bool)).symm (fun _ => false, ω2)) := by
    rw [sum_split p q, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω2 _ => ?_
    calc _ = ∑ ω1 : {e // p e} → Bool, weight (fun e : {e // p e} => q e) ω1 *
          (weight (fun e : {e // ¬ p e} => q e) ω2 * G ((Equiv.piEquivPiSubtypeProd p (fun _ : ι => Bool)).symm (fun _ => false, ω2))) := by
          refine Finset.sum_congr rfl fun ω1 _ => ?_
          rw [hG' ω1 ω2]; ring
      _ = _ := by rw [← Finset.sum_mul, sum_weight', one_mul]
  rw [hA, hB, Finset.sum_mul_sum, sum_split p q]
  refine Finset.sum_congr rfl fun ω1 _ => Finset.sum_congr rfl fun ω2 _ => ?_
  rw [hF' ω1 ω2, hG' ω1 ω2]; ring

end Split

section Cluster

variable {Λ : Type*}

/-- Bonds of a configuration, nondiagonal pairs. -/
abbrev Bd (Λ : Type*) := {e : Sym2 Λ // ¬ e.IsDiag}

/-- Open adjacency inside `S`. -/
def rel (S : Finset Λ) (ω : Bd Λ → Bool) (a b : Λ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ h : ¬ (s(a, b)).IsDiag, ω ⟨s(a, b), h⟩ = true

/-- The cluster of `x` inside `S`. -/
def Kc [DecidableEq Λ] (S : Finset Λ) (ω : Bd Λ → Bool) (x : Λ) : Finset Λ :=
  S.filter fun y => x ∈ S ∧ Relation.ReflTransGen (rel S ω) x y

theorem rel_symm (S : Finset Λ) (ω : Bd Λ → Bool) {a b : Λ} (h : rel S ω a b) :
    rel S ω b a := by
  obtain ⟨ha, hb, hd, ho⟩ := h
  have hd' : ¬ (s(b, a)).IsDiag := by simpa only [Sym2.eq_swap] using hd
  refine ⟨hb, ha, hd', ?_⟩
  have he : (⟨s(b, a), hd'⟩ : Bd Λ) = ⟨s(a, b), hd⟩ := Subtype.ext Sym2.eq_swap
  simpa only [he] using ho

theorem rtg_mem (S : Finset Λ) (ω : Bd Λ → Bool) {x y : Λ} (hx : x ∈ S)
    (h : Relation.ReflTransGen (rel S ω) x y) : y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.2.1

theorem rtg_mono {r p : Λ → Λ → Prop} (h : ∀ a b, r a b → p a b) {x y : Λ}
    (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen p x y :=
  Relation.ReflTransGen.mono h _ _ hxy

theorem rtg_symm (S : Finset Λ) (ω : Bd Λ → Bool) {x y : Λ}
    (h : Relation.ReflTransGen (rel S ω) x y) : Relation.ReflTransGen (rel S ω) y x :=
  haveI : Std.Symm (rel S ω) := ⟨fun _ _ h => rel_symm S ω h⟩
  Std.Symm.symm (r := Relation.ReflTransGen (rel S ω)) _ _ h

variable [DecidableEq Λ]

theorem mem_Kc (S : Finset Λ) (ω : Bd Λ → Bool) (x y : Λ) :
    y ∈ Kc S ω x ↔ x ∈ S ∧ Relation.ReflTransGen (rel S ω) x y := by
  unfold Kc
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hx, h⟩; exact ⟨rtg_mem S ω hx h, hx, h⟩

theorem Kc_subset (S : Finset Λ) (ω : Bd Λ → Bool) (x : Λ) : Kc S ω x ⊆ S :=
  Finset.filter_subset _ _

theorem Kc_of_not_mem (S : Finset Λ) (ω : Bd Λ → Bool) {x : Λ} (hx : x ∉ S) :
    Kc S ω x = ∅ := by
  ext y; simp [mem_Kc, hx]

theorem mem_Kc_self (S : Finset Λ) (ω : Bd Λ → Bool) {x : Λ} (hx : x ∈ S) :
    x ∈ Kc S ω x := (mem_Kc S ω x x).2 ⟨hx, Relation.ReflTransGen.refl⟩

theorem Kc_eq_of_mem (S : Finset Λ) (ω : Bd Λ → Bool) {x y : Λ} (h : y ∈ Kc S ω x) :
    Kc S ω y = Kc S ω x := by
  obtain ⟨hx, hxy⟩ := (mem_Kc S ω x y).1 h
  have hy : y ∈ S := rtg_mem S ω hx hxy
  ext z
  rw [mem_Kc, mem_Kc]
  exact ⟨fun ⟨_, hz⟩ => ⟨hx, hxy.trans hz⟩, fun ⟨_, hz⟩ => ⟨hy, (rtg_symm S ω hxy).trans hz⟩⟩

theorem Kc_mono {S S' : Finset Λ} (h : S' ⊆ S) (ω : Bd Λ → Bool) (x : Λ) :
    Kc S' ω x ⊆ Kc S ω x := by
  intro y hy
  rw [mem_Kc] at hy ⊢
  refine ⟨h hy.1, rtg_mono (fun a b hab => ⟨h hab.1, h hab.2.1, hab.2.2⟩) hy.2⟩

/-- Closure of a cluster under open bonds inside `S`. -/
theorem Kc_closed (S : Finset Λ) (ω : Bd Λ → Bool) {x a b : Λ} (ha : a ∈ Kc S ω x) (hb : b ∈ S)
    (hd : ¬ (s(a, b)).IsDiag) (ho : ω ⟨s(a, b), hd⟩ = true) : b ∈ Kc S ω x := by
  obtain ⟨hx, hxa⟩ := (mem_Kc S ω x a).1 ha
  refine (mem_Kc S ω x b).2 ⟨hx, hxa.tail ⟨Kc_subset S ω x ha, hb, hd, ho⟩⟩

/-- A cluster depends only on the bonds touching it. -/
theorem Kc_dep (S : Finset Λ) (ω ω' : Bd Λ → Bool) (x : Λ)
    (h : ∀ e : Bd Λ, (∃ z ∈ e.1, z ∈ Kc S ω x) → ω e = ω' e) : Kc S ω' x = Kc S ω x := by
  by_cases hx : x ∈ S
  swap
  · rw [Kc_of_not_mem S ω hx, Kc_of_not_mem S ω' hx]
  have fwd : ∀ z, Relation.ReflTransGen (rel S ω) x z → Relation.ReflTransGen (rel S ω') x z := by
    intro z hz
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | tail hxb hbc ih =>
      rename_i b c
      refine ih.tail ?_
      obtain ⟨hb, hc, hd, ho⟩ := hbc
      refine ⟨hb, hc, hd, ?_⟩
      rw [← h ⟨s(b, c), hd⟩ ⟨b, Sym2.mem_mk_left _ _, (mem_Kc S ω x b).2 ⟨hx, hxb⟩⟩]
      exact ho
  have bwd : ∀ z, Relation.ReflTransGen (rel S ω') x z → Relation.ReflTransGen (rel S ω) x z := by
    intro z hz
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | tail hxb hbc ih =>
      rename_i b c
      refine ih.tail ?_
      obtain ⟨hb, hc, hd, ho⟩ := hbc
      refine ⟨hb, hc, hd, ?_⟩
      rw [h ⟨s(b, c), hd⟩ ⟨b, Sym2.mem_mk_left _ _, (mem_Kc S ω x b).2 ⟨hx, ih⟩⟩]
      exact ho
  ext z
  rw [mem_Kc, mem_Kc]
  exact ⟨fun ⟨_, hz⟩ => ⟨hx, bwd z hz⟩, fun ⟨_, hz⟩ => ⟨hx, fwd z hz⟩⟩

/-- Restricting to the complement of a closed set. -/
theorem Kc_restrict (S C : Finset Λ) (ω : Bd Λ → Bool) {v : Λ} (hv : v ∈ S) (hvC : v ∉ C)
    (hC : ∀ a ∈ C, ∀ b ∈ S, ∀ hd : ¬ (s(a, b)).IsDiag, ω ⟨s(a, b), hd⟩ = true → b ∈ C) :
    Kc (S \ C) ω v = Kc S ω v := by
  have hvS : v ∈ S \ C := Finset.mem_sdiff.2 ⟨hv, hvC⟩
  apply le_antisymm (Kc_mono Finset.sdiff_subset ω v)
  intro z hz
  obtain ⟨_, hz⟩ := (mem_Kc S ω v z).1 hz
  have key : ∀ z, Relation.ReflTransGen (rel S ω) v z →
      Relation.ReflTransGen (rel (S \ C) ω) v z ∧ z ∉ C := by
    intro z hz
    induction hz with
    | refl => exact ⟨Relation.ReflTransGen.refl, hvC⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, hc, hd, ho⟩ := hbc
      have hcC : c ∉ C := fun hcC => ih.2 (hC c hcC b hb (by simpa only [Sym2.eq_swap] using hd)
        (by
          have : (⟨s(c, b), by simpa only [Sym2.eq_swap] using hd⟩ : Bd Λ) = ⟨s(b, c), hd⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [this]; exact ho))
      exact ⟨ih.1.tail ⟨Finset.mem_sdiff.2 ⟨hb, ih.2⟩, Finset.mem_sdiff.2 ⟨hc, hcC⟩, hd, ho⟩, hcC⟩
  exact (mem_Kc _ ω v z).2 ⟨hvS, (key z hz).1⟩

/-- A cluster depends only on bonds inside `S`. -/
theorem Kc_depS (S : Finset Λ) (ω ω' : Bd Λ → Bool) (x : Λ)
    (h : ∀ e : Bd Λ, (∀ z ∈ e.1, z ∈ S) → ω e = ω' e) : Kc S ω x = Kc S ω' x := by
  have hr : rel S ω = rel S ω' := by
    funext a b
    apply propext
    constructor
    · rintro ⟨ha, hb, hd, ho⟩
      refine ⟨ha, hb, hd, ?_⟩
      rw [← h ⟨s(a, b), hd⟩ (by
        intro z hz; rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption)]
      exact ho
    · rintro ⟨ha, hb, hd, ho⟩
      refine ⟨ha, hb, hd, ?_⟩
      rw [h ⟨s(a, b), hd⟩ (by
        intro z hz; rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption)]
      exact ho
  unfold Kc
  rw [hr]

/-- If every open bond lies inside `S'`, clusters in `S` of points of `S'` are clusters in `S'`. -/
theorem Kc_support {S S' : Finset Λ} (hS : S' ⊆ S) (ω : Bd Λ → Bool)
    (hω : ∀ e : Bd Λ, ¬ (∀ z ∈ e.1, z ∈ S') → ω e = false) {x : Λ} (hx : x ∈ S') :
    Kc S ω x = Kc S' ω x := by
  apply le_antisymm
  · intro z hz
    obtain ⟨_, hz⟩ := (mem_Kc S ω x z).1 hz
    refine (mem_Kc S' ω x z).2 ⟨hx, ?_⟩
    refine rtg_mono (fun a b hab => ?_) hz
    obtain ⟨ha, hb, hd, ho⟩ := hab
    have : ∀ w ∈ (⟨s(a, b), hd⟩ : Bd Λ).1, w ∈ S' := by
      by_contra hcon
      have := hω ⟨s(a, b), hd⟩ hcon
      rw [this] at ho
      exact Bool.false_ne_true ho
    exact ⟨this a (Sym2.mem_mk_left _ _), this b (Sym2.mem_mk_right _ _), hd, ho⟩
  · exact Kc_mono hS ω x

end Cluster

section Blocks

variable {Λ : Type*} [DecidableEq Λ]

/-- Merge two blocks of a partition. -/
def mrg (π : Finset (Finset Λ)) (A B : Finset Λ) : Finset (Finset Λ) :=
  insert (A ∪ B) ((π.erase A).erase B)

/-- Blocks are determined by any of their points. -/
def Uniq (π : Finset (Finset Λ)) : Prop :=
  ∀ D ∈ π, ∀ D' ∈ π, ∀ x, x ∈ D → x ∈ D' → D = D'

/-- The block of `x` restricted to `S`, empty when `x ∉ S`. -/
def Kp (S : Finset Λ) (x : Λ) (π : Finset (Finset Λ)) : Finset Λ :=
  if x ∈ S then (π.filter fun B => x ∈ B).sup id else ∅

theorem Kp_eq {S : Finset Λ} {x : Λ} {π : Finset (Finset Λ)} (hU : Uniq π) {C : Finset Λ}
    (hC : C ∈ π) (hx : x ∈ C) (hxS : x ∈ S) : Kp S x π = C := by
  simp only [Kp, hxS, ↓reduceIte]
  have : π.filter (fun B => x ∈ B) = {C} := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hD, hxD⟩ => hU D hD C hC x hxD hx, fun h => h ▸ ⟨hC, hx⟩⟩
  rw [this, Finset.sup_singleton]
  rfl

theorem Uniq_mrg {π : Finset (Finset Λ)} (hU : Uniq π) {A B : Finset Λ} (hA : A ∈ π)
    (hB : B ∈ π) : Uniq (mrg π A B) := by
  intro D hD D' hD' x hx hx'
  unfold mrg at hD hD'
  simp only [Finset.mem_insert, Finset.mem_erase] at hD hD'
  rcases hD with rfl | ⟨hDB, hDA, hD⟩ <;> rcases hD' with rfl | ⟨hDB', hDA', hD'⟩
  · rfl
  · exfalso
    rcases Finset.mem_union.1 hx with h | h
    · exact hDA' (hU _ hD' _ hA x hx' h)
    · exact hDB' (hU _ hD' _ hB x hx' h)
  · exfalso
    rcases Finset.mem_union.1 hx' with h | h
    · exact hDA (hU _ hD _ hA x hx h)
    · exact hDB (hU _ hD _ hB x hx h)
  · exact hU D hD D' hD' x hx hx'

theorem Kp_mrg {S : Finset Λ} {π : Finset (Finset Λ)} (hU : Uniq π) {A B C : Finset Λ}
    (hA : A ∈ π) (hB : B ∈ π) (hC : C ∈ π) {x : Λ} (hx : x ∈ C) (hxS : x ∈ S) :
    Kp S x (mrg π A B) = if C = A ∨ C = B then A ∪ B else C := by
  have hU' := Uniq_mrg hU hA hB
  split_ifs with h
  · refine Kp_eq hU' (by simp [mrg]) ?_ hxS
    rcases h with rfl | rfl <;> simp [hx]
  · obtain ⟨h1, h2⟩ := not_or.1 h
    refine Kp_eq hU' ?_ hx hxS
    simp [mrg, h1, h2, hC]

theorem offDiag_eq_filter {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by
  ext p; simp [Finset.mem_offDiag, and_assoc]

theorem sum_offDiag_fst {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s)
    (h : α → ℝ) : ∑ p ∈ s.offDiag, (if p.1 = a then h p.2 else 0) = ∑ F ∈ s.erase a, h F := by
  rw [offDiag_eq_filter, Finset.sum_filter, Finset.sum_product,
    Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h' => absurd ha h')]
  rw [← Finset.filter_ne, Finset.sum_filter]
  simp

theorem sum_offDiag_snd {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s)
    (h : α → ℝ) : ∑ p ∈ s.offDiag, (if p.2 = a then h p.1 else 0) = ∑ F ∈ s.erase a, h F := by
  rw [offDiag_eq_filter, Finset.sum_filter, Finset.sum_product, Finset.sum_comm,
    Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h' => absurd ha h')]
  rw [← Finset.filter_ne', Finset.sum_filter]
  simp

theorem BA_f (S : Finset Λ) {π : Finset (Finset Λ)} (hU : Uniq π)
    (W : Finset Λ → Finset Λ → ℝ) (hW : ∀ A B, W A B = W B A) {u : Λ} (huS : u ∈ S)
    {a : Finset Λ} (ha : a ∈ π) (hua : u ∈ a) (f : Finset Λ → ℝ) :
    (1 / 2 : ℝ) * ∑ p ∈ π.offDiag, W p.1 p.2 *
        (f (Kp S u (mrg π p.1 p.2)) - f (Kp S u π)) =
      ∑ F ∈ π.erase a, W a F * (f (a ∪ F) - f a) := by
  have hK : Kp S u π = a := Kp_eq hU ha hua huS
  have hpt : ∀ p ∈ π.offDiag, W p.1 p.2 * (f (Kp S u (mrg π p.1 p.2)) - f (Kp S u π)) =
      (if p.1 = a then W a p.2 * (f (a ∪ p.2) - f a) else 0) +
      (if p.2 = a then W a p.1 * (f (a ∪ p.1) - f a) else 0) := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.1 hp
    rw [Kp_mrg hU h1 h2 ha hua huS, hK]
    by_cases e1 : p.1 = a
    · have e2 : p.2 ≠ a := fun h => h12 (e1.trans h.symm)
      simp [e1, e2, Ne.symm e2]
    · by_cases e2 : p.2 = a
      · simp [e1, e2, Ne.symm e1, hW, Finset.union_comm]
      · simp [e1, e2, Ne.symm e1, Ne.symm e2]
  have h1 := sum_offDiag_fst ha (fun y => W a y * (f (a ∪ y) - f a))
  have h2 := sum_offDiag_snd ha (fun y => W a y * (f (a ∪ y) - f a))
  beta_reduce at h1 h2
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, h1, h2]
  ring

/-- The two-root functional on partitions. -/
def Gf (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ) (π : Finset (Finset Λ)) : ℝ :=
  if Kp S u π ≠ Kp S v π then f (Kp S u π) * g (Kp S v π) else 0

theorem BA_D (S : Finset Λ) {π : Finset (Finset Λ)} (hU : Uniq π)
    (W : Finset Λ → Finset Λ → ℝ) (hW : ∀ A B, W A B = W B A) {u v : Λ} (huS : u ∈ S)
    (hvS : v ∈ S) {a c : Finset Λ} (ha : a ∈ π) (hc : c ∈ π) (hua : u ∈ a) (hvc : v ∈ c)
    (f g : Finset Λ → ℝ) :
    (1 / 2 : ℝ) * ∑ p ∈ π.offDiag, W p.1 p.2 *
        (Gf S u v f g (mrg π p.1 p.2) - Gf S u v f g π) =
      if a ≠ c then
        -(W a c * (f a * g c)) + ∑ F ∈ (π.erase a).erase c, W a F * ((f (a ∪ F) - f a) * g c) +
          ∑ F ∈ (π.erase c).erase a, W c F * (f a * (g (c ∪ F) - g c))
      else 0 := by
  have hKu : Kp S u π = a := Kp_eq hU ha hua huS
  have hKv : Kp S v π = c := Kp_eq hU hc hvc hvS
  by_cases hac : a = c
  · subst hac
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rw [Finset.sum_eq_zero, mul_zero]
    intro p hp
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.1 hp
    simp [Gf, Kp_mrg hU h1 h2 ha hua huS, Kp_mrg hU h1 h2 ha hvc hvS, hKu, hKv]
  simp only [ne_eq, hac, not_false_eq_true, ↓reduceIte]
  have hne1 : ∀ B, a ∪ B ≠ c := fun B h => hac (hU a ha c hc u hua
    (h ▸ Finset.mem_union_left _ hua))
  have hne2 : ∀ B, B ∪ a ≠ c := fun B => by rw [Finset.union_comm]; exact hne1 B
  have hne3 : ∀ B, c ∪ B ≠ a := fun B h => hac (hU a ha c hc v (h ▸ Finset.mem_union_left _ hvc) hvc)
  have hne4 : ∀ B, B ∪ c ≠ a := fun B => by rw [Finset.union_comm]; exact hne3 B
  have hpt : ∀ p ∈ π.offDiag, W p.1 p.2 *
        (Gf S u v f g (mrg π p.1 p.2) - Gf S u v f g π) =
      (if p.1 = a then W a p.2 * (if p.2 = c then -(f a * g c)
          else (f (a ∪ p.2) - f a) * g c) else 0) +
      (if p.2 = a then W a p.1 * (if p.1 = c then -(f a * g c)
          else (f (a ∪ p.1) - f a) * g c) else 0) +
      (if p.1 = c then W c p.2 * (if p.2 = a then 0
          else f a * (g (c ∪ p.2) - g c)) else 0) +
      (if p.2 = c then W c p.1 * (if p.1 = a then 0
          else f a * (g (c ∪ p.1) - g c)) else 0) := by
    rintro ⟨A, B⟩ hp
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.1 hp
    simp only at h1 h2 h12 ⊢
    simp only [Gf, Kp_mrg hU h1 h2 ha hua huS, Kp_mrg hU h1 h2 hc hvc hvS, hKu, hKv]
    clear hKu hKv hp
    by_cases hAa : A = a <;> by_cases hBa : B = a <;> by_cases hAc : A = c <;>
      by_cases hBc : B = c <;> simp [hAa, hBa, hAc, hBc, hW, hac, eq_comm (a := a) (b := A), eq_comm (a := a) (b := B),
        eq_comm (a := c) (b := A), eq_comm (a := c) (b := B), Ne.symm hac, hne1, hne2,
        fun B => Ne.symm (hne3 B), fun B => Ne.symm (hne4 B)] <;>
      (left; (try simp only [Finset.union_comm A a, Finset.union_comm A c]); ring)
  have e1 := sum_offDiag_fst ha (fun F => W a F * (if F = c then -(f a * g c)
    else (f (a ∪ F) - f a) * g c))
  have e2 := sum_offDiag_snd ha (fun F => W a F * (if F = c then -(f a * g c)
    else (f (a ∪ F) - f a) * g c))
  have e3 := sum_offDiag_fst hc (fun F => W c F * (if F = a then 0
    else f a * (g (c ∪ F) - g c)))
  have e4 := sum_offDiag_snd hc (fun F => W c F * (if F = a then 0
    else f a * (g (c ∪ F) - g c)))
  beta_reduce at e1 e2 e3 e4
  have hca : c ∈ π.erase a := Finset.mem_erase.2 ⟨Ne.symm hac, hc⟩
  have hac' : a ∈ π.erase c := Finset.mem_erase.2 ⟨hac, ha⟩
  have hX := Finset.add_sum_erase (π.erase a) (fun F => W a F * (if F = c then -(f a * g c)
    else (f (a ∪ F) - f a) * g c)) hca
  have hY := Finset.add_sum_erase (π.erase c) (fun F => W c F * (if F = a then 0
    else f a * (g (c ∪ F) - g c))) hac'
  have hX2 : ∑ F ∈ (π.erase a).erase c, W a F * (if F = c then -(f a * g c)
      else (f (a ∪ F) - f a) * g c) = ∑ F ∈ (π.erase a).erase c, W a F * ((f (a ∪ F) - f a) * g c) :=
    Finset.sum_congr rfl fun F hF => by simp only [(Finset.mem_erase.1 hF).1, ↓reduceIte]
  have hY2 : ∑ F ∈ (π.erase c).erase a, W c F * (if F = a then 0
      else f a * (g (c ∪ F) - g c)) = ∑ F ∈ (π.erase c).erase a, W c F * (f a * (g (c ∪ F) - g c)) :=
    Finset.sum_congr rfl fun F hF => by simp only [(Finset.mem_erase.1 hF).1, ↓reduceIte]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, e1, e2, e3, e4, ← hX, ← hY, hX2, hY2]
  simp only [↓reduceIte]
  ring

end Blocks

section Bridge

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Configuration restricted to bonds inside `S`. -/
def restr (S : Finset Λ) (ω : Bd Λ → Bool) : Bd Λ → Bool :=
  fun e => if ∀ z ∈ e.1, z ∈ S then ω e else false

/-- Block weights, summed over all bonds between two vertex sets. -/
def WH (H : Sym2 Λ → ℝ) (A B : Finset Λ) : ℝ := ∑ a ∈ A, ∑ b ∈ B, H s(a, b)

/-- The clusters of a configuration inside `S`. -/
def part (S : Finset Λ) (ω : Bd Λ → Bool) : Finset (Finset Λ) := S.image (Kc S ω)

/-- Rates restricted to bonds inside `S`. -/
def genJ (S : Finset Λ) (H : Sym2 Λ → ℝ) : Sym2 Λ → ℝ :=
  fun e => if ∀ z ∈ e, z ∈ S then H e else 0

theorem genJ_of (S : Finset Λ) (H : Sym2 Λ → ℝ) {e : Sym2 Λ} (he : ∀ z ∈ e, z ∈ S) :
    genJ S H e = H e := by
  unfold genJ; split_ifs; rfl

theorem genJ_of_not (S : Finset Λ) (H : Sym2 Λ → ℝ) {e : Sym2 Λ} (he : ¬ ∀ z ∈ e, z ∈ S) :
    genJ S H e = 0 := by
  unfold genJ; split_ifs; rfl

theorem edgeRel_restr (S : Finset Λ) (ω : Bd Λ → Bool) :
    Auxiliary27.edgeRel (restr S ω) = rel S ω := by
  funext a b
  apply propext
  constructor
  · rintro ⟨hd, ho⟩
    simp only [restr] at ho
    split_ifs at ho with h
    exact ⟨h a (Sym2.mem_mk_left _ _), h b (Sym2.mem_mk_right _ _), hd, ho⟩
  · rintro ⟨ha, hb, hd, ho⟩
    refine ⟨hd, ?_⟩
    simp only [restr]
    split_ifs with hh
    · exact ho
    · exact absurd (fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption) hh

theorem mem_class_restr (S : Finset Λ) (ω : Bd Λ → Bool) (x y : Λ) :
    y ∈ Auxiliary27.classFinset (Auxiliary27.components (restr S ω)) x ↔
      Relation.ReflTransGen (rel S ω) x y := by
  rw [Auxiliary27.mem_classFinset, Auxiliary27.components_iff, edgeRel_restr]

theorem Kc_eq_class (S : Finset Λ) (ω : Bd Λ → Bool) {x : Λ} (hx : x ∈ S) :
    Kc S ω x = Auxiliary27.classFinset (Auxiliary27.components (restr S ω)) x := by
  ext y
  rw [mem_Kc, mem_class_restr]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem mem_partition_iff (ω : Bd Λ → Bool) (D : Finset Λ) :
    D ∈ Auxiliary27.partition ω ↔ ∃ y, Auxiliary27.classFinset (Auxiliary27.components ω) y = D := by
  rw [Auxiliary27.partition_eq_blocks]
  simp only [Auxiliary27.blocks, Finset.mem_image, Finset.mem_univ, true_and]

theorem Uniq_partition (ω : Bd Λ → Bool) : Uniq (Auxiliary27.partition ω) := by
  intro D hD D' hD' x hx hx'
  obtain ⟨y, rfl⟩ := (mem_partition_iff ω D).1 hD
  obtain ⟨y', rfl⟩ := (mem_partition_iff ω D').1 hD'
  rw [Auxiliary27.mem_classFinset] at hx hx'
  exact (Auxiliary27.classFinset_eq_iff _ _ _).2
    ((Auxiliary27.components ω).iseqv.trans hx ((Auxiliary27.components ω).iseqv.symm hx'))

theorem class_mem_partition (ω : Bd Λ → Bool) (x : Λ) :
    Auxiliary27.classFinset (Auxiliary27.components ω) x ∈ Auxiliary27.partition ω :=
  (mem_partition_iff ω _).2 ⟨x, rfl⟩

theorem Kp_partition (S : Finset Λ) (ω : Bd Λ → Bool) (x : Λ) :
    Kp S x (Auxiliary27.partition (restr S ω)) = Kc S ω x := by
  by_cases hx : x ∈ S
  · rw [Kc_eq_class S ω hx]
    exact Kp_eq (Uniq_partition _) (class_mem_partition _ x)
      ((Auxiliary27.mem_classFinset _ _ _).2 ((Auxiliary27.components _).iseqv.refl x)) hx
  · rw [Kc_of_not_mem S ω hx]
    simp [Kp, hx]

theorem restr_force_of (S : Finset Λ) (ω : Bd Λ → Bool) (e : Bd Λ) (he : ∀ z ∈ e.1, z ∈ S) :
    restr S (force e true ω) = force e true (restr S ω) := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [restr, force]; exact he
  · simp [restr, force, h]

theorem restr_force_of_not (S : Finset Λ) (ω : Bd Λ → Bool) (e : Bd Λ)
    (he : ¬ ∀ z ∈ e.1, z ∈ S) : restr S (force e true ω) = restr S ω := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [restr, he]
  · simp [restr, force, h]

theorem gen_conv (S : Finset Λ) (H : Sym2 Λ → ℝ) (ω : Bd Λ → Bool)
    (Ψ : Finset (Finset Λ) → ℝ) :
    ∑ e : Bd Λ, H e.1 * (Ψ (Auxiliary27.partition (restr S (force e true ω))) -
        Ψ (Auxiliary27.partition (restr S ω))) =
      (1 / 2 : ℝ) * ∑ p ∈ (Auxiliary27.partition (restr S ω)).offDiag,
        WH (genJ S H) p.1 p.2 * (Ψ (mrg (Auxiliary27.partition (restr S ω)) p.1 p.2) -
          Ψ (Auxiliary27.partition (restr S ω))) := by
  have h1 : ∑ e : Bd Λ, H e.1 * (Ψ (Auxiliary27.partition (restr S (force e true ω))) -
        Ψ (Auxiliary27.partition (restr S ω))) =
      ∑ e : Bd Λ, genJ S H e.1 * (Ψ (Auxiliary27.partition (force e true (restr S ω))) -
        Ψ (Auxiliary27.partition (restr S ω))) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : ∀ z ∈ e.1, z ∈ S
    · rw [restr_force_of S ω e he, genJ_of S H he]
    · rw [restr_force_of_not S ω e he, genJ_of_not S H he]
      simp
  rw [h1]
  exact Auxiliary27.opening_sum_eq_block_generator (genJ S H) Ψ (restr S ω)

omit [Fintype Λ] [DecidableEq Λ] in
theorem WH_comm (J : Sym2 Λ → ℝ) (A B : Finset Λ) : WH J A B = WH J B A := by
  unfold WH
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Sym2.eq_swap]

theorem Kc_mem_partition (S : Finset Λ) (ω : Bd Λ → Bool) {x : Λ} (hx : x ∈ S) :
    Kc S ω x ∈ Auxiliary27.partition (restr S ω) := by
  rw [Kc_eq_class S ω hx]; exact class_mem_partition _ x

theorem part_subset (S : Finset Λ) (ω : Bd Λ → Bool) :
    part S ω ⊆ Auxiliary27.partition (restr S ω) := by
  intro F hF
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hF
  exact Kc_mem_partition S ω hy

theorem outside_of_not_part (S : Finset Λ) (ω : Bd Λ → Bool) {F : Finset Λ}
    (hF : F ∈ Auxiliary27.partition (restr S ω)) (hnp : F ∉ part S ω) : ∀ y ∈ F, y ∉ S := by
  obtain ⟨y0, rfl⟩ := (mem_partition_iff _ F).1 hF
  have hy0 : y0 ∉ S := by
    intro hy0
    exact hnp (Finset.mem_image.2 ⟨y0, hy0, Kc_eq_class S ω hy0⟩)
  intro y hy hyS
  rw [mem_class_restr] at hy
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, hc, _⟩
  · exact hy0 hyS
  · exact hy0 hc.1

theorem WH_genJ_zero (S : Finset Λ) (H : Sym2 Λ → ℝ) (ω : Bd Λ → Bool) {F : Finset Λ}
    (hF : F ∈ Auxiliary27.partition (restr S ω)) (hnp : F ∉ part S ω) (A : Finset Λ) :
    WH (genJ S H) A F = 0 := by
  unfold WH
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
  exact genJ_of_not S H (fun h => outside_of_not_part S ω hF hnp b hb (h b (Sym2.mem_mk_right _ _)))

theorem WH_genJ_eq (S : Finset Λ) (H : Sym2 Λ → ℝ) {A B : Finset Λ} (hA : A ⊆ S) (hB : B ⊆ S) :
    WH (genJ S H) A B = WH H A B := by
  unfold WH
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  refine genJ_of S H (fun z hz => ?_)
  rcases Sym2.mem_iff.1 hz with rfl | rfl
  · exact hA ha
  · exact hB hb

omit [Fintype Λ] in
omit [Fintype Λ] in
theorem part_subset_S (S : Finset Λ) (ω : Bd Λ → Bool) {F : Finset Λ} (hF : F ∈ part S ω) :
    F ⊆ S := by
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hF
  exact Kc_subset S ω y

theorem sum_erase_part (S : Finset Λ) (ω : Bd Λ → Bool) (h : Finset Λ → ℝ) (a : Finset Λ)
    (hz : ∀ F ∈ Auxiliary27.partition (restr S ω), F ∉ part S ω → h F = 0) :
    ∑ F ∈ (Auxiliary27.partition (restr S ω)).erase a, h F = ∑ F ∈ (part S ω).erase a, h F := by
  symm
  refine Finset.sum_subset (Finset.erase_subset_erase a (part_subset S ω)) fun F hF hn => ?_
  obtain ⟨hFa, hFπ⟩ := Finset.mem_erase.1 hF
  exact hz F hFπ fun hp => hn (Finset.mem_erase.2 ⟨hFa, hp⟩)

theorem sum_erase_erase_part (S : Finset Λ) (ω : Bd Λ → Bool) (h : Finset Λ → ℝ)
    (a c : Finset Λ)
    (hz : ∀ F ∈ Auxiliary27.partition (restr S ω), F ∉ part S ω → h F = 0) :
    ∑ F ∈ ((Auxiliary27.partition (restr S ω)).erase a).erase c, h F =
      ∑ F ∈ ((part S ω).erase a).erase c, h F := by
  symm
  refine Finset.sum_subset (Finset.erase_subset_erase c (Finset.erase_subset_erase a
    (part_subset S ω))) fun F hF hn => ?_
  obtain ⟨hFc, hF'⟩ := Finset.mem_erase.1 hF
  obtain ⟨hFa, hFπ⟩ := Finset.mem_erase.1 hF'
  exact hz F hFπ fun hp => hn (Finset.mem_erase.2 ⟨hFc, Finset.mem_erase.2 ⟨hFa, hp⟩⟩)

theorem genF (S : Finset Λ) (H : Sym2 Λ → ℝ) (ω : Bd Λ → Bool) (f : Finset Λ → ℝ) {u : Λ}
    (hu : u ∈ S) :
    ∑ e : Bd Λ, H e.1 * (f (Kc S (force e true ω) u) - f (Kc S ω u)) =
      ∑ F ∈ (part S ω).erase (Kc S ω u),
        WH H (Kc S ω u) F * (f (Kc S ω u ∪ F) - f (Kc S ω u)) := by
  have h1 := gen_conv S H ω (fun π => f (Kp S u π))
  have h2 := BA_f S (Uniq_partition (restr S ω)) (WH (genJ S H))
    (fun A B => WH_comm _ A B) hu (Kc_mem_partition S ω hu) (mem_Kc_self S ω hu) f
  simp only [Kp_partition] at h1 h2
  rw [h1, h2]
  have ha : Kc S ω u ⊆ S := Kc_subset S ω u
  rw [sum_erase_part S ω _ _ (fun F hF hn => by
    rw [WH_genJ_zero S H ω hF hn, zero_mul])]
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [WH_genJ_eq S H ha (part_subset_S S ω (Finset.mem_erase.1 hF).2)]

/-- The distinct-cluster functional on configurations. -/
def Gc (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ) (ω : Bd Λ → Bool) : ℝ :=
  if Kc S ω u ≠ Kc S ω v then f (Kc S ω u) * g (Kc S ω v) else 0

theorem genD (S : Finset Λ) (H : Sym2 Λ → ℝ) (ω : Bd Λ → Bool) (f g : Finset Λ → ℝ)
    {u v : Λ} (hu : u ∈ S) (hv : v ∈ S) :
    ∑ e : Bd Λ, H e.1 * (Gc S u v f g (force e true ω) - Gc S u v f g ω) =
      if Kc S ω u ≠ Kc S ω v then
        -(WH H (Kc S ω u) (Kc S ω v) * (f (Kc S ω u) * g (Kc S ω v))) +
          ∑ F ∈ ((part S ω).erase (Kc S ω u)).erase (Kc S ω v),
            WH H (Kc S ω u) F * ((f (Kc S ω u ∪ F) - f (Kc S ω u)) * g (Kc S ω v)) +
          ∑ F ∈ ((part S ω).erase (Kc S ω v)).erase (Kc S ω u),
            WH H (Kc S ω v) F * (f (Kc S ω u) * (g (Kc S ω v ∪ F) - g (Kc S ω v)))
      else 0 := by
  have hG : ∀ ω' : Bd Λ → Bool, Gf S u v f g (Auxiliary27.partition (restr S ω')) = Gc S u v f g ω' := by
    intro ω'; simp [Gf, Gc, Kp_partition]
  have h1 := gen_conv S H ω (Gf S u v f g)
  have h2 := BA_D S (Uniq_partition (restr S ω)) (WH (genJ S H))
    (fun A B => WH_comm _ A B) hu hv (Kc_mem_partition S ω hu) (Kc_mem_partition S ω hv)
    (mem_Kc_self S ω hu) (mem_Kc_self S ω hv) f g
  simp only [hG] at h1 h2
  rw [h1, h2]
  by_cases hne : Kc S ω u ≠ Kc S ω v
  · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    have ha : Kc S ω u ⊆ S := Kc_subset S ω u
    have hc : Kc S ω v ⊆ S := Kc_subset S ω v
    rw [sum_erase_erase_part S ω (fun F => WH (genJ S H) (Kc S ω u) F *
        ((f (Kc S ω u ∪ F) - f (Kc S ω u)) * g (Kc S ω v))) (Kc S ω u) (Kc S ω v)
        (fun F hF hn => by rw [WH_genJ_zero S H ω hF hn, zero_mul]),
      sum_erase_erase_part S ω (fun F => WH (genJ S H) (Kc S ω v) F *
        (f (Kc S ω u) * (g (Kc S ω v ∪ F) - g (Kc S ω v)))) (Kc S ω v) (Kc S ω u)
        (fun F hF hn => by rw [WH_genJ_zero S H ω hF hn, zero_mul]),
      WH_genJ_eq S H ha hc]
    have e1 : ∑ F ∈ ((part S ω).erase (Kc S ω u)).erase (Kc S ω v),
        WH (genJ S H) (Kc S ω u) F * ((f (Kc S ω u ∪ F) - f (Kc S ω u)) * g (Kc S ω v)) =
        ∑ F ∈ ((part S ω).erase (Kc S ω u)).erase (Kc S ω v),
        WH H (Kc S ω u) F * ((f (Kc S ω u ∪ F) - f (Kc S ω u)) * g (Kc S ω v)) :=
      Finset.sum_congr rfl fun F hF => by
        rw [WH_genJ_eq S H ha (part_subset_S S ω (Finset.mem_erase.1 (Finset.mem_erase.1 hF).2).2)]
    have e2 : ∑ F ∈ ((part S ω).erase (Kc S ω v)).erase (Kc S ω u),
        WH (genJ S H) (Kc S ω v) F * (f (Kc S ω u) * (g (Kc S ω v ∪ F) - g (Kc S ω v))) =
        ∑ F ∈ ((part S ω).erase (Kc S ω v)).erase (Kc S ω u),
        WH H (Kc S ω v) F * (f (Kc S ω u) * (g (Kc S ω v ∪ F) - g (Kc S ω v))) :=
      Finset.sum_congr rfl fun F hF => by
        rw [WH_genJ_eq S H hc (part_subset_S S ω (Finset.mem_erase.1 (Finset.mem_erase.1 hF).2).2)]
    rw [e1, e2]
  · simp only [ne_eq, not_not] at hne
    simp [hne]

end Bridge

end Auxiliary553
end Z6
