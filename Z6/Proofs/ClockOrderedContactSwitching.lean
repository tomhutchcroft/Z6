module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockOrderedContactSwitchingAux

/-!
# Ordered contact switching

The ordered chain bijection and product-measure comparison for selected contacts.
-/

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary652
open SimpleGraph TreeWitnesses Auxiliary107

private abbrev selected {j : ℕ} (r : Fin j ↪ Bond) : Finset Bond := Finset.univ.map r

private theorem mem_selected {j : ℕ} {r : Fin j ↪ Bond} {e : Bond} :
    e ∈ selected r ↔ ∃ i, r i = e := by simp

private theorem selected_mem {j : ℕ} (r : Fin j ↪ Bond) (i : Fin j) :
    r i ∈ selected r := mem_selected.mpr ⟨i, rfl⟩

private def Chain {j : ℕ} (r : Fin j ↪ Bond) (x y : Site) (ω : Config)
    (A : Fin (j + 1) → Set Site) : Prop :=
  Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
  x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
  ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)

private def Ordered {j : ℕ} (r : Fin j ↪ Bond) (x y : Site) (ω : Config) : Prop :=
  y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
  ∃ p : (openGraph ω).Walk x y, p.IsPath ∧ StrictMono (fun i => p.edges.idxOf (r i).val)

private theorem reach_iff {ω : Config} {a b : Site} :
    (openGraph ω).Reachable a b ↔ b ∈ cluster ω a :=
  reachable_iff_reflTransGen a b

private theorem adj_contact {ω : Config} {a b : Site} (h : a ≠ b) :
    (openGraph ω).Adj a b ↔ ω (contact a b) = true := by
  change (∃ hh : a ≠ b, ω ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hh⟩ = true) ↔ _
  simp [contact, h]

private theorem contact_of_val {e : Bond} {a b : Site} (h : e.val = s(a, b)) :
    e = contact a b := by
  have hn : a ≠ b := Sym2.mk_isDiag_iff.not.mp (h ▸ e.property)
  exact Subtype.ext (h.trans (contact_val hn).symm)

private theorem cluster_at {ω : Config} {S : Set Site} (hS : S ∈ clusters ω)
    {a : Site} (ha : a ∈ S) : cluster ω a = S := by
  obtain ⟨w, rfl⟩ := hS
  exact cluster_eq_of_mem ha

private theorem Chain.index {j : ℕ} {r : Fin j ↪ Bond} {x y : Site} {ω : Config}
    {A : Fin (j + 1) → Set Site} (h : Chain r x y ω A)
    {z : Site} {i k : Fin (j + 1)} (hi : z ∈ A i) (hk : z ∈ A k) : i = k :=
  h.1 ((cluster_at (h.2.1 i) hi).symm.trans (cluster_at (h.2.1 k) hk))

private theorem Chain.prefix {j : ℕ} {r : Fin j ↪ Bond} {x y : Site} {η ω : Config}
    {A : Fin (j + 1) → Set Site} (h : Chain r x y η A) (hle : η ≤ ω)
    (k : Fin (j + 1)) (ho : ∀ i : Fin j, i.val < k.val → ω (r i) = true) :
    A k ⊆ cluster ω x := by
  induction k using Fin.induction with
  | zero =>
      rw [← cluster_at (h.2.1 0) h.2.2.1]
      exact cluster_mono hle _
  | succ i ih =>
      obtain ⟨a, ha, b, hb, he⟩ := h.2.2.2.2 i
      have hn : a ≠ b := Sym2.mk_isDiag_iff.not.mp (he ▸ (r i).property)
      have hab : (openGraph ω).Adj a b :=
        (adj_contact hn).2 (contact_of_val he ▸ ho i (by simp))
      have hxa := ih (fun l hl => ho l (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)) ha
      have hxb := (reach_iff.2 hxa).trans hab.reachable
      rw [← cluster_at (h.2.1 i.succ) hb]
      exact fun z hz => reach_iff.1 (hxb.trans (reach_iff.2 (cluster_mono hle _ hz)))

private theorem Chain.bound {j : ℕ} {r : Fin j ↪ Bond} {x y : Site} {η ω : Config}
    {A : Fin (j + 1) → Set Site} (h : Chain r x y η A)
    (k : Fin (j + 1)) (hagree : ∀ e ∉ selected r, ω e = true → η e = true)
    (hcut : ∀ i : Fin j, i.val = k.val → ω (r i) = false)
    {z : Site} (hz : z ∈ cluster ω x) :
    ∃ i : Fin (j + 1), i.val ≤ k.val ∧ z ∈ A i := by
  induction hz with
  | refl => exact ⟨0, Nat.zero_le _, h.2.2.1⟩
  | @tail a b _ hab ih =>
      obtain ⟨i, hik, ha⟩ := ih
      change (openGraph ω).Adj a b at hab
      have hopen := (adj_contact hab.1).1 hab
      by_cases he : contact a b ∈ selected r
      · obtain ⟨l, hl⟩ := mem_selected.1 he
        obtain ⟨u, hu, v, hv, huv⟩ := h.2.2.2.2 l
        have hne : l.val ≠ k.val := by
          intro hlk
          rw [← hl, hcut l hlk] at hopen
          contradiction
        have hab' : s(u, v) = s(a, b) := huv.symm.trans (congrArg Subtype.val hl |>.trans (contact_val hab.1))
        rcases Sym2.eq_iff.1 hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hi := congrArg Fin.val (h.index ha hu)
          exact ⟨l.succ, by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega, hv⟩
        · have hi := congrArg Fin.val (h.index ha hv)
          exact ⟨l.castSucc, by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega, hu⟩
      · have hab' := (adj_contact hab.1).2 (hagree _ he hopen)
        refine ⟨i, hik, ?_⟩
        rw [← cluster_at (h.2.1 i) ha]
        exact reach_iff.1 hab'.reachable

private theorem Chain.open_ordered {j : ℕ} {r : Fin j ↪ Bond} {x y : Site} {η : Config}
    {A : Fin (j + 1) → Set Site} (h : Chain r x y η A) :
    Ordered r x y (setBonds (selected r) true η) ∧
    cluster (setBonds (selected r) true η) x = ⋃ i, A i := by
  classical
  let ω := setBonds (selected r) true η
  have hl : η ≤ ω := fun e => by by_cases he : e ∈ selected r <;> simp [ω, setBonds, he]
  have ho (i : Fin j) : ω (r i) = true := by simp [ω, setBonds]
  have huv := h.prefix hl (Fin.last j) (fun i _ => ho i) h.2.2.2.1
  have hpiv (i : Fin j) : r i ∈ pivotalBonds ω x y := by
    refine ⟨ho i, huv, ?_⟩
    intro hy
    obtain ⟨k, hk, hky⟩ := h.bound i.castSucc (ω := Function.update ω (r i) false)
      (fun e he heno => by
        have hne : e ≠ r i := fun hh => he (hh ▸ selected_mem r i)
        simpa [Function.update_of_ne hne, ω, setBonds, he] using heno)
      (fun l hli => by
        have : l = i := Fin.ext hli
        simp [this]) hy
    have hlast := congrArg Fin.val (h.index hky h.2.2.2.1)
    simp only [Fin.val_last, Fin.val_castSucc] at hlast hk
    omega
  obtain ⟨p, hp⟩ := (reach_iff.2 huv).exists_isPath
  refine ⟨⟨huv, hpiv, p, hp, ?_⟩, Set.Subset.antisymm ?_ ?_⟩
  · intro i k hik
    have hne : (r i).val ≠ (r k).val := fun he =>
      (ne_of_lt hik) (r.injective (Subtype.ext he))
    have hidx : p.edges.idxOf (r i).val ≠ p.edges.idxOf (r k).val :=
      fun he => hne ((List.idxOf_inj (Auxiliary21.mem_edges p (hpiv i))).1 he)
    by_contra! hlt
    have hrev : p.edges.idxOf (r k).val < p.edges.idxOf (r i).val := lt_of_le_of_ne hlt hidx.symm
    obtain ⟨a, ha, b, _, he⟩ := h.2.2.2.2 i
    let ξ := Function.update ω (r k) false
    have hl' : η ≤ ξ := by
      intro e
      by_cases ee : e = r k
      · subst e
        obtain ⟨u, hu, v, hv, huv⟩ := h.2.2.2.2 k
        have hn : u ≠ v := Sym2.mk_isDiag_iff.not.mp (huv ▸ (r k).property)
        have hc : η (r k) = false := by
          apply Bool.eq_false_iff.2
          intro htrue
          have hm := reach_iff.1 (((adj_contact hn).2 (contact_of_val huv ▸ htrue)).reachable)
          rw [cluster_at (h.2.1 _) hu] at hm
          have hh := congrArg Fin.val (h.index hm hv)
          simp at hh
        simp [ξ, hc]
      · simpa [ξ, Function.update_of_ne ee] using hl e
    have har := h.prefix hl' i.castSucc (fun l hl =>
      (Function.update_of_ne (fun hh => by
        have hval := congrArg Fin.val (r.injective hh)
        change i.val < k.val at hik
        simp only [Fin.val_castSucc] at hl
        omega) _ _).trans (ho l)) ha
    exact (Auxiliary21.key ω (r k) p hp.isTrail.edges_nodup (Reachable.refl x) (Auxiliary21.not_reach (hpiv k))).2
      _ (Auxiliary21.mem_edges p (hpiv i)) hne |>.2 hrev a (he ▸ Sym2.mem_mk_left a b) (reach_iff.2 har)
  · intro z hz
    obtain ⟨i, _, hi⟩ := h.bound (Fin.last j)
      (fun e he heno => by simpa [ω, setBonds, he] using heno)
      (fun i hi => by simp only [Fin.val_last] at hi; exact (i.isLt.ne hi).elim) hz
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    exact h.prefix hl i (fun l _ => ho l) hi

private noncomputable abbrev pairBond (p : Site × Site) : Bond := contact p.1 p.2

private noncomputable def pathContacts {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) : List (Site × Site) :=
  p.darts.filterMap fun d => if pairBond d.toProd ∈ R then some d.toProd else none

private theorem pathContacts_cons {ω : Config} (R : Finset Bond) {a b v : Site}
    (hab : (openGraph ω).Adj a b) (p : (openGraph ω).Walk b v) :
    pathContacts R (.cons hab p) =
      if contact a b ∈ R then (a, b) :: pathContacts R p else pathContacts R p := by
  by_cases h : contact a b ∈ R <;> simp [pathContacts, pairBond, h]

private theorem pathContacts_support {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) :
    ∀ z ∈ (pathContacts R p).map Prod.snd, z ∈ p.support := by
  induction p with
  | nil => simp [pathContacts]
  | @cons a b v hab p ih =>
      rw [pathContacts_cons, Walk.support_cons]
      split_ifs with he
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_of_mem _ p.start_mem_support
        · exact List.mem_cons_of_mem _ (ih z hz)
      · exact fun z hz => List.mem_cons_of_mem _ (ih z hz)

private theorem pathContacts_mem {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) (e : Bond) :
    e ∈ (pathContacts R p).map pairBond ↔ e ∈ R ∧ e.1 ∈ p.edges := by
  induction p with
  | nil => simp [pathContacts]
  | @cons a b v hab p ih =>
      rw [pathContacts_cons, Walk.edges_cons, List.mem_cons]
      have heq : e.1 = s(a,b) ↔ e = contact a b := by
        rw [← contact_val hab.1, Subtype.val_inj]
      rw [heq]
      split_ifs with hR
      · simp only [List.map_cons, List.mem_cons, ih, pairBond]
        constructor
        · rintro (rfl | ⟨he, hh⟩)
          · exact ⟨hR, Or.inl rfl⟩
          · exact ⟨he, Or.inr hh⟩
        · rintro ⟨he, rfl | hh⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨he, hh⟩
      · rw [ih]
        constructor
        · exact fun ⟨he, hh⟩ => ⟨he, Or.inr hh⟩
        · rintro ⟨he, rfl | hh⟩
          · exact (hR he).elim
          · exact ⟨he, hh⟩

private theorem pathContacts_nodup {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) (hp : p.edges.Nodup) :
    ((pathContacts R p).map pairBond).Nodup := by
  induction p with
  | nil => simp [pathContacts]
  | @cons a b v hab p ih =>
      rw [Walk.edges_cons, List.nodup_cons] at hp
      rw [pathContacts_cons]
      split_ifs
      · refine List.nodup_cons.2 ⟨fun he => hp.1 ?_, ih hp.2⟩
        simpa only [contact_val hab.1] using ((pathContacts_mem R p (contact a b)).1 he).2
      · exact ih hp.2

private def listLinks (η : Config) (u v : Site) (l : List (Site × Site)) : Prop :=
  ((u, u) :: l ++ [(v, v)]).IsChain (fun a b => b.1 ∈ cluster η a.2)

private theorem listLinks_nil {η : Config} {u v : Site} :
    listLinks η u v [] ↔ v ∈ cluster η u := by
  simp [listLinks, List.isChain_cons_cons]

private theorem listLinks_cons {η : Config} {u v : Site} {ab : Site × Site}
    {l : List (Site × Site)} :
    listLinks η u v (ab :: l) ↔ ab.1 ∈ cluster η u ∧ listLinks η ab.2 v l := by
  cases l <;> simp [listLinks, List.isChain_cons_cons]

private theorem pathContacts_chain {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) (hp : p.edges.Nodup)
    (hP : ∀ e ∈ R, e.1 ∈ p.edges → v ∉ cluster (Function.update ω e false) u) :
    let η := setBonds R false ω
    let l := pathContacts R p
    listLinks η u v l ∧ (cluster η u :: l.map (cluster η ∘ Prod.snd)).Nodup := by
  dsimp only
  let η := setBonds R false ω
  induction p with
  | nil => simp [pathContacts, listLinks_nil, mem_cluster_self]
  | @cons a b v hab p ih =>
      simp only [Walk.edges_cons, List.nodup_cons] at hp
      have htail : ∀ e ∈ R, e.1 ∈ p.edges → v ∉ cluster (Function.update ω e false) b := by
        intro e he hed hv
        have hne : contact a b ≠ e := fun h => hp.1 (by rwa [← contact_val hab.1, h])
        have hop := (adj_contact hab.1).1 hab
        have hadj : (openGraph (Function.update ω e false)).Adj a b :=
          (adj_contact hab.1).2 ((Function.update_of_ne hne _ _).trans hop)
        exact hP e he (by simp [Walk.edges_cons, hed])
          (reach_iff.1 (hadj.reachable.trans (reach_iff.2 hv)))
      obtain ⟨hlinks, hd⟩ := ih hp.2 htail
      rw [pathContacts_cons]
      by_cases hR : contact a b ∈ R
      · rw [ite_eq_left hR]
        refine ⟨listLinks_cons.2 ⟨mem_cluster_self η a, hlinks⟩, List.nodup_cons.2 ⟨?_, hd⟩⟩
        intro hmem
        have hx : ∃ z ∈ p.support, cluster η a = cluster η z := by
          change cluster η a ∈ cluster η b :: (pathContacts R p).map (cluster η ∘ Prod.snd) at hmem
          rcases List.mem_cons.1 hmem with h | h
          · exact ⟨b, p.start_mem_support, h⟩
          · obtain ⟨ab, hab', hab''⟩ := List.mem_map.1 h
            exact ⟨ab.2, pathContacts_support R p _ (List.mem_map_of_mem hab'), hab''.symm⟩
        obtain ⟨z, hz, heq⟩ := hx
        have haz : z ∈ cluster η a := heq ▸ mem_cluster_self η z
        have hle : η ≤ Function.update ω (contact a b) false := by
          intro e
          by_cases he : e ∈ R
          · simp [η, setBonds, he]
          · have hne : e ≠ contact a b := fun h => he (h ▸ hR)
            simp [η, setBonds, he, Function.update_of_ne hne]
        have hzv := Auxiliary21.walk_avoid ω (contact a b) (p.dropUntil z hz) (fun h =>
          hp.1 (by simpa only [contact_val hab.1] using p.edges_dropUntil_subset_edges hz h))
        exact hP _ hR (by simp [contact_val hab.1, Walk.edges_cons])
          (reach_iff.1 ((reach_iff.2 (cluster_mono hle _ haz)).trans hzv))
      · rw [ite_eq_right hR]
        have hop := (adj_contact hab.1).1 hab
        have hab' : (openGraph η).Adj a b := (adj_contact hab.1).2
          (by simpa only [η, setBonds, hR, ite_false] using hop)
        have hcl : cluster (setBonds R false ω) b = cluster (setBonds R false ω) a :=
          cluster_eq_of_mem (reach_iff.1 hab'.reachable)
        refine ⟨?_, by rwa [← hcl]⟩
        cases hl : pathContacts R p with
        | nil => simpa only [hl, listLinks_nil, hcl] using hlinks
        | cons ab l =>
          rw [hl, listLinks_cons] at hlinks
          exact listLinks_cons.2 ⟨by simpa only [hcl] using hlinks.1, hlinks.2⟩

private theorem pathContacts_sublist {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) :
    List.Sublist ((pathContacts R p).map (fun ab => (pairBond ab).val)) p.edges := by
  induction p with
  | nil => exact List.Sublist.refl []
  | @cons a b v hab p ih =>
      rw [pathContacts_cons, Walk.edges_cons]
      split_ifs
      · simp only [List.map_cons, pairBond, contact_val hab.1]
        exact ih.cons_cons _
      · exact ih.cons _

private theorem pathContacts_ne {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) :
    ∀ ab ∈ pathContacts R p, ab.1 ≠ ab.2 := by
  induction p with
  | nil => simp [pathContacts]
  | @cons a b v hab p ih =>
      rw [pathContacts_cons]
      split_ifs
      · intro ab hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hab.1
        · exact ih ab hm
      · exact ih

private theorem listLinks_chain {η : Config} {u v : Site} {l : List (Site × Site)}
    {j : ℕ} {r : Fin j ↪ Bond}
    (h : listLinks η u v l) (hd : (cluster η u :: l.map (cluster η ∘ Prod.snd)).Nodup)
    (hne : ∀ ab ∈ l, ab.1 ≠ ab.2) (hr : l.map pairBond = List.ofFn r) :
    ∃ A, Chain r u v η A := by
  have hlen : l.length = j := by simpa using congrArg List.length hr
  subst j
  let roots : Fin (l.length + 1) → Site := Fin.cons u (fun i => (l.get i).2)
  let A := cluster η ∘ roots
  have hlinks (i : Fin (l.length + 1)) :
      Fin.snoc (α := fun _ => Site) (fun i => (l.get i).1) v i ∈ cluster η (roots i) := by
    clear hr hd hne A r
    induction l generalizing u with
    | nil =>
        have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        rw [hi]
        change (Fin.snoc _ v : Fin 1 → Site) (Fin.last 0) ∈ cluster η u
        rw [Fin.snoc_last]
        exact listLinks_nil.1 h
    | cons a l ih =>
        have hx : (fun i : Fin (l.length + 1) => ((a :: l).get i).1) =
            Fin.cons a.1 (fun i => (l.get i).1) := by
          funext i
          cases i using Fin.cases <;> rfl
        have hy : (fun i : Fin (l.length + 1) => ((a :: l).get i).2) =
            Fin.cons a.2 (fun i => (l.get i).2) := by
          funext i
          cases i using Fin.cases <;> rfl
        change (Fin.snoc (fun k => ((a :: l).get k).1) v : Fin (l.length + 2) → Site) i ∈
          cluster η ((Fin.cons u (fun k => ((a :: l).get k).2) : Fin (l.length + 2) → Site) i)
        rw [hx, hy, ← Fin.cons_snoc_eq_snoc_cons]
        cases i using Fin.cases with
        | zero => exact (listLinks_cons.1 h).1
        | succ i => exact ih (listLinks_cons.1 h).2 i
  refine ⟨A, ?_, fun i => ⟨roots i, rfl⟩, mem_cluster_self _ _, ?_, ?_⟩
  · apply List.nodup_ofFn.1
    have heq : A =
        Fin.cons (cluster η u) (fun i => (cluster η ∘ Prod.snd) (l.get i)) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [heq, List.ofFn_cons, List.ofFn_comp', List.ofFn_get]
    exact hd
  · simpa [A] using hlinks (Fin.last l.length)
  · intro i
    have he := congrArg (fun l' : List Bond => l'[i.val]?) hr
    have hi : pairBond (l.get i) = r i := by
      simpa [List.getElem?_map, List.getElem?_eq_getElem, i.isLt] using he
    have hn := hne (l.get i) (List.get_mem _ _)
    exact ⟨_, by simpa [A] using hlinks i.castSucc, _, mem_cluster_self _ _,
      by
        change (r i).val = s((l.get i).1, (l.get i).2)
        rw [← hi, pairBond, contact_val hn]⟩

private theorem Chain.unique {j : ℕ} {r : Fin j ↪ Bond} {x y : Site} {η : Config}
    {A B : Fin (j + 1) → Set Site} (h : Chain r x y η A) (h' : Chain r x y η B) :
    A = B := by
  funext i
  induction i using Fin.induction with
  | zero => exact (cluster_at (h.2.1 0) h.2.2.1).symm.trans (cluster_at (h'.2.1 0) h'.2.2.1)
  | succ i ih =>
      obtain ⟨a, ha, b, hb, he⟩ := h.2.2.2.2 i
      obtain ⟨a', ha', b', hb', he'⟩ := h'.2.2.2.2 i
      rcases Sym2.eq_iff.1 (he.symm.trans he') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (cluster_at (h.2.1 _) hb).symm.trans (cluster_at (h'.2.1 _) hb')
      · have hh := congrArg Fin.val (h.index (ih.symm ▸ ha') hb)
        simp at hh

private theorem Ordered.chain {j : ℕ} {r : Fin j ↪ Bond} {x y : Site} {ω : Config}
    (h : Ordered r x y ω) : ∃! A, Chain r x y (setBonds (selected r) false ω) A := by
  classical
  obtain ⟨_, hpiv, p, hp, hmono⟩ := h
  let R := selected r
  let l := pathContacts R p
  have hmem (e : Bond) : e ∈ l.map pairBond ↔ e ∈ R := by
    rw [pathContacts_mem]
    exact and_iff_left_of_imp fun he => by
      obtain ⟨i, rfl⟩ := mem_selected.1 he
      exact Auxiliary21.mem_edges p (hpiv i)
  have hn := hp.isTrail.edges_nodup
  have hperm : List.Perm (l.map pairBond) (List.ofFn r) :=
    (List.perm_ext_iff_of_nodup (pathContacts_nodup R p hn)
      (List.nodup_ofFn.mpr r.injective)).2 fun e => by
        rw [hmem]
        simp [R, eq_comm]
  have hs : p.edges.Pairwise (fun a b => p.edges.idxOf a < p.edges.idxOf b) := by
    rw [List.pairwise_iff_get]
    intro i k hik
    simpa only [List.get_idxOf hn] using (show i.val < k.val from hik)
  have hl : (l.map pairBond).Pairwise (fun a b : Bond => p.edges.idxOf a.val < p.edges.idxOf b.val) := by
    have hs' := hs.sublist (pathContacts_sublist R p)
    rw [List.pairwise_map]
    simpa only [List.pairwise_map, l] using hs' 
  have hr : (List.ofFn r).Pairwise (fun a b : Bond => p.edges.idxOf a.val < p.edges.idxOf b.val) :=
    List.pairwise_ofFn.2 fun _ _ hlt => hmono hlt
  have heq := hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) hl hr
  obtain ⟨hlinks, hd⟩ := pathContacts_chain R p hn (fun e he _ => by
    obtain ⟨i, rfl⟩ := mem_selected.1 he
    exact (hpiv i).2.2)
  obtain ⟨A, hA⟩ := listLinks_chain hlinks hd (pathContacts_ne R p) heq
  exact ⟨A, hA, fun _ hB => hB.unique hA⟩

private theorem measurable_connection (a b : Site) :
    MeasurableSet {ω : Config | b ∈ cluster ω a} :=
  Bridge.measurable_cluster a (measurableSet_mem b)

private theorem measurable_pivotal (x y : Site) (e : Bond) :
    MeasurableSet {ω : Config | e ∈ pivotalBonds ω x y} := by
  classical
  have hc := (measurable_connection x y).preimage
    (show Measurable (fun ω : Config => Function.update ω e false) by fun_prop)
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    ((measurable_connection x y).inter hc.compl)

private theorem measurable_ordered {j : ℕ} (r : Fin j ↪ Bond) (x y : Site) :
    MeasurableSet {ω : Config | Ordered r x y ω} := by
  classical
  have order (ω : Config) :
      Ordered r x y ω ↔ y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
        ∀ i k : Fin j, i < k → ∃ a ∈ (r i).val, a ∈ cluster (Function.update ω (r k) false) x := by
    constructor
    · rintro ⟨hy, hpiv, p, hp, hm⟩
      refine ⟨hy, hpiv, fun i k hik => ?_⟩
      have hn : (r i).val ≠ (r k).val :=
        fun hh => hik.ne (r.injective (Subtype.ext hh))
      have hs := (Auxiliary21.key ω (r k) p hp.isTrail.edges_nodup (Reachable.refl x)
        (Auxiliary21.not_reach (hpiv k))).2 _ (Auxiliary21.mem_edges p (hpiv i)) hn
      obtain ⟨a, ha⟩ : ∃ a, a ∈ (r i).val := by
        induction (r i).val using Sym2.ind with
        | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
      exact ⟨a, ha, reach_iff.1 (hs.1 (hm hik) a ha)⟩
    · rintro ⟨hy, hpiv, hside⟩
      obtain ⟨p, hp⟩ := (reach_iff.2 hy).exists_isPath
      refine ⟨hy, hpiv, p, hp, fun i k hik => ?_⟩
      have hn : (r i).val ≠ (r k).val :=
        fun hh => hik.ne (r.injective (Subtype.ext hh))
      have hidx : p.edges.idxOf (r i).val ≠ p.edges.idxOf (r k).val :=
        fun hh => hn ((List.idxOf_inj (Auxiliary21.mem_edges p (hpiv i))).1 hh)
      by_contra! hlt
      obtain ⟨a, ha, hxa⟩ := hside i k hik
      exact (Auxiliary21.key ω (r k) p hp.isTrail.edges_nodup (Reachable.refl x)
        (Auxiliary21.not_reach (hpiv k))).2 _ (Auxiliary21.mem_edges p (hpiv i)) hn |>.2
        (lt_of_le_of_ne hlt hidx.symm) a ha (reach_iff.2 hxa)
  have hside (i k : Fin j) : MeasurableSet {ω : Config |
      i < k → ∃ a ∈ (r i).val, a ∈ cluster (Function.update ω (r k) false) x} := by
    by_cases hik : i < k
    · simp only [hik, true_implies]
      have hm (a : Site) := (MeasurableSet.const (a ∈ (r i).val)).inter
        ((measurable_connection x a).preimage
          (show Measurable (fun ω : Config => Function.update ω (r k) false) by fun_prop))
      convert MeasurableSet.iUnion hm using 1
      ext ω
      simp
    · simp [hik]
  simp_rw [order]
  have hm := (measurable_connection x y).inter ((MeasurableSet.iInter fun i =>
    measurable_pivotal x y (r i)).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun k => hside i k))
  convert hm using 1
  ext ω
  simp

private theorem setBonds_undo (R : Finset Bond) (b : Bool) {ω : Config}
    (h : ∀ e ∈ R, ω e = b) : setBonds R b (setBonds R (!b) ω) = ω := by
  funext e
  by_cases he : e ∈ R <;> simp [setBonds, he, h]

private theorem Ordered.opened {j : ℕ} {r : Fin j ↪ Bond} {x y : Site} {ω : Config}
    (h : Ordered r x y ω) : ∀ e ∈ selected r, ω e = true := by
  intro e he
  obtain ⟨i, rfl⟩ := mem_selected.1 he
  exact (h.2.1 i).1

private theorem measurable_mask (allowed : Set Bond) :
    open Classical in
    Measurable (fun (ω : Config) (e : Bond) => if e ∈ allowed then ω e else false) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ allowed
  · simpa [he] using (measurable_pi_apply e : Measurable fun ω : Config => ω e)
  · simp [he]

end Auxiliary652

open Auxiliary652
open Auxiliary107 (Config)

set_option linter.unusedVariables false in
/-- clk:cut
Opening the selected contacts gives the ordered pivotal path and the weighted integral identity. -/
theorem clock_ordered_contact_switching_of_inputs
    (h_clock_cut_tests_pass_to_lattice :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x y : Site) (R : Finset Bond)
        (hR : ∀ e ∈ R, bondRate L e = entryJ L)
        (ψ : ℕ → ℝ) (a : ℕ) (C : ℝ) (hψ : ∀ N, |ψ N| ≤ C * (1 + (N : ℝ)) ^ a),
        open Classical in
        let cfg (m : ℕ) (ω : Bond → Bool) : Bond → Bool := fun e =>
          if ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ) then ω e else false
        let opened (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
        let test (ω : Bond → Bool) : ℝ :=
          if y ∈ cluster ω x ∧ (↑R : Set Bond) ⊆ pivotalBonds ω x y then
            ψ (pivotalDist ω x y) else 0
        let closedTest (ω : Bond → Bool) : ℝ :=
          if ∀ e ∈ R, ω e = false then test (opened ω) else 0
        let μ := percolationMeasure L β
        Integrable test μ ∧ Integrable closedTest μ ∧
        (∀ m, Integrable (test ∘ cfg m) μ ∧ Integrable (closedTest ∘ cfg m) μ) ∧
        Tendsto (fun m => ∫ ω, test (cfg m ω) ∂μ) atTop (𝓝 (∫ ω, test ω ∂μ)) ∧
        Tendsto (fun m => ∫ ω, closedTest (cfg m ω) ∂μ) atTop (𝓝 (∫ ω, closedTest ω ∂μ)) ∧
        entryJ L ^ R.card * (∫ ω, closedTest ω ∂μ) =
          switchingFactor L β ^ R.card * (∫ ω, test ω ∂μ))
    (h_switching_lemma :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let j : ℝ := entryJ L
        let aβ : ℝ := j / (Real.exp (β * j) - 1)
        (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
          ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
            ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
                ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                    else 0) ∂percolationMeasure L β ∧
              ENNReal.ofReal (j ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                    else 0) ∂percolationMeasure L β =
                ENNReal.ofReal (aβ ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
        (∀ x : Fin 6 → ℤ,
          ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
          HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
            (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
              ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
        ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
            chiReal L β = flowG L β * chiReal L β / aβ)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site) :
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)) := by
  classical
  -- The product comparison applies directly to the full configuration measure.
  clear h_clock_cut_tests_pass_to_lattice
  intro R openCut closeCut chain orderedCut mask
  have hforward (ω A) (hc : ∀ e ∈ R, ω e = false) (hA : chain ω A) :
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω := by
    have ho := Chain.open_ordered (show Chain r x y ω A from hA)
    exact ⟨ho.1, ho.2, setBonds_undo R false hc⟩
  have hbackward ω (ho : orderedCut ω) :
      (∃! A, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω := by
    have h : Ordered r x y ω := ho
    exact ⟨h.chain, setBonds_undo R true h.opened⟩
  refine ⟨hforward, hbackward, fun f hf => ?_⟩
  have hR (e) (he : e ∈ R) : e ∈ allowed ∧ bondRate L e = entryJ L := by
    obtain ⟨i, rfl⟩ := mem_selected.1 he
    exact hr i
  have hcard : R.card = j := by simp [R]
  let G (ω : Config) := if orderedCut (mask ω) then f (mask ω) else 0
  have hm : Measurable mask := measurable_mask allowed
  have hG : Measurable G := by
    convert (hf.comp hm).indicator ((measurable_ordered r x y).preimage hm) using 1
    funext ω
    simp only [G, Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
    by_cases ho : orderedCut (mask ω)
    · rw [ite_eq_left ho, ite_eq_left (show Ordered r x y (mask ω) from ho)]
    · rw [ite_eq_right ho, ite_eq_right (show ¬Ordered r x y (mask ω) from ho)]
  have hcomm (ω : Config) : mask (openCut ω) = openCut (mask ω) := by
    funext e
    by_cases he : e ∈ R
    · simp [mask, openCut, he, (hR e he).1]
    · simp [mask, openCut, he]
  have hopen (ω : Config) :
      (if ∀ e ∈ R, ω e = true then G ω else 0) = G ω := by
    by_cases ho : orderedCut (mask ω)
    · have hh := (show Ordered r x y (mask ω) from ho).opened
      have hraw : ∀ e ∈ R, ω e = true := fun e he => by
        simpa [mask, (hR e he).1] using hh e he
      rw [ite_eq_left hraw]
    · simp [G, ho]
  have hclosed (ω : Config) :
      (if ∀ e ∈ R, ω e = false then G (openCut ω) else 0) =
      (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
        then f (openCut (mask ω)) else 0) := by
    have hc : (∀ e ∈ R, ω e = false) ↔ ∀ e ∈ R, mask ω e = false := by
      constructor <;> intro hh e he <;> simpa [mask, (hR e he).1] using hh e he
    by_cases h : ∀ e ∈ R, mask ω e = false
    · have hiff : orderedCut (openCut (mask ω)) ↔ ∃ A, chain (mask ω) A := by
        constructor
        · intro ho
          obtain ⟨A, hA, _⟩ := (hbackward _ ho).1
          have heq : closeCut (openCut (mask ω)) = mask ω := setBonds_undo R false h
          exact ⟨A, heq ▸ hA⟩
        · rintro ⟨A, hA⟩
          exact (hforward _ A h hA).1
      rw [ite_eq_left (hc.mpr h)]
      simp only [G, hcomm]
      by_cases hA : ∃ A, chain (mask ω) A
      · rw [ite_eq_left (hiff.mpr hA), ite_eq_left (And.intro h hA)]
      · rw [ite_eq_right (fun ho => hA (hiff.mp ho)), ite_eq_right (fun hh => hA hh.2)]
    · rw [ite_eq_right (fun hh => h (hc.mp hh)), ite_eq_right (fun hh => h hh.1)]
  have hs :
      ENNReal.ofReal (entryJ L ^ R.card) *
        (∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (openCut ω) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ R.card) *
        (∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) := by
    rcases hvol with _ | hsub
    · exact switching_rate_identity hL hβ0 R (fun e he => (hR e he).2) G hG
    · exact ((h_switching_lemma L hL β hβ0 hsub).1 R (fun e he => (hR e he).2) G hG).2
  simpa only [hcard, hopen, hclosed, G] using hs

end Z6
