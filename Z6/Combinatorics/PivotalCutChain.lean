module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import Z6.Combinatorics.PivotalOrder
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Closing a finite set of pivotal bonds

Read the selected bonds in order on a simple open path. The clusters of the intervening segments
are distinct by pivotality. To cover sites off the path, follow any open connection from the first
site, keeping track of a segment cluster containing its current endpoint.
-/

public section

namespace Z6
namespace Auxiliary901

open SimpleGraph TreeWitnesses Auxiliary107

private theorem contact_eq {a b c d : Site} (hab : a ≠ b) (hcd : c ≠ d) :
    contact a b = contact c d ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Subtype.val_inj, contact_val hab, contact_val hcd, Sym2.eq_iff]

private theorem adj_contact {ω : Config} {a b : Site} (h : a ≠ b) :
    (openGraph ω).Adj a b ↔ ω (contact a b) = true := by
  change (∃ hh : a ≠ b, ω ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hh⟩ = true) ↔ _
  simp [contact, h]

private theorem reachable_cluster {ω : Config} {a b : Site} :
    (openGraph ω).Reachable a b ↔ b ∈ cluster ω a :=
  reachable_iff_reflTransGen a b

private def IsChain (η : Config) (u v : Site) {j : ℕ} (x y : Fin j → Site) : Prop :=
  (∀ i : Fin (j + 1), chainTarget x v i ∈ cluster η (chainRoot u y i)) ∧
  Function.Injective (fun i : Fin (j + 1) => cluster η (chainRoot u y i))

private theorem IsChain.source {η : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    (h : IsChain η u v x y) (i : Fin j) :
    cluster η (x i) = cluster η (chainRoot u y i.castSucc) := by
  apply cluster_eq_of_mem
  simpa using h.1 i.castSucc

private theorem IsChain.ne {η : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    (h : IsChain η u v x y) (i : Fin j) : x i ≠ y i := by
  intro he
  have he' := h.source i
  rw [he, ← show chainRoot u y i.succ = y i from rfl] at he'
  have := congrArg Fin.val (h.2 he')
  simp at this

private theorem IsChain.source_mem {η : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    (h : IsChain η u v x y) (i : Fin j) :
    x i ∈ cluster η (chainRoot u y i.castSucc) := by
  simpa using h.1 i.castSucc

private noncomputable abbrev pairBond (p : Site × Site) : Bond := contact p.1 p.2

private noncomputable def pathContacts {ω : Config} (R : Finset Bond) {u v : Site} :
    (openGraph ω).Walk u v → List (Site × Site)
  | .nil => []
  | @Walk.cons _ _ a b _ _ p =>
      if contact a b ∈ R then (a, b) :: pathContacts R p else pathContacts R p

private theorem pathContacts_support {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) :
    ∀ z ∈ (pathContacts R p).map Prod.snd, z ∈ p.support := by
  induction p with
  | nil => simp [pathContacts]
  | @cons a b v hab p ih =>
      rw [pathContacts, Walk.support_cons]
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
      rw [pathContacts, Walk.edges_cons, List.mem_cons]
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
      rw [pathContacts]
      split_ifs
      · refine List.nodup_cons.2 ⟨fun he => hp.1 ?_, ih hp.2⟩
        simpa only [contact_val hab.1] using ((pathContacts_mem R p (contact a b)).1 he).2
      · exact ih hp.2

private def listLinks (η : Config) : Site → Site → List (Site × Site) → Prop
  | u, v, [] => v ∈ cluster η u
  | u, v, (a, b) :: l => a ∈ cluster η u ∧ listLinks η b v l

private theorem pathContacts_chain {ω : Config} (R : Finset Bond) {u v : Site}
    (p : (openGraph ω).Walk u v) (hp : p.edges.Nodup)
    (hP : ∀ e ∈ R, e.1 ∈ p.edges → v ∉ cluster (Function.update ω e false) u) :
    let η := setBonds R false ω
    let l := pathContacts R p
    listLinks η u v l ∧ (cluster η u :: l.map (cluster η ∘ Prod.snd)).Nodup := by
  dsimp only
  let η := setBonds R false ω
  induction p with
  | nil => simp [pathContacts, listLinks, mem_cluster_self]
  | @cons a b v hab p ih =>
      simp only [Walk.edges_cons, List.nodup_cons] at hp
      have htail : ∀ e ∈ R, e.1 ∈ p.edges → v ∉ cluster (Function.update ω e false) b := by
        intro e he hed hv
        have hne : contact a b ≠ e := fun h => hp.1 (by rwa [← contact_val hab.1, h])
        have hop := (adj_contact hab.1).1 hab
        have hadj : (openGraph (Function.update ω e false)).Adj a b :=
          (adj_contact hab.1).2 ((Function.update_of_ne hne _ _).trans hop)
        exact hP e he (by simp [Walk.edges_cons, hed])
          (reachable_cluster.1 (hadj.reachable.trans (reachable_cluster.2 hv)))
      obtain ⟨hlinks, hd⟩ := ih hp.2 htail
      rw [pathContacts]
      by_cases hR : contact a b ∈ R
      · rw [ite_eq_left hR]
        refine ⟨⟨mem_cluster_self η a, hlinks⟩, List.nodup_cons.2 ⟨?_, hd⟩⟩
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
          (reachable_cluster.1 ((reachable_cluster.2 (cluster_mono hle _ haz)).trans hzv))
      · rw [ite_eq_right hR]
        have hop := (adj_contact hab.1).1 hab
        have hab' : (openGraph η).Adj a b := (adj_contact hab.1).2
          (by simpa only [η, setBonds, hR, ite_false] using hop)
        have hcl : cluster (setBonds R false ω) b = cluster (setBonds R false ω) a :=
          cluster_eq_of_mem (reachable_cluster.1 hab'.reachable)
        refine ⟨?_, by rwa [← hcl]⟩
        cases hl : pathContacts R p with
        | nil => simpa only [hl, listLinks, hcl] using hlinks
        | cons ab l =>
          rw [hl] at hlinks
          exact ⟨by simpa only [hcl] using hlinks.1, hlinks.2⟩

private theorem listLinks_fin {η : Config} {u v : Site} {l : List (Site × Site)}
    (h : listLinks η u v l) (hd : (cluster η u :: l.map (cluster η ∘ Prod.snd)).Nodup) :
    IsChain η u v (fun i => (l.get i).1) (fun i => (l.get i).2) := by
  constructor
  · clear hd
    induction l generalizing u with
    | nil =>
        intro i
        have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        rw [hi]
        change (Fin.snoc _ v : Fin 1 → Site) (Fin.last 0) ∈ cluster η u
        rw [Fin.snoc_last]
        exact h
    | cons a l ih =>
        have hx : (fun i : Fin (l.length + 1) => ((a :: l).get i).1) =
            (Fin.cons a.1 (fun i => (l.get i).1) : Fin (l.length + 1) → Site) := by
          funext i
          cases i using Fin.cases <;> rfl
        have hy : (fun i : Fin (l.length + 1) => ((a :: l).get i).2) =
            (Fin.cons a.2 (fun i => (l.get i).2) : Fin (l.length + 1) → Site) := by
          funext i
          cases i using Fin.cases <;> rfl
        simp only [List.length_cons]
        rw [hx, hy]
        intro i
        change (Fin.snoc _ _ : Fin (l.length + 2) → Site) i ∈ cluster η (chainRoot u _ i)
        rw [← Fin.cons_snoc_eq_snoc_cons]
        cases i using Fin.cases with
        | zero => exact h.1
        | succ i => exact ih h.2 i
  · apply List.nodup_ofFn.1
    have heq : (fun i => cluster η (chainRoot u (fun i => (l.get i).2) i)) =
        (Fin.cons (cluster η u) (fun i => (cluster η ∘ Prod.snd) (l.get i)) :
          Fin (l.length + 1) → Set Site) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [heq, List.ofFn_cons, List.ofFn_comp', List.ofFn_get]
    exact hd

private theorem chain_from_path {ω : Config} {u v : Site} {j : ℕ} {R : Finset Bond}
    (p : (openGraph ω).Walk u v) (hp : p.IsPath) (hcard : R.card = j)
    (hR : (R : Set Bond) ⊆ pivotalBonds ω u v) (hedges : ∀ e ∈ R, e.1 ∈ p.edges) :
    ∃ x y : Fin j → Site, contacts x y = R ∧ IsChain (setBonds R false ω) u v x y := by
  let l := pathContacts R p
  have hset : (l.map pairBond).toFinset = R := by
    ext e
    simp only [List.mem_toFinset, l, pathContacts_mem]
    exact and_iff_left_of_imp (hedges e)
  have hlen : l.length = j := by
    rw [← hcard, ← hset, List.toFinset_card_of_nodup (pathContacts_nodup R p hp.isTrail.edges_nodup),
      List.length_map]
  rw [← hlen]
  refine ⟨fun i => (l.get i).1, fun i => (l.get i).2, ?_, ?_⟩
  · rw [← hset]
    ext e
    simp only [List.mem_toFinset, mem_contacts, List.mem_map, List.exists_mem_iff_get, pairBond]
  · obtain ⟨hl, hd⟩ := pathContacts_chain R p hp.isTrail.edges_nodup (fun e he _ => (hR he).2.2)
    exact listLinks_fin hl hd

-- Every other step stays within the same cluster after the cut.
private theorem IsChain.cover {ω : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    {R : Finset Bond} (h : IsChain (setBonds R false ω) u v x y)
    (hR : contacts x y = R) (ho : ∀ e ∈ R, ω e = true) (z : Site) :
    z ∈ cluster ω u ↔ ∃ i, z ∈ cluster (setBonds R false ω) (chainRoot u y i) := by
  let η := setBonds R false ω
  constructor
  · intro hz
    induction hz with
    | refl => exact ⟨0, mem_cluster_self η u⟩
    | @tail a b _ hab ih =>
        change (openGraph ω).Adj a b at hab
        by_cases he : contact a b ∈ R
        · rw [← hR] at he
          obtain ⟨k, hk⟩ := mem_contacts.mp he
          rcases (contact_eq (h.ne k) hab.1).mp hk with ⟨_, hb⟩ | ⟨hb, _⟩
          · subst b
            exact ⟨k.succ, mem_cluster_self η (y k)⟩
          · subst b
            exact ⟨k.castSucc, h.source_mem k⟩
        · obtain ⟨i, hi⟩ := ih
          have hadj : (openGraph η).Adj a b := (adj_contact hab.1).mpr (by
            simpa only [η, setBonds, he, ite_false] using (adj_contact hab.1).mp hab)
          exact ⟨i, reachable_cluster.mp ((reachable_cluster.mpr hi).trans hadj.reachable)⟩
  · rintro ⟨i, hi⟩
    have hle : η ≤ ω := by
      intro e
      by_cases he : e ∈ R <;> simp [η, setBonds, he]
    have hr : chainRoot u y i ∈ cluster ω u := by
      clear hi
      induction i using Fin.induction with
      | zero => exact mem_cluster_self ω u
      | succ k ih =>
          have hx := cluster_mono hle _ (h.source_mem k)
          rw [cluster_eq_of_mem ih] at hx
          have he : contact (x k) (y k) ∈ R := by
            rw [← hR]
            exact mem_contacts.mpr ⟨k, rfl⟩
          have hadj := (adj_contact (h.ne k)).mpr (ho _ he)
          exact reachable_cluster.mp ((reachable_cluster.mpr hx).trans hadj.reachable)
    rw [← cluster_eq_of_mem hr]
    exact cluster_mono hle _ hi

end Auxiliary901

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open Auxiliary107 Auxiliary901

/-- Closing direction: closing any set `E` of open pivotal bonds between `p` and `q` splits the
cluster of `p` into exactly `|E| + 1` clusters, `p` in the first and `q` in the last, and the
bonds of `E` are in bijection with the gaps, the j-th bond joining pieces j and j+1. -/
theorem pivotal_cut_chain {ω : Bond → Bool} {p q : Fin 6 → ℤ} (hpq : q ∈ cluster ω p)
    (E : Finset Bond) (hE : (E : Set Bond) ⊆ pivotalBonds ω p q) :
    let ω' : Bond → Bool := fun e => if e ∈ E then false else ω e
    ∃ σ : Fin (E.card + 1) → Set (Fin 6 → ℤ),
      (∀ j, σ j ∈ clusters ω') ∧ Function.Injective σ ∧
      p ∈ σ 0 ∧ q ∈ σ (Fin.last E.card) ∧
      (∀ x, x ∈ cluster ω p ↔ ∃ j, x ∈ σ j) ∧
      ∃ τ : Fin E.card ≃ E, ∀ j : Fin E.card,
        ∃ x ∈ σ j.castSucc, ∃ y ∈ σ j.succ, (τ j).val.val = s(x, y) := by
  obtain ⟨w, hw⟩ := (reachable_cluster.mpr hpq).exists_isPath
  obtain ⟨x, y, hxy, hc⟩ := chain_from_path w hw rfl hE
    (fun e he => (pivotal_path_order hpq).1 w hw e (hE he))
  let η := setBonds E false ω
  refine ⟨fun i => cluster η (chainRoot p y i), fun i => ⟨_, rfl⟩, hc.2,
    mem_cluster_self η p, ?_, hc.cover hxy (fun _ he => (hE he).1), ?_⟩
  · simpa only [chainTarget, Fin.snoc_last] using hc.1 (Fin.last E.card)
  · let f : Fin E.card → E := fun i => ⟨contact (x i) (y i), by
      rw [← hxy]
      exact mem_contacts.mpr ⟨i, rfl⟩⟩
    have hf : Function.Bijective f := by
      refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, by simp⟩
      intro e
      have he : e.val ∈ contacts x y := by rw [hxy]; exact e.property
      obtain ⟨i, hi⟩ := mem_contacts.mp he
      exact ⟨i, Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective f hf, fun i =>
      ⟨x i, hc.source_mem i, y i, mem_cluster_self η (y i), contact_val (hc.ne i)⟩⟩

end Z6
end
