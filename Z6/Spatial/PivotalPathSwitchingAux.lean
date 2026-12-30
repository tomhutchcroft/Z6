module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec2
public import Z6.Foundations.CovarianceSign
import Z6.Combinatorics.PivotalOrder

/-!
# Pivotal path switching

Closing a selected set of pivotal bonds cuts a simple open path into segments in distinct
clusters.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Z6

namespace Auxiliary107

open SimpleGraph TreeWitnesses

abbrev Config := Bond → Bool

noncomputable def contact (a b : Site) : Bond :=
  if h : a ≠ b then ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩
  else ⟨s(0, 1), Sym2.mk_isDiag_iff.not.mpr (by
    intro h
    have hh := congrFun h (0 : Fin 6)
    change (0 : ℤ) = 1 at hh
    exact zero_ne_one hh)⟩

theorem contact_val {a b : Site} (h : a ≠ b) :
    (contact a b).1 = s(a, b) := by simp [contact, h]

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

noncomputable def setBonds (R : Finset Bond) (b : Bool) (ω : Config) : Config :=
  fun e => if e ∈ R then b else ω e

private theorem setBonds_measurable (R : Finset Bond) (b : Bool) :
    Measurable (setBonds R b) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ R
  · simpa only [setBonds, he, ite_true] using
      (measurable_const : Measurable (fun _ : Config => b))
  · simpa only [setBonds, he, ite_false] using (measurable_pi_apply e)

private theorem setBonds_closeAt {U : Finset Site} {R : Finset Bond}
    (hR : ∀ e ∈ R, ∀ a ∈ U, a ∉ e.1) (b : Bool) (ω : Config) :
    closeAt U (setBonds R b ω) = setBonds R b (closeAt U ω) := by
  funext e
  by_cases he : e ∈ R
  · have h : ¬ ∃ a ∈ U, a ∈ e.1 := fun ⟨a, ha, hae⟩ => hR e he a ha hae
    simp [closeAt, setBonds, he, h]
  · simp [closeAt, setBonds, he]

private theorem cluster_avoids_deleted {U : Finset Site} {ω : Config} {a b : Site}
    (ha : a ∉ U) (hb : b ∈ cluster (closeAt U ω) a) : b ∉ U := by
  induction hb with
  | refl => exact ha
  | @tail x y _ hxy _ =>
    obtain ⟨hne, hy⟩ := hxy
    intro hyU
    have h : ∃ t ∈ U, t ∈ s(x,y) := ⟨y, hyU, Sym2.mem_mk_right x y⟩
    rw [closeAt, ite_eq_left h] at hy
    contradiction

abbrev chainRoot {j : ℕ} (u : Site) (y : Fin j → Site) : Fin (j + 1) → Site :=
  Fin.cons u y

abbrev chainTarget {j : ℕ} (x : Fin j → Site) (v : Site) : Fin (j + 1) → Site :=
  Fin.snoc x v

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

private theorem IsChain.contact_injective {η : Config} {u v : Site} {j : ℕ}
    {x y : Fin j → Site} (h : IsChain η u v x y) :
    Function.Injective (fun i => contact (x i) (y i)) := by
  intro i k hik
  rcases (contact_eq (h.ne i) (h.ne k)).1 hik with ⟨-, hy⟩ | ⟨hx, hy⟩
  · exact Fin.succ_injective _ (h.2 (by simpa using congrArg (cluster η) hy))
  · have h₁ := h.source i
    have h₂ := h.source k
    rw [hx, ← show chainRoot u y k.succ = y k from rfl] at h₁
    rw [← hy, ← show chainRoot u y i.succ = y i from rfl] at h₂
    have e₁ := congrArg Fin.val (h.2 h₁)
    have e₂ := congrArg Fin.val (h.2 h₂)
    simp only [Fin.val_succ, Fin.val_castSucc] at e₁ e₂
    omega

noncomputable def contacts {j : ℕ} (x y : Fin j → Site) : Finset Bond :=
  Finset.univ.image (fun i => contact (x i) (y i))

theorem mem_contacts {j : ℕ} {x y : Fin j → Site} {e : Bond} :
    e ∈ contacts x y ↔ ∃ i, contact (x i) (y i) = e := by
  simp [contacts]

private theorem IsChain.card_contacts {η : Config} {u v : Site} {j : ℕ}
    {x y : Fin j → Site} (h : IsChain η u v x y) :
    (contacts x y).card = j := by
  rw [contacts, Finset.card_image_of_injective _ h.contact_injective, Finset.card_univ, Fintype.card_fin]

private theorem IsChain.closed {η : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    (h : IsChain η u v x y) (e : Bond) (he : e ∈ contacts x y) : η e = false := by
  obtain ⟨i, rfl⟩ := mem_contacts.1 he
  apply Bool.eq_false_iff.2
  intro hopen
  have hy := cluster_eq_of_mem (reachable_cluster.1
    (((adj_contact (h.ne i)).2 hopen).reachable))
  rw [h.source i, ← show chainRoot u y i.succ = y i from rfl] at hy
  have := congrArg Fin.val (h.2 hy)
  simp at this

private theorem IsChain.index_eq {η : Config} {u v : Site} {j : ℕ}
    {x y : Fin j → Site} (h : IsChain η u v x y) {a : Site} {i k : Fin (j + 1)}
    (hi : a ∈ cluster η (chainRoot u y i)) (hk : a ∈ cluster η (chainRoot u y k)) : i = k :=
  h.2 ((cluster_eq_of_mem hi).symm.trans (cluster_eq_of_mem hk))

private theorem IsChain.source_mem {η : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    (h : IsChain η u v x y) (i : Fin j) :
    x i ∈ cluster η (chainRoot u y i.castSucc) := by
  simpa using h.1 i.castSucc

private theorem IsChain.prefix {η ω : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    (h : IsChain η u v x y) (hle : η ≤ ω) (k : Fin (j + 1))
    (hopen : ∀ i : Fin j, (i : ℕ) < k → ω (contact (x i) (y i)) = true) :
    chainTarget x v k ∈ cluster ω u := by
  have hroot : chainRoot u y k ∈ cluster ω u := by
    induction k using Fin.induction with
    | zero => exact mem_cluster_self ω u
    | succ i ih =>
        have hstart := ih (fun l hl => hopen l (by simpa using Nat.lt_succ_of_lt hl))
        have hx := cluster_mono hle _ (h.source_mem i)
        have hxy := ((adj_contact (h.ne i)).2 (hopen i (by simp))).reachable
        exact reachable_cluster.1 ((reachable_cluster.2 hstart).trans
          ((reachable_cluster.2 hx).trans hxy))
  exact reachable_cluster.1 ((reachable_cluster.2 hroot).trans
    (reachable_cluster.2 (cluster_mono hle _ (h.1 k))))

private theorem IsChain.cut {η ω : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    (h : IsChain η u v x y) (hη : η = setBonds (contacts x y) false ω) (k : Fin j)
    {z : Site} (hz : z ∈ cluster (Function.update ω (contact (x k) (y k)) false) u) :
    ∃ i : Fin (j + 1), (i : ℕ) ≤ k ∧ z ∈ cluster η (chainRoot u y i) := by
  induction hz with
  | refl => exact ⟨0, Nat.zero_le _, mem_cluster_self η u⟩
  | @tail a b _ hab ih =>
      obtain ⟨i, hi, ha⟩ := ih
      change (openGraph (Function.update ω (contact (x k) (y k)) false)).Adj a b at hab
      have hb := (adj_contact hab.1).1 hab
      have hab := hab.1
      have hne : contact a b ≠ contact (x k) (y k) := by
        intro he
        simp [he] at hb
      rw [Function.update_of_ne hne] at hb
      by_cases he : contact a b ∈ contacts x y
      · obtain ⟨l, hl⟩ := mem_contacts.1 he
        have hlk : l ≠ k := by
          rintro rfl
          exact hne hl.symm
        rcases (contact_eq (h.ne l) hab).1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hil := h.index_eq ha (h.source_mem l)
          have hv := congrArg Fin.val hil
          have hlk' := Fin.val_ne_of_ne hlk
          simp only [Fin.val_castSucc] at hv
          exact ⟨l.succ, by simp only [Fin.val_succ]; omega, by simp [mem_cluster_self]⟩
        · have hil := h.index_eq ha
            (show y l ∈ cluster η (chainRoot u y l.succ) by simp [mem_cluster_self])
          have hv := congrArg Fin.val hil
          simp only [Fin.val_succ] at hv
          exact ⟨l.castSucc, by simp only [Fin.val_castSucc]; omega, h.source_mem l⟩
      · have hηab : η (contact a b) = true := by
          simpa only [hη, setBonds, he, ite_false] using hb
        exact ⟨i, hi, reachable_cluster.1 ((reachable_cluster.2 ha).trans
          ((adj_contact hab).2 hηab).reachable)⟩

private theorem IsChain.pivotal {η ω : Config} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    (h : IsChain η u v x y) (hη : η = setBonds (contacts x y) false ω)
    (hopen : ∀ e ∈ contacts x y, ω e = true) :
    v ∈ cluster ω u ∧ (contacts x y : Set Bond) ⊆ pivotalBonds ω u v := by
  have hle : η ≤ ω := by
    intro e
    by_cases he : e ∈ contacts x y <;> simp [hη, setBonds, he]
  have huv : v ∈ cluster ω u := by
    simpa using h.prefix hle (Fin.last j) (fun i _ => hopen _ (mem_contacts.2 ⟨i, rfl⟩))
  refine ⟨huv, fun e he => ⟨hopen e he, huv, ?_⟩⟩
  obtain ⟨k, rfl⟩ := mem_contacts.1 he
  intro hv
  obtain ⟨i, hi, hvi⟩ := h.cut hη k hv
  have hvlast : v ∈ cluster η (chainRoot u y (Fin.last j)) := by simpa using h.1 (Fin.last j)
  have hil := congrArg Fin.val (h.index_eq hvi hvlast)
  simp only [Fin.val_last] at hil
  omega

private theorem IsChain.unique {ω : Config} {u v : Site} {j : ℕ}
    {x y x' y' : Fin j → Site} (hR : contacts x y = contacts x' y')
    (h : IsChain (setBonds (contacts x y) false ω) u v x y)
    (h' : IsChain (setBonds (contacts x y) false ω) u v x' y')
    (ho : ∀ e ∈ contacts x y, ω e = true) :
    x = x' ∧ y = y' := by
  let η := setBonds (contacts x y) false ω
  have point (i : Fin j) (hr : chainRoot u y i.castSucc = chainRoot u y' i.castSucc) :
      x i = x' i ∧ y i = y' i := by
    have hiR : contact (x i) (y i) ∈ contacts x' y' :=
      hR ▸ (mem_contacts.2 ⟨i, rfl⟩ : contact (x i) (y i) ∈ contacts x y)
    obtain ⟨k, hk⟩ := mem_contacts.1 hiR
    rcases (contact_eq (h'.ne k) (h.ne i)).1 hk with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hi : x i ∈ cluster η (chainRoot u y' i.castSucc) := hr ▸ h.source_mem i
      have hki := h'.index_eq (hx ▸ h'.source_mem k) hi
      have e := Fin.castSucc_injective _ hki
      exact ⟨by simpa [e] using hx.symm, by simpa [e] using hy.symm⟩
    · let ξ := Function.update ω (contact (x i) (y i)) false
      have hle : η ≤ ξ := by
        intro e
        by_cases he : e ∈ contacts x y
        · simp [η, setBonds, he]
        · have hne : e ≠ contact (x i) (y i) :=
            fun heq => he (by rw [heq]; exact mem_contacts.2 ⟨i, rfl⟩)
          simp [η, ξ, setBonds, he, Function.update_of_ne hne]
      have hprefix : x i ∈ cluster ξ u := by
        have hp := h.prefix hle i.castSucc (fun l hl => ?_)
        · simpa using hp
        have hne : contact (x l) (y l) ≠ contact (x i) (y i) := fun he =>
          (Nat.ne_of_lt hl) (congrArg Fin.val (h.contact_injective he))
        exact (Function.update_of_ne hne _ _).trans (ho _ (mem_contacts.2 ⟨l, rfl⟩))
      have hpre' : x i ∈ cluster
          (Function.update ω (contact (x' k) (y' k)) false) u := by simpa [hk] using hprefix
      obtain ⟨l, hl, hxl⟩ := h'.cut (by rw [← hR]) k hpre'
      have hyk : x i ∈ cluster η (chainRoot u y' k.succ) := by simp [hy, mem_cluster_self]
      have e := congrArg Fin.val (h'.index_eq hxl hyk)
      simp only [Fin.val_succ] at e
      omega
  have roots (i : Fin (j + 1)) : chainRoot u y i = chainRoot u y' i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => simpa using (point i ih).2
  exact ⟨funext fun i => (point i (roots _)).1, funext fun i => (point i (roots _)).2⟩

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

def chainEvent (U : Finset Site) (u v : Site) {j : ℕ} (x y : Fin j → Site) : Set Config :=
  {ω | (∀ i : Fin (j + 1), chainTarget x v i ∈ clusterOff U ω (chainRoot u y i)) ∧
    ∀ i k : Fin (j + 1), i ≠ k →
      clusterOff U ω (chainRoot u y i) ≠ clusterOff U ω (chainRoot u y k)}

private theorem mem_chainEvent {U : Finset Site} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    {ω : Config} :
    ω ∈ chainEvent U u v x y ↔
      IsChain (closeAt U ω) u v x y ∧ ∀ i, chainRoot u y i ∉ U := by
  constructor
  · intro h
    have hU : ∀ i, chainRoot u y i ∉ U := fun i => (h.1 i).1
    refine ⟨⟨fun i => (h.1 i).2, fun i k he => ?_⟩, hU⟩
    by_contra! hne
    exact h.2 i k hne (by simpa only [clusterOff_of_notMem (hU _)] using he)
  · rintro ⟨h, hU⟩
    exact ⟨fun i => ⟨hU i, h.1 i⟩, fun i k hne he => hne
      (h.2 (by simpa only [clusterOff_of_notMem (hU _)] using he))⟩

private theorem open_avoids_deleted {U : Finset Site} {ω : Config} {e : Bond}
    (he : closeAt U ω e = true) : ∀ a ∈ U, a ∉ e.1 := by
  intro a ha hae
  exact Bool.false_ne_true ((ite_eq_left ⟨a, ha, hae⟩).symm.trans he)

private theorem chain_avoids_deleted {U : Finset Site} {u v : Site} {j : ℕ}
    {x y : Fin j → Site} {ω : Config} (h : ω ∈ chainEvent U u v x y) :
    ∀ e ∈ contacts x y, ∀ a ∈ U, a ∉ e.1 := by
  obtain ⟨h, hU⟩ := mem_chainEvent.1 h
  intro e he a ha
  obtain ⟨i, rfl⟩ := mem_contacts.1 he
  rw [contact_val (h.ne i), Sym2.mem_iff]
  rintro (rfl | rfl)
  · exact cluster_avoids_deleted (hU i.castSucc) (h.source_mem i) ha
  · exact hU i.succ ha

def openChainEvent (U : Finset Site) (u v : Site) {j : ℕ} (x y : Fin j → Site) :
    Set Config :=
  {ω | (∀ e ∈ contacts x y, ω e = true) ∧ setBonds (contacts x y) false ω ∈ chainEvent U u v x y}

private theorem openChain_pivotal {U : Finset Site} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    {ω : Config} (h : ω ∈ openChainEvent U u v x y) :
    v ∈ clusterOff U ω u ∧ (contacts x y : Set Bond) ⊆ pivotalBonds (closeAt U ω) u v ∧
      (contacts x y).card = j := by
  have hdel := chain_avoids_deleted h.2
  obtain ⟨hc, hU⟩ := mem_chainEvent.1 h.2
  have hη := setBonds_closeAt hdel false ω
  have ho (e) (he : e ∈ contacts x y) : closeAt U ω e = true := by
    change (if ∃ a ∈ U, a ∈ e.1 then false else ω e) = true
    exact (ite_eq_right (fun ⟨a, ha, hae⟩ => hdel e he a ha hae)).trans (h.1 e he)
  obtain ⟨huv, hp⟩ := hc.pivotal hη ho
  exact ⟨⟨hU 0, huv⟩, hp, hc.card_contacts⟩

theorem closedChain_iff {U : Finset Site} {u v : Site} {j : ℕ} {x y : Fin j → Site}
    {ω : Config} :
    ω ∈ chainEvent U u v x y ↔
      (∀ e ∈ contacts x y, ω e = false) ∧
        setBonds (contacts x y) true ω ∈ openChainEvent U u v x y := by
  have hj (hs : ∀ e ∈ contacts x y, ω e = false) :
      setBonds (contacts x y) false (setBonds (contacts x y) true ω) = ω := by
    funext e
    by_cases he : e ∈ contacts x y <;> simp [setBonds, he, hs]
  constructor
  · intro h
    have hdel := chain_avoids_deleted h
    have hclosed (e) (he : e ∈ contacts x y) : ω e = false := by
      have hc := (mem_chainEvent.1 h).1.closed e he
      change (if ∃ a ∈ U, a ∈ e.1 then false else ω e) = false at hc
      rwa [ite_eq_right (fun ⟨a, ha, hae⟩ => hdel e he a ha hae)] at hc
    exact ⟨hclosed, fun e he => by simp [setBonds, he], by rwa [hj hclosed]⟩
  · rintro ⟨hclosed, _, h⟩
    rwa [hj hclosed] at h

private theorem openChain_from_pivotal {U : Finset Site} {u v : Site} {j : ℕ} {R : Finset Bond}
    {ω : Config} (huv : v ∈ clusterOff U ω u)
    (hPaths : ∀ p : (openGraph (closeAt U ω)).Walk u v, p.IsPath →
      ∀ e ∈ pivotalBonds (closeAt U ω) u v, e.1 ∈ p.edges)
    (hR : (R : Set Bond) ⊆ pivotalBonds (closeAt U ω) u v) (hcard : R.card = j) :
    ∃ x y : Fin j → Site, contacts x y = R ∧ ω ∈ openChainEvent U u v x y := by
  obtain ⟨p, hp⟩ := (reachable_cluster.2 huv.2).exists_isPath
  obtain ⟨x, y, hxy, hc⟩ := chain_from_path p hp hcard hR (fun e he => hPaths p hp e (hR he))
  have hdel (e) (he : e ∈ R) := open_avoids_deleted (hR he).1
  have hη := setBonds_closeAt hdel false ω
  refine ⟨x, y, hxy, ?_⟩
  change (∀ e ∈ contacts x y, ω e = true) ∧ setBonds (contacts x y) false ω ∈ chainEvent U u v x y
  rw [hxy]
  refine ⟨fun e he => ?_, mem_chainEvent.2 ⟨hη.symm ▸ hc, ?_⟩⟩
  · have h := (hR he).1
    change (if ∃ a ∈ U, a ∈ e.1 then false else ω e) = true at h
    rwa [ite_eq_right (fun ⟨a, ha, hae⟩ => hdel e he a ha hae)] at h
  · intro i
    cases i using Fin.cases with
    | zero => exact huv.1
    | succ i =>
      have he : contact (x i) (y i) ∈ R := by rw [← hxy]; exact mem_contacts.2 ⟨i, rfl⟩
      exact fun hy => hdel _ he _ hy (by rw [contact_val (hc.ne i)]; exact Sym2.mem_mk_right _ _)

private theorem openChain_unique {U : Finset Site} {u v : Site} {j : ℕ}
    {x y x' y' : Fin j → Site} {ω : Config} (hR : contacts x y = contacts x' y')
    (h : ω ∈ openChainEvent U u v x y) (h' : ω ∈ openChainEvent U u v x' y') :
    x = x' ∧ y = y' := by
  have hdel := chain_avoids_deleted h.2
  have hη := setBonds_closeAt hdel false ω
  have hc := (mem_chainEvent.1 h.2).1
  have hc' := (mem_chainEvent.1 h'.2).1
  rw [hη] at hc
  rw [← hR, hη] at hc'
  refine hc.unique hR hc' fun e he => ?_
  change (if ∃ a ∈ U, a ∈ e.1 then false else ω e) = true
  rw [ite_eq_right (fun ⟨a, ha, hae⟩ => hdel e he a ha hae)]
  exact h.1 e he

open Classical in
theorem chain_count (U : Finset Site) (u v : Site) (j : ℕ) (ω : Config)
    (hPaths : v ∈ clusterOff U ω u →
      ∀ p : (openGraph (closeAt U ω)).Walk u v, p.IsPath →
        ∀ e ∈ pivotalBonds (closeAt U ω) u v, e.1 ∈ p.edges) :
    (∑' p : (Fin j → Site) × (Fin j → Site),
      if ω ∈ openChainEvent U u v p.1 p.2 then (1 : ℝ≥0∞) else 0) =
      if v ∈ clusterOff U ω u then ((pivotalDist (closeAt U ω) u v).choose j : ℝ≥0∞) else 0 := by
  by_cases huv : v ∈ clusterOff U ω u
  · rw [ite_eq_left huv]
    let P := (pivotalBonds_finite huv.2).toFinset
    let S : Set ((Fin j → Site) × (Fin j → Site)) := {p | ω ∈ openChainEvent U u v p.1 p.2}
    have hpowers (R : Finset Bond) :
        R ∈ P.powersetCard j ↔ (R : Set Bond) ⊆ pivotalBonds (closeAt U ω) u v ∧ R.card = j := by
      rw [Finset.mem_powersetCard]
      simp only [Finset.subset_iff, Set.Finite.mem_toFinset, Finset.mem_coe, P, Set.subset_def]
    let f (p : S) : P.powersetCard j :=
      ⟨contacts p.1.1 p.1.2, (hpowers _).2 (openChain_pivotal p.2).2⟩
    have hb : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro p q hpq
        exact Subtype.ext (Prod.ext (openChain_unique (congrArg Subtype.val hpq) p.2 q.2).1
          (openChain_unique (congrArg Subtype.val hpq) p.2 q.2).2)
      · intro R
        obtain ⟨x, y, hr, hxy⟩ := openChain_from_pivotal huv (hPaths huv)
          ((hpowers R).1 R.2).1 ((hpowers R).1 R.2).2
        exact ⟨⟨(x, y), hxy⟩, Subtype.ext hr⟩
    calc
      _ = ∑' _ : S, (1 : ℝ≥0∞) := (tsum_subtype S (fun _ => (1 : ℝ≥0∞))).symm
      _ = ∑' _ : P.powersetCard j, (1 : ℝ≥0∞) :=
        ((Equiv.ofBijective f hb).tsum_eq (fun _ => (1 : ℝ≥0∞)))
      _ = _ := by
        rw [tsum_fintype]
        simp [Finset.card_powersetCard, P, pivotalDist, Set.ncard_eq_toFinset_card _ (pivotalBonds_finite huv.2)]
  · rw [ite_eq_right huv]
    have hnone (p : (Fin j → Site) × (Fin j → Site)) : ω ∉ openChainEvent U u v p.1 p.2 :=
      fun hp => huv (openChain_pivotal hp).1
    simp [hnone]

private theorem measurable_connection (a b : Site) :
    MeasurableSet {ω : Config | b ∈ cluster ω a} :=
  Bridge.measurable_cluster a (measurableSet_mem b)

theorem measurable_connectionOff (U : Finset Site) (a b : Site) :
    MeasurableSet {ω : Config | b ∈ clusterOff U ω a} :=
  by
    by_cases ha : a ∈ U
    · simp [clusterOff_of_mem ha]
    · simp only [clusterOff_of_notMem ha]
      change MeasurableSet ((closeAt U) ⁻¹' {ω : Config | b ∈ cluster ω a})
      exact (measurable_connection a b).preimage (measurable_closeAt U)

private theorem measurable_pattern (R : Finset Bond) (b : Bool) :
    MeasurableSet {ω : Config | ∀ e ∈ R, ω e = b} := by
  convert Finset.measurableSet_biInter R (fun e _ =>
    (measurable_pi_apply e) (measurableSet_singleton b)) using 1
  ext ω
  simp

private theorem measurable_chainEvent (U : Finset Site) (u v : Site) {j : ℕ}
    (x y : Fin j → Site) : MeasurableSet (chainEvent U u v x y) := by
  have heq (η : Config) (a b : Site) : cluster η a = cluster η b ↔ b ∈ cluster η a :=
    ⟨fun h => h ▸ mem_cluster_self η b, fun h => (cluster_eq_of_mem h).symm⟩
  have h :
      chainEvent U u v x y =
        {ω | (∀ i : Fin (j + 1), chainTarget x v i ∈ clusterOff U ω (chainRoot u y i)) ∧
          ∀ i k : Fin (j + 1), i ≠ k → chainRoot u y k ∉ cluster (closeAt U ω) (chainRoot u y i)} := by
    ext ω
    change ((∀ i, _ ) ∧ _) ↔ _
    refine and_congr_right ?_
    intro hmem
    have hU (i) : chainRoot u y i ∉ U := (hmem i).1
    change (∀ i k : Fin (j + 1), i ≠ k →
      clusterOff U ω (chainRoot u y i) ≠ clusterOff U ω (chainRoot u y k)) ↔ _
    simp only [clusterOff_of_notMem (hU _), Ne, heq]
  rw [h]
  convert (MeasurableSet.iInter fun i : Fin (j + 1) =>
    measurable_connectionOff U (chainRoot u y i) (chainTarget x v i)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ : i ≠ k =>
        ((measurable_connection (chainRoot u y i) (chainRoot u y k)).preimage
          (measurable_closeAt U)).compl) using 1
  ext ω
  simp

theorem measurable_openChainEvent (U : Finset Site) (u v : Site) {j : ℕ}
    (x y : Fin j → Site) : MeasurableSet (openChainEvent U u v x y) :=
  (measurable_pattern (contacts x y) true).inter
    ((measurable_chainEvent U u v x y).preimage (setBonds_measurable (contacts x y) false))

theorem pivotalDist_measurable (u v : Site) : Measurable (fun ω => pivotalDist ω u v) := by
  have hp : Measurable fun ω => pivotalBonds ω u v := by
    apply Measurable.of_mem
    intro e
    apply measurableSet_setOfPred.mp
    exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
      ((measurable_connection u v).inter
        ((measurable_connection u v).preimage
          (show Measurable (fun ω : Config => Function.update ω e false) by fun_prop)).compl)
  exact measurable_ncard.comp hp

theorem chainEvent_contacts {U : Finset Site} {u v : Site} {j : ℕ}
    {x y : Fin j → Site} {ω : Config} (h : ω ∈ chainEvent U u v x y) :
    (contacts x y).card = j ∧ ∀ i, x i ≠ y i :=
  ⟨(mem_chainEvent.1 h).1.card_contacts, (mem_chainEvent.1 h).1.ne⟩

end Auxiliary107

end Z6
