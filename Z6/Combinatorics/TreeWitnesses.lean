module

public import Z6.Statements.Cluster
public import Z6.External.BK
public import Z6.Combinatorics.ShapeCount
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Tree witnesses
-/

@[expose] public section

namespace Z6
namespace TreeWitnesses

open List

variable {V : Type*} [DecidableEq V]

/-- The undirected edges traversed by a list of vertices. -/
def bonds : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: l => insert s(a, b) (bonds (b :: l))

theorem bonds_cons_cons (a b : V) (l : List V) :
    bonds (a :: b :: l) = insert s(a, b) (bonds (b :: l)) := rfl

theorem mem_bonds {l : List V} {e : Sym2 V} (h : e ∈ bonds l) :
    ∃ a b, e = s(a, b) ∧ a ∈ l ∧ b ∈ l.tail := by
  induction l with
  | nil => simp [bonds] at h
  | cons a t ih =>
    cases t with
    | nil => simp [bonds] at h
    | cons b t =>
      rw [bonds_cons_cons, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact ⟨a, b, rfl, by simp, by simp⟩
      · obtain ⟨c, d, rfl, hc, hd⟩ := ih h
        exact ⟨c, d, rfl, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem b hd⟩

theorem mem_of_mem_bonds {l : List V} {a b : V} (h : s(a, b) ∈ bonds l) : a ∈ l ∧ b ∈ l := by
  obtain ⟨c, d, hcd, hc, hd⟩ := mem_bonds h
  have hd' : d ∈ l := List.mem_of_mem_tail hd
  rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hc, hd'⟩
  · exact ⟨hd', hc⟩

theorem bonds_append (l₁ : List V) (v : V) (l₂ : List V) :
    bonds (l₁ ++ v :: l₂) = bonds (l₁ ++ [v]) ∪ bonds (v :: l₂) := by
  induction l₁ with
  | nil => simp [bonds]
  | cons a t ih =>
    cases t with
    | nil => simp [bonds]
    | cons b t =>
      simp only [List.cons_append, bonds_cons_cons] at ih ⊢
      rw [ih]
      ext e
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto

theorem bonds_chain {R : V → V → Prop} {l : List V} (h : l.IsChain R) {e : Sym2 V}
    (he : e ∈ bonds l) : ∃ a b, e = s(a, b) ∧ R a b := by
  induction l with
  | nil => simp [bonds] at he
  | cons a t ih =>
    cases t with
    | nil => simp [bonds] at he
    | cons b t =>
      rw [bonds_cons_cons, Finset.mem_insert] at he
      rw [List.isChain_cons_cons] at h
      rcases he with rfl | he
      · exact ⟨a, b, rfl, h.1⟩
      · exact ih h.2 he

theorem bonds_disjoint_split {R : V → V → Prop} (hR : ∀ a b, R a b → a ≠ b) {l₁ l₂ : List V}
    {v : V} (hc : (l₁ ++ v :: l₂).IsChain R) (hn : (l₁ ++ v :: l₂).Nodup) :
    Disjoint (bonds (l₁ ++ [v])) (bonds (v :: l₂)) := by
  rw [List.isChain_split] at hc
  have key : ∀ x, x ∈ l₁ ++ [v] → x ∈ v :: l₂ → x = v := by
    intro x h1 h2
    rcases List.mem_append.1 h1 with h1 | h1
    · exfalso
      have : Nodup (l₁ ++ v :: l₂) := hn
      rw [List.nodup_append'] at this
      exact (List.disjoint_iff_ne.1 this.2.2) x h1 x h2 rfl
    · simpa using h1
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨a, b, rfl, hab⟩ := bonds_chain hc.1 h1
  obtain ⟨ha1, hb1⟩ := mem_of_mem_bonds h1
  obtain ⟨ha2, hb2⟩ := mem_of_mem_bonds h2
  exact hR a b hab ((key a ha1 ha2).trans (key b hb1 hb2).symm)

theorem mem_of_mem_bonds' {l : List V} {e : Sym2 V} (h : e ∈ bonds l) {a : V} (ha : a ∈ e) :
    a ∈ l := by
  obtain ⟨c, d, rfl, hc, hd⟩ := mem_bonds h
  rcases Sym2.mem_iff.1 ha with rfl | rfl
  · exact hc
  · exact List.mem_of_mem_tail hd

theorem disjoint_bonds_of_offtree {Q : List V} {U : Finset V} {S : Finset (Sym2 V)}
    (hQ : ∀ x ∈ Q.tail, x ∉ U) (hS : ∀ e ∈ S, ∀ a ∈ e, a ∈ U) : Disjoint (bonds Q) S := by
  rw [Finset.disjoint_left]
  intro e he heS
  obtain ⟨a, b, rfl, -, hb⟩ := mem_bonds he
  exact hQ b hb (hS _ heS b (Sym2.mem_mk_right a b))

theorem split_facts {R : V → V → Prop} (hR : ∀ a b, R a b → a ≠ b) {p p1 p2 : List V} {v r : V}
    (hp : p = p1 ++ v :: p2) (hh : p.head? = some r) (hc : p.IsChain R) (hn : p.Nodup) :
    (p1 ++ [v]).head? = some r ∧ (p1 ++ [v]).IsChain R ∧ (p1 ++ [v]).Nodup ∧
      (p1 ++ [v]).getLast? = some v ∧ (v :: p2).head? = some v ∧ (v :: p2).IsChain R ∧
      (v :: p2).Nodup ∧ (v :: p2).getLast? = p.getLast? ∧
      Disjoint (bonds (p1 ++ [v])) (bonds (v :: p2)) ∧
      bonds p = bonds (p1 ++ [v]) ∪ bonds (v :: p2) := by
  subst hp
  have hc' := List.isChain_split.1 hc
  refine ⟨?_, hc'.1, ?_, by simp, rfl, hc'.2, ?_, (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v p2)).symm, bonds_disjoint_split hR hc hn,
    bonds_append _ _ _⟩
  · cases p1 with
    | nil => simpa using hh
    | cons a t => simpa using hh
  · exact hn.sublist (by simp)
  · exact hn.sublist (by simp)

inductive DT (α V : Type*) where
  | leaf (a : α) (p : List V) : DT α V
  | node (p : List V) (l r : DT α V) : DT α V

variable {α : Type*} [DecidableEq α]

namespace DT

def leaves : DT α V → Finset α
  | leaf a _ => {a}
  | node _ l r => l.leaves ∪ r.leaves

def verts : DT α V → Finset V
  | leaf _ p => p.toFinset
  | node p l r => p.toFinset ∪ l.verts ∪ r.verts

def bnds : DT α V → Finset (Sym2 V)
  | leaf _ p => bonds p
  | node p l r => bonds p ∪ l.bnds ∪ r.bnds

def hier : DT α V → Finset (Finset α)
  | leaf a _ => {{a}}
  | node _ l r => insert (l.leaves ∪ r.leaves) (l.hier ∪ r.hier)

def Valid (R : V → V → Prop) (y : α → V) : DT α V → V → Prop
  | leaf a p, r => p.head? = some r ∧ p.IsChain R ∧ p.Nodup ∧ p.getLast? = some (y a)
  | node p l r', r => p.head? = some r ∧ p.IsChain R ∧ p.Nodup ∧
      ∃ w, p.getLast? = some w ∧ Valid R y l w ∧ Valid R y r' w ∧
        Disjoint l.leaves r'.leaves ∧ Disjoint (bonds p) l.bnds ∧ Disjoint (bonds p) r'.bnds ∧
        Disjoint l.bnds r'.bnds

omit [DecidableEq α] in
theorem bnds_endpoints (T : DT α V) : ∀ e ∈ T.bnds, ∀ a ∈ e, a ∈ T.verts := by
  induction T with
  | leaf a p =>
    intro e he x hx
    exact List.mem_toFinset.2 (mem_of_mem_bonds' he hx)
  | node p l r ihl ihr =>
    intro e he x hx
    simp only [bnds, verts, Finset.mem_union] at he ⊢
    rcases he with (he | he) | he
    · exact Or.inl (Or.inl (List.mem_toFinset.2 (mem_of_mem_bonds' he hx)))
    · exact Or.inl (Or.inr (ihl e he x hx))
    · exact Or.inr (ihr e he x hx)

theorem graft {R : V → V → Prop} {y : α → V} (hR : ∀ a b, R a b → a ≠ b) :
    ∀ (T : DT α V) (r v : V) (j : α) (Q : List V),
      Valid R y T r → v ∈ T.verts → j ∉ T.leaves → Q.head? = some v → Q.IsChain R → Q.Nodup →
      Q.getLast? = some (y j) → (∀ x ∈ Q.tail, x ∉ T.verts) →
      ∃ T' : DT α V, Valid R y T' r ∧ T'.leaves = insert j T.leaves ∧ T.verts ⊆ T'.verts ∧
        T'.bnds ⊆ T.bnds ∪ bonds Q := by
  intro T
  induction T with
  | leaf a p =>
    intro r v j Q hV hv hj hQh hQc hQn hQl hQt
    obtain ⟨hh, hc, hn, hl⟩ := hV
    have hvp : v ∈ p := List.mem_toFinset.1 hv
    obtain ⟨p1, p2, hp⟩ := List.append_of_mem hvp
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := split_facts hR hp hh hc hn
    have hQT : Disjoint (bonds Q) (bonds p) :=
      disjoint_bonds_of_offtree (U := (leaf a p).verts) hQt (DT.bnds_endpoints (leaf a p))
    rw [f10, Finset.disjoint_union_right] at hQT
    refine ⟨node (p1 ++ [v]) (leaf a (v :: p2)) (leaf j Q), ?_, ?_, ?_, ?_⟩
    · refine ⟨f1, f2, f3, v, f4, ⟨f5, f6, f7, f8.trans hl⟩, ⟨hQh, hQc, hQn, hQl⟩, ?_, f9,
        hQT.1.symm, hQT.2.symm⟩
      exact Finset.disjoint_singleton.2 (fun h => hj (by simp [leaves, h]))
    · show ({a} : Finset α) ∪ {j} = insert j {a}
      rw [Finset.insert_eq, Finset.union_comm]
    · intro x hx
      have hx' : x ∈ p1 ++ v :: p2 := hp ▸ List.mem_toFinset.1 hx
      simp only [verts, List.mem_toFinset, Finset.mem_union]
      simp only [List.mem_append, List.mem_cons] at hx' ⊢
      tauto
    · show (bonds (p1 ++ [v]) ∪ bonds (v :: p2)) ∪ bonds Q ⊆ bonds p ∪ bonds Q
      rw [f10]
  | node p l r' ihl ihr =>
    intro r v j Q hV hv hj hQh hQc hQn hQl hQt
    obtain ⟨hh, hc, hn, w, hw, hVl, hVr, hdl, hdp1, hdp2, hdb⟩ := hV
    have hQT : Disjoint (bonds Q) (bonds p ∪ l.bnds ∪ r'.bnds) :=
      disjoint_bonds_of_offtree (U := (node p l r').verts) hQt (DT.bnds_endpoints (node p l r'))
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at hQT
    simp only [leaves, Finset.mem_union, not_or] at hj
    obtain ⟨hjl, hjr⟩ := hj
    simp only [verts, Finset.mem_union] at hv
    by_cases hvp : v ∈ p
    · obtain ⟨p1, p2, hp⟩ := List.append_of_mem hvp
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := split_facts hR hp hh hc hn
      have hsub : bonds (v :: p2) ⊆ bonds p := by rw [f10]; exact Finset.subset_union_right
      have hsub1 : bonds (p1 ++ [v]) ⊆ bonds p := by rw [f10]; exact Finset.subset_union_left
      refine ⟨node (p1 ++ [v]) (node (v :: p2) l r') (leaf j Q), ?_, ?_, ?_, ?_⟩
      · refine ⟨f1, f2, f3, v, f4, ⟨f5, f6, f7, w, f8.trans hw, hVl, hVr, hdl,
          Finset.disjoint_of_subset_left hsub hdp1, Finset.disjoint_of_subset_left hsub hdp2,
          hdb⟩, ⟨hQh, hQc, hQn, hQl⟩, ?_, ?_, ?_, ?_⟩
        · exact Finset.disjoint_singleton_right.2 (by simp only [leaves, Finset.mem_union, not_or]; exact ⟨hjl, hjr⟩)
        · show Disjoint (bonds (p1 ++ [v])) (bonds (v :: p2) ∪ l.bnds ∪ r'.bnds)
          rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨f9, Finset.disjoint_of_subset_left hsub1 hdp1⟩,
            Finset.disjoint_of_subset_left hsub1 hdp2⟩
        · exact (Finset.disjoint_of_subset_right hsub1 hQT.1.1).symm
        · show Disjoint (bonds (v :: p2) ∪ l.bnds ∪ r'.bnds) (bonds Q)
          rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
          exact ⟨⟨(Finset.disjoint_of_subset_right hsub hQT.1.1).symm, hQT.1.2.symm⟩,
            hQT.2.symm⟩
      · show (l.leaves ∪ r'.leaves) ∪ {j} = insert j (l.leaves ∪ r'.leaves)
        rw [Finset.insert_eq, Finset.union_comm]
      · intro x hx
        simp only [verts, Finset.mem_union, List.mem_toFinset] at hx ⊢
        have hx' : x ∈ p → x ∈ p1 ++ [v] ∨ x ∈ v :: p2 := by
          intro h
          rw [hp] at h
          simp only [List.mem_append, List.mem_cons] at h ⊢
          tauto
        rcases hx with (hx | hx) | hx
        · rcases hx' hx with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inl (Or.inr hx)))
        · exact Or.inl (Or.inr (Or.inr hx))
      · show (bonds (p1 ++ [v]) ∪ (bonds (v :: p2) ∪ l.bnds ∪ r'.bnds)) ∪ bonds Q ⊆
          (bonds p ∪ l.bnds ∪ r'.bnds) ∪ bonds Q
        rw [f10]
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        tauto
    · rcases hv with (hv | hv) | hv
      · exact absurd (List.mem_toFinset.1 hv) hvp
      · obtain ⟨l', hVl', hll, hvl, hbl⟩ := ihl w v j Q hVl hv hjl hQh hQc hQn hQl
          (fun x hx hx' => hQt x hx (by
            simp only [verts, Finset.mem_union]; exact Or.inl (Or.inr hx')))
        refine ⟨node p l' r', ⟨hh, hc, hn, w, hw, hVl', hVr, ?_, ?_, hdp2, ?_⟩, ?_, ?_, ?_⟩
        · rw [hll]
          exact Finset.disjoint_insert_left.2 ⟨hjr, hdl⟩
        · exact Finset.disjoint_of_subset_right hbl
            (Finset.disjoint_union_right.2 ⟨hdp1, hQT.1.1.symm⟩)
        · exact Finset.disjoint_of_subset_left hbl
            (Finset.disjoint_union_left.2 ⟨hdb, hQT.2⟩)
        · show l'.leaves ∪ r'.leaves = insert j (l.leaves ∪ r'.leaves)
          rw [hll, Finset.insert_union]
        · exact Finset.union_subset_union (Finset.union_subset_union subset_rfl hvl) subset_rfl
        · show bonds p ∪ l'.bnds ∪ r'.bnds ⊆ (bonds p ∪ l.bnds ∪ r'.bnds) ∪ bonds Q
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with (hx | hx) | hx
          · tauto
          · have := hbl hx
            simp only [Finset.mem_union] at this
            tauto
          · tauto
      · obtain ⟨r2, hVr', hlr, hvr, hbr⟩ := ihr w v j Q hVr hv hjr hQh hQc hQn hQl
          (fun x hx hx' => hQt x hx (by
            simp only [verts, Finset.mem_union]; exact Or.inr hx'))
        refine ⟨node p l r2, ⟨hh, hc, hn, w, hw, hVl, hVr', ?_, hdp1, ?_, ?_⟩, ?_, ?_, ?_⟩
        · rw [hlr]
          exact Finset.disjoint_insert_right.2 ⟨hjl, hdl⟩
        · exact Finset.disjoint_of_subset_right hbr
            (Finset.disjoint_union_right.2 ⟨hdp2, hQT.1.1.symm⟩)
        · exact Finset.disjoint_of_subset_right hbr
            (Finset.disjoint_union_right.2 ⟨hdb, hQT.1.2.symm⟩)
        · show l.leaves ∪ r2.leaves = insert j (l.leaves ∪ r'.leaves)
          rw [hlr, Finset.union_insert]
        · exact Finset.union_subset_union subset_rfl hvr
        · show bonds p ∪ l.bnds ∪ r2.bnds ⊆ (bonds p ∪ l.bnds ∪ r'.bnds) ∪ bonds Q
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with (hx | hx) | hx
          · tauto
          · tauto
          · have := hbr hx
            simp only [Finset.mem_union] at this
            tauto

end DT

/-- Sites of the lattice. -/
abbrev Site : Type := Fin 6 → ℤ

/-- Adjacency in the open subgraph of `ω`: an open bond joins `a` and `b`. -/
def adj (ω : Bond → Bool) (a b : Site) : Prop :=
  ∃ h : a ≠ b, ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true

theorem adj_ne {ω : Bond → Bool} {a b : Site} (h : adj ω a b) : a ≠ b := h.1

theorem adj_symm {ω : Bond → Bool} {a b : Site} (h : adj ω a b) : adj ω b a := by
  obtain ⟨hne, h⟩ := h
  refine ⟨hne.symm, ?_⟩
  have : (⟨s(b, a), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ : Bond) =
      ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext Sym2.eq_swap
  rw [this]
  exact h

theorem mem_cluster_iff {ω : Bond → Bool} {x y : Site} :
    y ∈ cluster ω x ↔ Relation.ReflTransGen (adj ω) x y := Iff.rfl

/-- The open subgraph of a configuration. -/
def openGraph (ω : Bond → Bool) : SimpleGraph Site where
  Adj := adj ω
  symm := ⟨fun _ _ h => adj_symm h⟩
  loopless := ⟨fun _ h => adj_ne h rfl⟩

theorem exists_chain {ω : Bond → Bool} {u v : Site} (h : v ∈ cluster ω u) :
    ∃ L : List Site, L.IsChain (adj ω) ∧ L.Nodup ∧ L.head? = some u ∧ L.getLast? = some v := by
  have hr : (openGraph ω).Reachable u v := (SimpleGraph.reachable_iff_reflTransGen (G := openGraph ω) u v).2 h
  obtain ⟨p, hp⟩ := hr.exists_isPath
  refine ⟨p.support, p.isChain_adj_support, hp.support_nodup, ?_, ?_⟩
  · rw [← p.cons_tail_support]
    rfl
  · rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support]

theorem exists_chain_rev {ω : Bond → Bool} {u v : Site} (h : v ∈ cluster ω u) :
    ∃ L : List Site, L.IsChain (adj ω) ∧ L.Nodup ∧ L.head? = some v ∧ L.getLast? = some u := by
  obtain ⟨L, hc, hn, hh, hl⟩ := exists_chain h
  refine ⟨L.reverse, List.isChain_reverse.2 (hc.imp fun _ _ h => adj_symm h),
    List.nodup_reverse.2 hn, ?_, ?_⟩
  · rw [List.head?_reverse]
    exact hl
  · rw [List.getLast?_reverse]
    exact hh

theorem exists_first_hit {U : Finset Site} :
    ∀ L : List Site, (∃ a ∈ L, a ∈ U) → ∃ L1 v L2, L = L1 ++ v :: L2 ∧ v ∈ U ∧ ∀ a ∈ L1, a ∉ U
  | [], ⟨a, ha, _⟩ => absurd ha (List.not_mem_nil)
  | a :: t, ⟨b, hb, hbU⟩ => by
    by_cases haU : a ∈ U
    · exact ⟨[], a, t, rfl, haU, by simp⟩
    · have hbt : b ∈ t := by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact absurd hbU haU
        · exact hb
      obtain ⟨L1, v, L2, hL, hv, hL1⟩ := exists_first_hit t ⟨b, hbt, hbU⟩
      refine ⟨a :: L1, v, L2, by rw [hL]; rfl, hv, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact haU
      · exact hL1 x hx

theorem DT.root_mem_verts {ω : Bond → Bool} {k : ℕ} {y : Fin k → Site} :
    ∀ (T : DT (Fin k) Site) (r : Site), DT.Valid (adj ω) y T r → r ∈ T.verts
  | DT.leaf _ p, _, h => List.mem_toFinset.2 (List.mem_of_mem_head? h.1)
  | DT.node p _ _, _, h => by
    simp only [DT.verts, Finset.mem_union]
    exact Or.inl (Or.inl (List.mem_toFinset.2 (List.mem_of_mem_head? h.1)))

theorem exists_tree {ω : Bond → Bool} {r : Site} {k : ℕ} {y : Fin k → Site}
    (hy : ∀ i, y i ∈ cluster ω r) (S : Finset (Fin k)) (hS : S.Nonempty) :
    ∃ T : DT (Fin k) Site, DT.Valid (adj ω) y T r ∧ T.leaves = S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert j S hj ih =>
    by_cases hSe : S = ∅
    · subst hSe
      obtain ⟨L, hc, hn, hh, hl⟩ := exists_chain (hy j)
      exact ⟨DT.leaf j L, ⟨hh, hc, hn, hl⟩, by simp [DT.leaves]⟩
    · obtain ⟨T, hT, hTl⟩ := ih (Finset.nonempty_iff_ne_empty.2 hSe)
      obtain ⟨M, hc, hn, hh, hl⟩ := exists_chain_rev (hy j)
      have hrM : r ∈ M := List.mem_of_mem_getLast? hl
      obtain ⟨L1, v, L2, hM, hv, hL1⟩ :=
        exists_first_hit (U := T.verts) M ⟨r, hrM, DT.root_mem_verts T r hT⟩
      subst hM
      have hc' := (List.isChain_split.1 hc).1
      obtain ⟨T', hT', hT'l, -, -⟩ := DT.graft (y := y) (fun a b h => adj_ne h) T r v j
        (L1 ++ [v]).reverse hT hv (by rw [hTl]; exact hj) (by simp)
        (List.isChain_reverse.2 (hc'.imp fun _ _ h => adj_symm h))
        (List.nodup_reverse.2 (hn.sublist (by simp)))
        (by
          rw [List.getLast?_reverse]
          cases L1 with
          | nil => simpa using hh
          | cons a t => simpa using hh)
        (by
          intro x hx
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.tail_cons] at hx
          exact hL1 x (List.mem_reverse.1 hx))
      exact ⟨T', hT', by rw [hT'l, hTl]⟩

section Rel

variable {R : V → V → Prop} {y : α → V}

omit [DecidableEq V] in
theorem DT.leaves_nonempty (T : DT α V) : T.leaves.Nonempty := by
  induction T with
  | leaf a p => exact ⟨a, Finset.mem_singleton_self a⟩
  | node p l r ihl ihr =>
    obtain ⟨x, hx⟩ := ihl
    exact ⟨x, Finset.mem_union_left _ hx⟩

omit [DecidableEq V] in
theorem DT.hier_sub (T : DT α V) : ∀ A ∈ T.hier, A ⊆ T.leaves ∧ A.Nonempty := by
  induction T with
  | leaf a p =>
    intro A hA
    have : A = {a} := Finset.mem_singleton.1 hA
    subst this
    exact ⟨subset_rfl, ⟨a, Finset.mem_singleton_self a⟩⟩
  | node p l r ihl ihr =>
    intro A hA
    simp only [DT.hier, Finset.mem_insert, Finset.mem_union] at hA
    rcases hA with rfl | hA | hA
    · exact ⟨subset_rfl, (DT.leaves_nonempty (DT.node p l r))⟩
    · exact ⟨(ihl A hA).1.trans Finset.subset_union_left, (ihl A hA).2⟩
    · exact ⟨(ihr A hA).1.trans Finset.subset_union_right, (ihr A hA).2⟩

omit [DecidableEq V] in
theorem DT.leaves_mem_hier (T : DT α V) : T.leaves ∈ T.hier := by
  cases T with
  | leaf a p => exact Finset.mem_singleton_self _
  | node p l r => exact Finset.mem_insert_self _ _

omit [DecidableEq V] in
theorem DT.singleton_mem_hier (T : DT α V) : ∀ i ∈ T.leaves, ({i} : Finset α) ∈ T.hier := by
  induction T with
  | leaf a p =>
    intro i hi
    have : i = a := Finset.mem_singleton.1 hi
    subst this
    exact Finset.mem_singleton_self _
  | node p l r ihl ihr =>
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl i hi))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihr i hi))

theorem exists_merge {β : Type*} {S Sl : Finset α} {Hl Hr : Finset (Finset α)}
    (hS : ∀ A ∈ Hl ∪ Hr, A ≠ S) (hl : ∀ A ∈ Hl, A ⊆ Sl) (hr : ∀ A ∈ Hr, ¬ A ⊆ Sl)
    (c : β) (fl fr : Finset α → β) :
    ∃ f : Finset α → β, f S = c ∧ (∀ A ∈ Hl, f A = fl A) ∧ (∀ A ∈ Hr, f A = fr A) := by
  classical
  refine ⟨fun A => if A = S then c else if A ⊆ Sl then fl A else fr A, by simp, ?_, ?_⟩
  · intro A hA
    simp [hS A (Finset.mem_union_left _ hA), hl A hA]
  · intro A hA
    simp [hS A (Finset.mem_union_right _ hA), hr A hA]

structure Rel (R : V → V → Prop) (y : α → V) (T : DT α V) (r : V) (z t : Finset α → V)
    (F : Finset α → Finset (Sym2 V)) : Prop where
  single : ∀ i ∈ T.leaves, z {i} = y i
  top : t T.leaves = r
  parent : ∀ A ∈ T.hier, ∀ B ∈ T.hier, A ⊂ B → (∀ C ∈ T.hier, ¬ (A ⊂ C ∧ C ⊂ B)) → t A = z B
  path : ∀ A ∈ T.hier, ∃ p : List V, p.IsChain R ∧ p.head? = some (t A) ∧
    p.getLast? = some (z A) ∧ bonds p = F A
  sub : ∀ A ∈ T.hier, F A ⊆ T.bnds
  disj : ∀ A ∈ T.hier, ∀ B ∈ T.hier, A ≠ B → Disjoint (F A) (F B)

theorem DT.rel : ∀ (T : DT α V) (r : V), DT.Valid R y T r →
    ∃ (z t : Finset α → V) (F : Finset α → Finset (Sym2 V)), Rel R y T r z t F := by
  intro T
  induction T with
  | leaf a p =>
    intro r hV
    obtain ⟨hh, hc, hn, hl⟩ := hV
    refine ⟨fun _ => y a, fun _ => r, fun _ => bonds p, ?_⟩
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have : i = a := Finset.mem_singleton.1 hi
      subst this
      rfl
    · intro A hA B hB hAB
      have h1 : A = {a} := Finset.mem_singleton.1 hA
      have h2 : B = {a} := Finset.mem_singleton.1 hB
      exact absurd (h1.trans h2.symm) (ne_of_lt hAB)
    · intro A _
      exact ⟨p, hc, hh, hl, rfl⟩
    · intro A _
      exact subset_rfl
    · intro A hA B hB hAB
      have h1 : A = {a} := Finset.mem_singleton.1 hA
      have h2 : B = {a} := Finset.mem_singleton.1 hB
      exact absurd (h1.trans h2.symm) hAB
  | node p l r' ihl ihr =>
    intro r hV
    obtain ⟨hh, hc, hn, w, hw, hVl, hVr, hdl, hdp1, hdp2, hdb⟩ := hV
    obtain ⟨zl, tl, Fl, relL⟩ := ihl w hVl
    obtain ⟨zr, tr, Fr, relR⟩ := ihr w hVr
    have hlne := DT.leaves_nonempty l
    have hrne := DT.leaves_nonempty r'
    -- facts about the members
    have hSl : ∀ A ∈ l.hier, A ⊆ l.leaves ∧ A.Nonempty := DT.hier_sub l
    have hSr : ∀ A ∈ r'.hier, A ⊆ r'.leaves ∧ A.Nonempty := DT.hier_sub r'
    have hneS : ∀ A ⊆ l.leaves, A ≠ l.leaves ∪ r'.leaves := by
      intro A hA e
      obtain ⟨x, hx⟩ := hrne
      have : x ∈ A := e ▸ Finset.mem_union_right _ hx
      exact Finset.disjoint_left.1 hdl (hA this) hx
    have hneS' : ∀ A ⊆ r'.leaves, A ≠ l.leaves ∪ r'.leaves := by
      intro A hA e
      obtain ⟨x, hx⟩ := hlne
      have : x ∈ A := e ▸ Finset.mem_union_left _ hx
      exact Finset.disjoint_left.1 hdl hx (hA this)
    have hnot : ∀ A ∈ r'.hier, ¬ A ⊆ l.leaves := by
      intro A hA h
      obtain ⟨x, hx⟩ := (hSr A hA).2
      exact Finset.disjoint_left.1 hdl (h hx) ((hSr A hA).1 hx)
    have hS : ∀ A ∈ l.hier ∪ r'.hier, A ≠ l.leaves ∪ r'.leaves := by
      intro A hA
      rcases Finset.mem_union.1 hA with hA | hA
      · exact hneS A (hSl A hA).1
      · exact hneS' A (hSr A hA).1
    obtain ⟨z, hzS, hzl, hzr⟩ := exists_merge hS (fun A hA => (hSl A hA).1) hnot w zl zr
    obtain ⟨t, htS, htl, htr⟩ := exists_merge hS (fun A hA => (hSl A hA).1) hnot r tl tr
    obtain ⟨F, hFS, hFl, hFr⟩ := exists_merge hS (fun A hA => (hSl A hA).1) hnot (bonds p) Fl Fr
    refine ⟨z, t, F, ?_⟩
    have hsubL : ∀ A ∈ l.hier, F A ⊆ l.bnds := fun A hA => (hFl A hA) ▸ relL.sub A hA
    have hsubR : ∀ A ∈ r'.hier, F A ⊆ r'.bnds := fun A hA => (hFr A hA) ▸ relR.sub A hA
    have hSL : ∀ B ∈ l.hier, Disjoint (F (l.leaves ∪ r'.leaves)) (F B) := fun B hB => by
      rw [hFS]; exact Finset.disjoint_of_subset_right (hsubL B hB) hdp1
    have hSR : ∀ B ∈ r'.hier, Disjoint (F (l.leaves ∪ r'.leaves)) (F B) := fun B hB => by
      rw [hFS]; exact Finset.disjoint_of_subset_right (hsubR B hB) hdp2
    have hLR : ∀ A ∈ l.hier, ∀ B ∈ r'.hier, Disjoint (F A) (F B) := fun A hA B hB =>
      Finset.disjoint_of_subset_left (hsubL A hA)
        (Finset.disjoint_of_subset_right (hsubR B hB) hdb)
    have hmemL : ∀ A ∈ l.hier, A ∈ (DT.node p l r').hier := fun A hA =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hA)
    have hmemR : ∀ A ∈ r'.hier, A ∈ (DT.node p l r').hier := fun A hA =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ hA)
    refine ⟨?_, htS, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.1 hi with hi | hi
      · rw [hzl _ (DT.singleton_mem_hier l i hi)]
        exact relL.single i hi
      · rw [hzr _ (DT.singleton_mem_hier r' i hi)]
        exact relR.single i hi
    · intro A hA B hB hAB hmin
      have hBsub : B ⊆ l.leaves ∪ r'.leaves := (DT.hier_sub (DT.node p l r') B hB).1
      have hA' := hA
      have hB' := hB
      simp only [DT.hier, Finset.mem_insert, Finset.mem_union] at hA' hB'
      rcases hA' with rfl | hA' | hA'
      · exact absurd (hAB.trans_le hBsub) (lt_irrefl _)
      · rcases hB' with rfl | hB' | hB'
        · have hAe : A = l.leaves := by
            by_contra hne
            exact hmin l.leaves (hmemL _ (DT.leaves_mem_hier l))
              ⟨Finset.ssubset_iff_subset_ne.2 ⟨(hSl A hA').1, hne⟩,
                Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, hneS _ subset_rfl⟩⟩
          subst hAe
          rw [htl _ (DT.leaves_mem_hier l), hzS]
          exact relL.top
        · rw [htl A hA', hzl B hB']
          exact relL.parent A hA' B hB' hAB (fun C hC => hmin C (hmemL C hC))
        · exfalso
          obtain ⟨x, hx⟩ := (hSl A hA').2
          exact Finset.disjoint_left.1 hdl ((hSl A hA').1 hx) ((hSr B hB').1 (hAB.subset hx))
      · rcases hB' with rfl | hB' | hB'
        · have hAe : A = r'.leaves := by
            by_contra hne
            exact hmin r'.leaves (hmemR _ (DT.leaves_mem_hier r'))
              ⟨Finset.ssubset_iff_subset_ne.2 ⟨(hSr A hA').1, hne⟩,
                Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, hneS' _ subset_rfl⟩⟩
          subst hAe
          rw [htr _ (DT.leaves_mem_hier r'), hzS]
          exact relR.top
        · exfalso
          obtain ⟨x, hx⟩ := (hSr A hA').2
          exact Finset.disjoint_left.1 hdl ((hSl B hB').1 (hAB.subset hx)) ((hSr A hA').1 hx)
        · rw [htr A hA', hzr B hB']
          exact relR.parent A hA' B hB' hAB (fun C hC => hmin C (hmemR C hC))
    · intro A hA
      have hA' := hA
      simp only [DT.hier, Finset.mem_insert, Finset.mem_union] at hA'
      rcases hA' with rfl | hA' | hA'
      · rw [htS, hzS, hFS]
        exact ⟨p, hc, hh, hw, rfl⟩
      · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := relL.path A hA'
        rw [htl A hA', hzl A hA', hFl A hA']
        exact ⟨q, hq1, hq2, hq3, hq4⟩
      · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := relR.path A hA'
        rw [htr A hA', hzr A hA', hFr A hA']
        exact ⟨q, hq1, hq2, hq3, hq4⟩
    · intro A hA
      have hA' := hA
      simp only [DT.hier, Finset.mem_insert, Finset.mem_union] at hA'
      rcases hA' with rfl | hA' | hA'
      · rw [hFS]
        exact Finset.subset_union_left.trans Finset.subset_union_left
      · exact (hsubL A hA').trans (Finset.subset_union_right.trans Finset.subset_union_left)
      · exact (hsubR A hA').trans Finset.subset_union_right
    · intro A hA B hB hAB
      have hA' := hA
      have hB' := hB
      simp only [DT.hier, Finset.mem_insert, Finset.mem_union] at hA' hB'
      rcases hA' with rfl | hA' | hA' <;> rcases hB' with rfl | hB' | hB'
      · exact absurd rfl hAB
      · exact hSL B hB'
      · exact hSR B hB'
      · exact (hSL A hA').symm
      · rw [hFl A hA', hFl B hB']
        exact relL.disj A hA' B hB' hAB
      · exact hLR A hA' B hB'
      · exact (hSR A hA').symm
      · exact (hLR B hB' A hA').symm
      · rw [hFr A hA', hFr B hB']
        exact relR.disj A hA' B hB' hAB

theorem DT.hier_mem : ∀ (T : DT α V) (r : V), DT.Valid R y T r →
    T.hier ∈ ShapeCount.hierSet T.leaves := by
  intro T
  induction T with
  | leaf a p =>
    intro r _
    refine ShapeCount.mem_hierSet.2 ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      have : i = a := Finset.mem_singleton.1 hi
      subst this
      exact Finset.mem_singleton_self _
    · exact Finset.mem_singleton_self _
    · intro A hA
      have : A = {a} := Finset.mem_singleton.1 hA
      subst this
      exact subset_rfl
    · intro A hA
      have : A = {a} := Finset.mem_singleton.1 hA
      subst this
      exact ⟨a, Finset.mem_singleton_self a⟩
    · intro A hA B hB
      have h1 : A = {a} := Finset.mem_singleton.1 hA
      have h2 : B = {a} := Finset.mem_singleton.1 hB
      subst h1
      subst h2
      exact Or.inl subset_rfl
    · simp [DT.hier, DT.leaves]
  | node p l r' ihl ihr =>
    intro r hV
    obtain ⟨-, -, -, w, -, hVl, hVr, hdl, -⟩ := hV
    have h1 := ihl w hVl
    have h2 := ihr w hVr
    have hsd : (l.leaves ∪ r'.leaves) \ l.leaves = r'.leaves := Finset.union_sdiff_cancel_left hdl
    rw [← hsd] at h2
    have := ShapeCount.compose_mem (S := l.leaves ∪ r'.leaves) (A := l.leaves)
      Finset.subset_union_left (DT.leaves_nonempty l) (by rw [hsd]; exact DT.leaves_nonempty r')
      h1 h2
    rw [ShapeCount.compose_eq] at this
    exact this

theorem chain_cluster {ω η : Bond → Bool} :
    ∀ (q : List Site) (a b : Site), q.IsChain (adj ω) → q.head? = some a → q.getLast? = some b →
      (∀ x y, s(x, y) ∈ bonds q → adj η x y) → b ∈ cluster η a := by
  intro q
  induction q with
  | nil => intro a b _ h; simp at h
  | cons a0 t ih =>
    intro a b hc hh hl hη
    have ha : a0 = a := by simpa using hh
    subst ha
    cases t with
    | nil =>
      have : a0 = b := by simpa using hl
      subst this
      exact Relation.ReflTransGen.refl
    | cons c t' =>
      rw [List.isChain_cons_cons] at hc
      have hstep : adj η a0 c := hη a0 c (by rw [bonds_cons_cons]; exact Finset.mem_insert_self _ _)
      have hrest := ih c b hc.2 rfl (by simpa using hl) (fun x y hxy => hη x y (by
        rw [bonds_cons_cons]; exact Finset.mem_insert_of_mem hxy))
      exact Relation.ReflTransGen.head hstep hrest

theorem adj_of_mem_bonds {ω : Bond → Bool} {q : List Site} (hq : q.IsChain (adj ω)) {x y : Site}
    (h : s(x, y) ∈ bonds q) : adj ω x y := by
  obtain ⟨a, b, hab, hadj⟩ := bonds_chain hq h
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact adj_symm hadj

end Rel

/-- Bond-level adjacency data: a Finset of bonds, as a `Finset Bond`. -/
noncomputable def toBonds (F : Finset (Sym2 Site)) : Finset Bond := by
  classical
  exact F.subtype (fun e => ¬ e.IsDiag)

theorem mem_toBonds {F : Finset (Sym2 Site)} {e : Bond} : e ∈ toBonds F ↔ e.1 ∈ F := by
  classical
  unfold toBonds
  exact Finset.mem_subtype

end TreeWitnesses

open TreeWitnesses in
/-- Let the root `r` and `k ≥ 1` marks `y i` lie in one open cluster of `ω`.

* every edge `A` has a bond set `F A` of open bonds of `ω` that alone connects `t A` to `z A`
(opening all bonds of `F A` in any configuration connects them);
* the bond sets of distinct edges are disjoint (disjoint open witnesses).

The tree is the union of open simple paths from the marks, each cut at its first contact with the
previously built tree, so it is minimal in the sense that every leaf is a mark. -/
theorem tree_witnesses {k : ℕ} (hk : 1 ≤ k) {ω : Bond → Bool} {r : Site} {y : Fin k → Site}
    (hy : ∀ i, y i ∈ cluster ω r) :
    ∃ H ∈ binaryHierarchies k, ∃ (z t : Finset (Fin k) → Site) (F : Finset (Fin k) → Finset Bond),
      (∀ i, z {i} = y i) ∧ t Finset.univ = r ∧
      (∀ A ∈ H, ∀ B ∈ H, A ⊂ B → (∀ C ∈ H, ¬ (A ⊂ C ∧ C ⊂ B)) → t A = z B) ∧
      (∀ A ∈ H, (∀ e ∈ F A, ω e = true) ∧
        ∀ η : Bond → Bool, (∀ e ∈ F A, η e = true) → z A ∈ cluster η (t A)) ∧
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → Disjoint (F A) (F B)) := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨T, hT, hTl⟩ := exists_tree hy Finset.univ hne
  have hmem := DT.hier_mem (R := adj ω) (y := y) T r hT
  rw [hTl, ← binaryHierarchies_eq_hierSet] at hmem
  obtain ⟨z, t, Fs, rel⟩ := DT.rel (R := adj ω) (y := y) T r hT
  refine ⟨T.hier, hmem, z, t, fun A => toBonds (Fs A), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact rel.single i (by rw [hTl]; exact Finset.mem_univ _)
  · exact hTl ▸ rel.top
  · exact rel.parent
  · intro A hA
    obtain ⟨q, hq, hqh, hql, hqb⟩ := rel.path A hA
    refine ⟨?_, ?_⟩
    · intro e he
      rw [mem_toBonds, ← hqb] at he
      obtain ⟨a, b, hab, hadj⟩ := bonds_chain hq he
      have hx := adj_of_mem_bonds hq (hab ▸ he)
      obtain ⟨hne', hopen⟩ := hx
      have : e = ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne'⟩ := Subtype.ext hab
      rw [this]
      exact hopen
    · intro η hη
      refine chain_cluster q (t A) (z A) hq hqh hql fun x y hxy => ?_
      have hx := adj_of_mem_bonds hq hxy
      refine ⟨hx.1, hη ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hx.1⟩ ?_⟩
      rw [mem_toBonds, ← hqb]
      exact hxy
  · intro A hA B hB hAB
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_toBonds] at h1 h2
    exact Finset.disjoint_left.1 (rel.disj A hA B hB hAB) h1 h2

open MeasureTheory

/-- Disjoint occurrence of a finite family of events `E a`, `a ∈ s`: pairwise disjoint finite
sets `F a` of open coordinates, each forcing `E a`.  It is the iterated form of
`Z6.DisjointOccurrence` used for the tree bound. -/
def DisjointFamily {ι κ : Type*} (E : κ → Set (ι → Bool)) (s : Finset κ) : Set (ι → Bool) :=
  {ω | ∃ F : κ → Finset ι, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) ∧
    ∀ a ∈ s, (∀ i ∈ F a, ω i = true) ∧ ∀ η : ι → Bool, (∀ i ∈ F a, η i = true) → η ∈ E a}

theorem isUpperSet_disjointFamily {ι κ : Type*} (E : κ → Set (ι → Bool)) (s : Finset κ) :
    IsUpperSet (DisjointFamily E s) := by
  intro ω ω' hle hω
  obtain ⟨F, hd, hF⟩ := hω
  exact ⟨F, hd, fun a ha => ⟨fun i hi => Bool.le_iff_imp.1 (hle i) ((hF a ha).1 i hi),
    (hF a ha).2⟩⟩

theorem isUpperSet_connection (x y : Fin 6 → ℤ) : IsUpperSet {η : Bond → Bool | y ∈ cluster η x} := by
  intro ω ω' hle hω
  show y ∈ cluster ω' x
  induction hω with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨hab.1, Bool.le_iff_imp.1 (hle _) hab.2⟩

theorem disjointFamily_insert_subset {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (E : κ → Set (ι → Bool)) (s : Finset κ) {a : κ} (ha : a ∉ s) :
    DisjointFamily E (insert a s) ⊆ DisjointOccurrence (E a) (DisjointFamily E s) := by
  rintro ω ⟨F, hd, hF⟩
  refine ⟨F a, s.biUnion F, ?_, (hF a (Finset.mem_insert_self _ _)).1, ?_,
    (hF a (Finset.mem_insert_self _ _)).2, ?_⟩
  · refine (Finset.disjoint_biUnion_right _ _ _).2 fun b hb => hd a (Finset.mem_insert_self _ _) b
      (Finset.mem_insert_of_mem hb) fun h => ha (h ▸ hb)
  · intro i hi
    obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.1 hi
    exact (hF b (Finset.mem_insert_of_mem hb)).1 i hib
  · intro η hη
    exact ⟨F, fun b hb c hc => hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc),
      fun b hb => ⟨fun i hi => hη i (Finset.mem_biUnion.2 ⟨b, hb, hi⟩),
        (hF b (Finset.mem_insert_of_mem hb)).2⟩⟩

/-- Iterated BK inequality: the probability of the disjoint occurrence of increasing events is at
most the product of their probabilities (product Bernoulli measure, countable index set). -/
theorem bernoulliPi_disjointFamily_le {ι κ : Type*} [Countable ι] (p : ι → unitInterval)
    {E : κ → Set (ι → Bool)} (hE : ∀ a, IsUpperSet (E a)) (s : Finset κ) :
    bernoulliPi p (DisjointFamily E s) ≤ ∏ a ∈ s, bernoulliPi p (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using prob_le_one
  | insert a s ha ih =>
    calc bernoulliPi p (DisjointFamily E (insert a s))
        ≤ bernoulliPi p (DisjointOccurrence (E a) (DisjointFamily E s)) :=
          measure_mono (disjointFamily_insert_subset E s ha)
      _ ≤ bernoulliPi p (E a) * bernoulliPi p (DisjointFamily E s) :=
          bernoulliPi_bk p (hE a) (isUpperSet_disjointFamily E s)
      _ ≤ bernoulliPi p (E a) * ∏ b ∈ s, bernoulliPi p (E b) := by gcongr
      _ = ∏ b ∈ insert a s, bernoulliPi p (E b) := by rw [Finset.prod_insert ha]

/-- Iterated BK for `Z6.percolationMeasure`. -/
theorem percolationMeasure_disjointFamily_le {κ : Type*} (L : ℕ) (β : NNReal)
    {E : κ → Set (Bond → Bool)} (hE : ∀ a, IsUpperSet (E a)) (s : Finset κ) :
    percolationMeasure L β (DisjointFamily E s) ≤ ∏ a ∈ s, percolationMeasure L β (E a) := by
  simp only [percolationMeasure_eq_bernoulliPi]
  exact bernoulliPi_disjointFamily_le _ hE s

end Z6
