module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Statements.IsISELaw
import Z6.Combinatorics.PivotalOrder
public import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-! # Cut geometry and conditional cluster exposure -/

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

@[expose] public section

namespace Z6
namespace Auxiliary108

open SimpleGraph TreeWitnesses

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

private theorem reachable_cluster {ω : Config} {x y : Site} :
    (openGraph ω).Reachable x y ↔ y ∈ cluster ω x :=
  reachable_iff_reflTransGen x y

theorem cluster_trans {ω : Config} {x y z : Site}
    (hxy : y ∈ cluster ω x) (hyz : z ∈ cluster ω y) : z ∈ cluster ω x :=
  hxy.trans hyz

private theorem adj_contact {ω : Config} {x y : Site} (h : x ≠ y) :
    (openGraph ω).Adj x y ↔ ω (Auxiliary107.contact x y) = true := by
  change (∃ h' : x ≠ y, ω ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr h'⟩ = true) ↔ _
  simp [Auxiliary107.contact, h]

private theorem walk_interval {σ η : Config} {u v : Site}
    (p : (openGraph σ).Walk u v) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ p.length)
    (h : ∀ n, i ≤ n → n < k → (openGraph η).Adj (p.getVert n) (p.getVert (n + 1))) :
    p.getVert k ∈ cluster η (p.getVert i) := by
  induction k, hik using Nat.le_induction with
  | base => exact mem_cluster_self _ _
  | succ k hik ih =>
    have hprev := ih (by omega) (fun n hn hn' => h n hn (by omega))
    exact hprev.tail (h k hik (by omega))

private theorem interval_avoids {σ η : Config} {u v : Site}
    (p : (openGraph σ).Walk u v) (hp : p.IsPath) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ p.length) (R : Finset Bond)
    (h : ∀ e ∈ R, p.edges.idxOf e.1 < i ∨ k ≤ p.edges.idxOf e.1)
    (hη : ∀ e ∉ R, η e = σ e) : p.getVert k ∈ cluster η (p.getVert i) := by
  apply walk_interval p hik hk
  intro n hni hnk
  have hn : n < p.length := hnk.trans_le hk
  let e := Auxiliary107.contact (p.getVert n) (p.getVert (n + 1))
  have hadj := p.adj_getVert_succ hn
  have hn' : n < p.edges.length := by simpa using hn
  have he : e.1 = p.edges[n] := (Auxiliary107.contact_val hadj.1).trans (Walk.getElem_edges hn').symm
  have hidx : p.edges.idxOf e.1 = n := by
    rw [he]
    exact hp.isTrail.edges_nodup.idxOf_getElem n hn'
  have heR : e ∉ R := by
    intro heR
    specialize h e heR
    omega
  exact (adj_contact hadj.1).2 ((hη e heR).trans ((adj_contact hadj.1).1 hadj))

private theorem contact_at {σ : Config} {u v : Site} (p : (openGraph σ).Walk u v)
    {e : Bond} (he : e.1 ∈ p.edges) :
    Auxiliary107.contact (p.getVert (p.edges.idxOf e.1)) (p.getVert (p.edges.idxOf e.1 + 1)) = e := by
  have hi := List.idxOf_lt_length_iff.2 he
  have ha := p.adj_getVert_succ (by simpa using hi : p.edges.idxOf e.1 < p.length)
  apply Subtype.ext
  rw [Auxiliary107.contact_val ha.1, ← Walk.getElem_edges hi, List.getElem_idxOf]

private theorem cut_endpoints {σ : Config} {u v : Site} (p : (openGraph σ).Walk u v)
    (hp : p.IsPath) {e : Bond} (hep : e.1 ∈ p.edges) :
    p.getVert (p.edges.idxOf e.1) ∈ cluster (Function.update σ e false) u ∧
    v ∈ cluster (Function.update σ e false) (p.getVert (p.edges.idxOf e.1 + 1)) := by
  have hi : p.edges.idxOf e.1 < p.length := by simpa using List.idxOf_lt_length_iff.2 hep
  have hag (f : Bond) (hf : f ∉ ({e} : Finset Bond)) :
      Function.update σ e false f = σ f :=
    Function.update_of_ne (by simpa using hf) _ _
  constructor
  · simpa only [Walk.getVert_zero] using
      interval_avoids p hp (Nat.zero_le _) hi.le {e}
        (fun f hf => by rw [Finset.mem_singleton.mp hf]; exact Or.inr le_rfl) hag
  · simpa only [Walk.getVert_length] using
      interval_avoids p hp (Nat.succ_le_of_lt hi) (le_refl _) {e}
        (fun f hf => by rw [Finset.mem_singleton.mp hf]; exact Or.inl (Nat.lt_succ_self _)) hag

private theorem cluster_sub_of_adj {σ η : Config} {x : Site}
    (h : ∀ ⦃a b⦄, a ∈ cluster σ x → b ∈ cluster σ x →
      (openGraph σ).Adj a b → (openGraph η).Adj a b) :
    cluster σ x ⊆ cluster η x := by
  intro y hy
  induction hy with
  | refl => exact mem_cluster_self _ _
  | tail ha hab ih => exact ih.tail (h ha (ha.tail hab) hab)

private theorem closeAt_le' (U : Finset Site) (ω : Config) : closeAt U ω ≤ ω := by
  intro e
  simp only [closeAt]
  split_ifs <;> simp

theorem closeAt_union (U A : Finset Site) (ω : Config) :
    closeAt (U ∪ A) ω = closeAt A (closeAt U ω) := by
  funext e
  have h : (∃ z ∈ U ∪ A, z ∈ e.1) ↔ (∃ z ∈ U, z ∈ e.1) ∨ (∃ z ∈ A, z ∈ e.1) := by
    simp only [Finset.mem_union, or_and_right, exists_or]
  simp only [closeAt, h]
  split_ifs <;> simp_all

theorem cluster_union_of_disjoint {U A : Finset Site} {ω : Config} {x : Site}
    (h : ∀ z ∈ cluster (closeAt U ω) x, z ∉ A) :
    cluster (closeAt (U ∪ A) ω) x = cluster (closeAt U ω) x := by
  rw [closeAt_union]
  apply Set.Subset.antisymm (cluster_mono (closeAt_le' _ _) _)
  apply cluster_sub_of_adj
  intro a b ha hb hab
  obtain ⟨hne, hopen⟩ := hab
  refine ⟨hne, ?_⟩
  rw [closeAt, ite_eq_right]
  · exact hopen
  · rintro ⟨z, hz, he⟩
    rcases Sym2.mem_iff.1 he with rfl | rfl
    · exact h _ ha hz
    · exact h _ hb hz

private theorem setBonds_false_le (S : Finset Bond) (ω : Config) :
    Auxiliary107.setBonds S false ω ≤ ω := by
  intro e
  by_cases he : e ∈ S <;> simp [Auxiliary107.setBonds, he]

private theorem setBonds_false_le_update (S : Finset Bond) (ω : Config) {e : Bond} (he : e ∈ S) :
    Auxiliary107.setBonds S false ω ≤ Function.update ω e false := by
  intro f
  by_cases hf : f = e
  · subst f
    simp [Auxiliary107.setBonds, he]
  · rw [Function.update_of_ne hf]
    exact setBonds_false_le _ _ f

private theorem setBonds_false_comm (U : Finset Site) (S : Finset Bond) (ω : Config) :
    closeAt U (Auxiliary107.setBonds S false ω) = Auxiliary107.setBonds S false (closeAt U ω) := by
  funext e
  by_cases he : e ∈ S <;> by_cases hU : ∃ a ∈ U, a ∈ e.1 <;>
    simp [closeAt, Auxiliary107.setBonds, he, hU]

private theorem disjoint_clusters {σ : Config} {x y : Site} (h : y ∉ cluster σ x) :
    Disjoint (cluster σ x) (cluster σ y) := by
  apply Set.disjoint_left.2
  intro z hz hz'
  exact h (cluster_trans hz ((mem_cluster_comm σ y z).1 hz'))

private theorem open_off {U : Finset Site} {ω : Config} {e : Bond}
    (h : closeAt U ω e = true) : ω e = true ∧ ∀ z ∈ e.1, z ∉ U := by
  by_cases he : ∃ z ∈ U, z ∈ e.1
  · simp [closeAt, he] at h
  · exact ⟨by simpa [closeAt, he] using h, fun z hz hzU => he ⟨z, hzU, hz⟩⟩

structure CutData (θ : Config) (u v a b c d : Site) (m : ℕ) (R : ℝ) : Prop where
  first : a ∈ cluster θ u
  middle : c ∈ cluster θ b
  last : v ∈ cluster θ d
  first_middle : b ∉ cluster θ u
  middle_last : v ∉ cluster θ b
  first_last : v ∉ cluster θ u
  small : ((cluster θ b).encard : ℝ≥0∞) ≤ ENNReal.ofReal R
  long : m ≤ 2 * pivotalDist θ b c

private theorem cut_data {σ : Config} {u v : Site} (p : (openGraph σ).Walk u v)
    (hp : p.IsPath) {e₀ e₁ f g : Bond}
    (h₀p : e₀.1 ∈ p.edges) (h₁p : e₁.1 ∈ p.edges)
    (hfp : f.1 ∈ p.edges) (hgp : g.1 ∈ p.edges)
    (hf : f ∈ pivotalBonds σ u v) (hg : g ∈ pivotalBonds σ u v)
    (h₀ : p.edges.idxOf e₀.1 ≤ p.edges.idxOf f.1)
    (hfg : p.edges.idxOf f.1 < p.edges.idxOf g.1)
    (h₁ : p.edges.idxOf g.1 ≤ p.edges.idxOf e₁.1)
    {w : Site} (hw : w ∈ e₀.1) (hwu : w ∉ cluster (Function.update σ e₀ false) u)
    {R : ℝ} (hS : ((cluster (Function.update (Function.update σ e₀ false) e₁ false) w).encard :
      ℝ≥0∞) ≤ ENNReal.ofReal R)
    {m : ℕ} (hN : m ≤ 2 * ({e ∈ pivotalBonds σ u v | p.edges.idxOf f.1 < p.edges.idxOf e.1 ∧
      p.edges.idxOf e.1 < p.edges.idxOf g.1} : Set Bond).ncard) :
    let i := p.edges.idxOf f.1
    let j := p.edges.idxOf g.1
    CutData (Auxiliary107.setBonds {f,g} false σ) u v
      (p.getVert i) (p.getVert (i + 1)) (p.getVert j) (p.getVert (j + 1)) m R := by
  intro i j
  let θ := Auxiliary107.setBonds {f,g} false σ
  let i₀ := p.edges.idxOf e₀.1
  let j₀ := p.edges.idxOf e₁.1
  have hij : i < j := hfg
  have hlow : i₀ ≤ i := h₀
  have hhigh : j ≤ j₀ := h₁
  have hlen : j₀ < p.length := by simpa [j₀] using List.idxOf_lt_length_iff.2 h₁p
  have hlen' : j < p.length := hhigh.trans_lt hlen
  have agr (e : Bond) (he : e ∉ ({f,g} : Finset Bond)) : θ e = σ e :=
    ite_eq_right he
  have avoid (k l : ℕ) (hk : k ≤ l) (hl : l ≤ p.length)
      (hfi : i < k ∨ l ≤ i) (hgj : j < k ∨ l ≤ j) :
      p.getVert l ∈ cluster θ (p.getVert k) := by
    apply interval_avoids p hp hk hl {f,g} _ agr
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hfi
    · simpa only [Finset.mem_singleton.mp he] using hgj
  have hfirst : p.getVert i ∈ cluster θ u := by
    simpa only [Walk.getVert_zero] using avoid 0 i (by omega) (by omega)
      (Or.inr le_rfl) (Or.inr hij.le)
  have hmiddle := avoid (i + 1) j (by omega) hlen'.le (Or.inl (by omega)) (Or.inr le_rfl)
  have hlast : v ∈ cluster θ (p.getVert (j + 1)) := by
    simpa only [Walk.getVert_length] using avoid (j + 1) p.length
      (by omega) le_rfl (Or.inl (by omega)) (Or.inl (by omega))
  have hlef : θ ≤ Function.update σ f false := setBonds_false_le_update _ _ (by simp)
  have hleg : θ ≤ Function.update σ g false := setBonds_false_le_update _ _ (by simp)
  have hfm : p.getVert (i + 1) ∉ cluster θ u := fun hh =>
    hf.2.2 (cluster_trans (cluster_mono hlef _ hh) (cut_endpoints p hp hfp).2)
  have hml : v ∉ cluster θ (p.getVert (i + 1)) := fun hh =>
    hg.2.2 (cluster_trans (cut_endpoints p hp hgp).1
      (cluster_mono hleg _ (cluster_trans ((mem_cluster_comm _ _ _).1 hmiddle) hh)))
  have hfl : v ∉ cluster θ u := fun hh => hf.2.2 (cluster_mono hlef _ hh)
  refine ⟨hfirst, hmiddle, hlast, hfm, hml, hfl, ?_, ?_⟩
  · let θ₀ := Function.update (Function.update σ e₀ false) e₁ false
    have hwEq : w = p.getVert (i₀ + 1) := by
      have he := congrArg Subtype.val (contact_at p h₀p)
      rw [Auxiliary107.contact_val (p.adj_getVert_succ (by omega : i₀ < p.length)).1] at he
      rw [← he, Sym2.mem_iff] at hw
      exact hw.resolve_left (fun hw' => hwu (hw'.symm ▸ (cut_endpoints p hp h₀p).1))
    have hprefix : p.getVert i₀ ∈ cluster θ u := by
      simpa only [Walk.getVert_zero] using
        avoid 0 i₀ (by omega) (by omega) (Or.inr hlow) (Or.inr (by omega))
    have hsuffix : v ∈ cluster θ (p.getVert (j₀ + 1)) := by
      simpa only [Walk.getVert_length] using
        avoid (j₀ + 1) p.length (by omega) le_rfl (Or.inl (by omega)) (Or.inl (by omega))
    have hnot₀ : p.getVert i₀ ∉ cluster θ (p.getVert (i + 1)) := fun hh =>
      hfm (cluster_trans hprefix ((mem_cluster_comm _ _ _).1 hh))
    have hnot₁ : p.getVert (j₀ + 1) ∉ cluster θ (p.getVert (i + 1)) := fun hh =>
      hml (cluster_trans hh hsuffix)
    have hsub : cluster θ (p.getVert (i + 1)) ⊆ cluster θ₀ (p.getVert (i + 1)) := by
      apply cluster_sub_of_adj
      intro a b ha hb hab
      let e := Auxiliary107.contact a b
      have heNe {r : Bond} {z : Site} (hz : z ∈ r.1)
          (hzOut : z ∉ cluster θ (p.getVert (i + 1))) : e ≠ r := by
        intro heq
        rw [← heq, Auxiliary107.contact_val hab.1, Sym2.mem_iff] at hz
        exact hz.elim (fun h => hzOut (h.symm ▸ ha)) (fun h => hzOut (h.symm ▸ hb))
      have hm₀ : p.getVert i₀ ∈ e₀.1 := by
        rw [← congrArg Subtype.val (contact_at p h₀p),
          Auxiliary107.contact_val (p.adj_getVert_succ (by omega : i₀ < p.length)).1]
        exact Sym2.mem_mk_left _ _
      have hm₁ : p.getVert (j₀ + 1) ∈ e₁.1 := by
        rw [← congrArg Subtype.val (contact_at p h₁p), Auxiliary107.contact_val (p.adj_getVert_succ hlen).1]
        exact Sym2.mem_mk_right _ _
      apply (adj_contact hab.1).2
      change Function.update (Function.update σ e₀ false) e₁ false e = true
      rw [Function.update_of_ne (heNe hm₁ hnot₁), Function.update_of_ne (heNe hm₀ hnot₀)]
      exact Bool.le_iff_imp.1 (setBonds_false_le _ _ e) ((adj_contact hab.1).1 hab)
    have hwb : p.getVert (i + 1) ∈ cluster θ₀ w := by
      rw [hwEq]
      apply interval_avoids p hp (by omega) (by omega : i + 1 ≤ p.length) {e₀,e₁}
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact Or.inl (by omega)
        · rw [Finset.mem_singleton.mp he]
          exact Or.inr (by omega)
      · intro e he
        have hne₀ : e ≠ e₀ := fun h => he (by simp [h])
        have hne₁ : e ≠ e₁ := fun h => he (by simp [h])
        simp [θ₀, Function.update_of_ne hne₀, Function.update_of_ne hne₁]
    exact (ENat.toENNReal_le.mpr (Set.encard_le_encard
      (fun _ hx => cluster_trans hwb (hsub hx)))).trans hS
  · refine hN.trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ (pivotalBonds_finite hmiddle)))
    rintro e ⟨he, hei, hej⟩
    have hne₀ : e ≠ f := fun heq => by rw [heq] at hei; exact lt_irrefl _ hei
    have hne₁ : e ≠ g := fun heq => by rw [heq] at hej; exact lt_irrefl _ hej
    refine ⟨by simpa [θ, Auxiliary107.setBonds, hne₀, hne₁] using he.1, hmiddle, ?_⟩
    intro hc
    let ξ := Function.update σ e false
    have hag (r : Bond) (hr : r ∉ ({e} : Finset Bond)) : ξ r = σ r :=
      Function.update_of_ne (by simpa using hr) _ _
    have hpre : p.getVert (i + 1) ∈ cluster ξ u := by
      simpa only [Walk.getVert_zero] using
        interval_avoids p hp (Nat.zero_le _) (by omega : i + 1 ≤ p.length) {e}
          (fun r hr => Or.inr (by rw [Finset.mem_singleton.mp hr]; omega)) hag
    have hpost : v ∈ cluster ξ (p.getVert j) := by
      simpa only [Walk.getVert_length] using
        interval_avoids p hp hlen'.le le_rfl {e}
          (fun r hr => Or.inl (by rw [Finset.mem_singleton.mp hr]; exact hej)) hag
    exact he.2.2 (cluster_trans hpre
      (cluster_trans (cluster_mono (update_false_le_update_false (setBonds_false_le _ _) _) _ hc) hpost))

abbrev Contacts := (Site × Site) × (Site × Site)

private theorem cut_deleted {U : Finset Site} {η : Config} {u v a b c d : Site}
    {m : ℕ} {R : ℝ} (h : CutData (closeAt U η) u v a b c d m R)
    (hu : u ∉ U) (hb : b ∉ U) (hd : d ∉ U)
    (hfin : ∀ x, (cluster η x).Finite) :
    ∃ A B : Finset Site, clusterOff U η u = A ∧ a ∈ A ∧
      clusterOff (U ∪ A) η b = B ∧ c ∈ clusterOff (U ∪ A) η b ∧
      ((clusterOff (U ∪ A) η b).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧
      m ≤ 2 * pivotalDist (closeAt (U ∪ A) η) b c ∧
      v ∈ clusterOff (U ∪ A ∪ B) η d := by
  let θ := closeAt U η
  let hA := (hfin u).subset (cluster_mono (closeAt_le' U η) u)
  let hB := (hfin b).subset (cluster_mono (closeAt_le' U η) b)
  let A := hA.toFinset
  let B := hB.toFinset
  have hAdis := Set.disjoint_left.mp (disjoint_clusters h.first_middle)
  have hDA (z : Site) (hz : z ∈ cluster θ d) : z ∉ A := by
    intro hzA
    have hzu : z ∈ cluster θ u := hA.mem_toFinset.mp hzA
    exact h.first_last (cluster_trans hzu (cluster_trans ((mem_cluster_comm _ _ _).1 hz) h.last))
  have hDB (z : Site) (hz : z ∈ cluster θ d) : z ∉ B := by
    intro hzB
    have hzb : z ∈ cluster θ b := hB.mem_toFinset.mp hzB
    exact h.middle_last (cluster_trans hzb (cluster_trans ((mem_cluster_comm _ _ _).1 hz) h.last))
  have hBA (z : Site) (hz : z ∈ cluster θ b) : z ∉ A :=
    fun hzA => hAdis (hA.mem_toFinset.mp hzA) hz
  have hbUA : b ∉ U ∪ A := by
    simpa using And.intro hb (hBA b (mem_cluster_self _ _))
  have hdUAB : d ∉ U ∪ A ∪ B := by
    simpa [and_assoc] using And.intro hd
      (And.intro (hDA d (mem_cluster_self _ _)) (hDB d (mem_cluster_self _ _)))
  have hB' : clusterOff (U ∪ A) η b = cluster θ b :=
    (clusterOff_of_notMem hbUA _).trans (cluster_union_of_disjoint hBA)
  refine ⟨A, B, (clusterOff_of_notMem hu _).trans hA.coe_toFinset.symm, hA.mem_toFinset.mpr h.first,
    hB'.trans hB.coe_toFinset.symm, hB'.symm ▸ h.middle, hB'.symm ▸ h.small, ?_, ?_⟩
  · apply h.long.trans (Nat.mul_le_mul_left _ (pivotalDist_antitone ?_ (hB'.symm ▸ h.middle).2))
    rw [closeAt_union]
    exact closeAt_le' _ _
  · rw [clusterOff_of_notMem hdUAB, Finset.union_assoc]
    apply (cluster_union_of_disjoint (U := U) (A := A ∪ B) (ω := η) ?_).symm ▸ h.last
    intro z hz
    simpa using And.intro (hDA z hz) (hDB z hz)

def middleTest (U : Finset Site) (b c : Site) (m : ℕ) (R : ℝ) (ω : Config) : Prop :=
  c ∈ clusterOff U ω b ∧
    ((clusterOff U ω b).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧
    m ≤ 2 * pivotalDist (closeAt U ω) b c

def closedEvent (U : Finset Site) (u v : Site) (m : ℕ) (R : ℝ)
    (p : Contacts) : Set Config :=
  {ω | ∃ A B : Finset Site, clusterOff U ω u = A ∧ p.1.1 ∈ A ∧
    clusterOff (U ∪ A) ω p.1.2 = B ∧ middleTest (U ∪ A) p.1.2 p.2.1 m R ω ∧
    v ∈ clusterOff (U ∪ A ∪ B) ω p.2.2}

noncomputable def cuts (p : Contacts) : Finset Bond :=
  {Auxiliary107.contact p.1.1 p.1.2, Auxiliary107.contact p.2.1 p.2.2}

def openEvent (U : Finset Site) (u v : Site) (m : ℕ) (R : ℝ) (p : Contacts) : Set Config :=
  {ω | (∀ e ∈ cuts p, ω e = true) ∧
    Auxiliary107.setBonds (cuts p) false ω ∈ closedEvent U u v m R p}

private theorem to_openEvent {U : Finset Site} {ω : Config} {u v : Site} {m : ℕ} {R : ℝ}
    (p : (openGraph (closeAt U ω)).Walk u v) (hp : p.IsPath)
    (hPaths : ∀ e ∈ pivotalBonds (closeAt U ω) u v, e.1 ∈ p.edges)
    (hu : u ∉ U) (hfin : ∀ x, (cluster ω x).Finite)
    {e₀ e₁ f g : Bond}
    (h₀p : e₀.1 ∈ p.edges) (h₁p : e₁.1 ∈ p.edges)
    (hf : f ∈ pivotalBonds (closeAt U ω) u v) (hg : g ∈ pivotalBonds (closeAt U ω) u v)
    (h₀ : p.edges.idxOf e₀.1 ≤ p.edges.idxOf f.1)
    (hfg : p.edges.idxOf f.1 < p.edges.idxOf g.1)
    (h₁ : p.edges.idxOf g.1 ≤ p.edges.idxOf e₁.1)
    {w : Site} (hw : w ∈ e₀.1)
    (hwu : w ∉ cluster (Function.update (closeAt U ω) e₀ false) u)
    (hS : ((cluster (Function.update (Function.update (closeAt U ω) e₀ false)
        e₁ false) w).encard : ℝ≥0∞) ≤ ENNReal.ofReal R)
    (hN : m ≤ 2 * ({e ∈ pivotalBonds (closeAt U ω) u v |
      p.edges.idxOf f.1 < p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 < p.edges.idxOf g.1} :
        Set Bond).ncard) :
    let i := p.edges.idxOf f.1
    let j := p.edges.idxOf g.1
    ω ∈ openEvent U u v m R
      ((p.getVert i, p.getVert (i + 1)), (p.getVert j, p.getVert (j + 1))) := by
  intro i j
  have hfp := hPaths f hf
  have hgp := hPaths g hg
  have hfEq := contact_at p hfp
  have hgEq := contact_at p hgp
  change (∀ e ∈ ({Auxiliary107.contact (p.getVert i) (p.getVert (i + 1)),
    Auxiliary107.contact (p.getVert j) (p.getVert (j + 1))} : Finset Bond), ω e = true) ∧ _
  rw [show cuts ((p.getVert i, p.getVert (i + 1)), (p.getVert j, p.getVert (j + 1))) =
    {f,g} by simp only [cuts, i, j, hfEq, hgEq], hfEq, hgEq]
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact (open_off hf.1).1
    · exact (open_off hg.1).1
  · have hb : p.getVert (i + 1) ∉ U := by
      apply (open_off hf.1).2
      rw [← congrArg Subtype.val hfEq, Auxiliary107.contact_val
        (p.adj_getVert_succ (by simpa using List.idxOf_lt_length_iff.2 hfp)).1]
      exact Sym2.mem_mk_right _ _
    have hd : p.getVert (j + 1) ∉ U := by
      apply (open_off hg.1).2
      rw [← congrArg Subtype.val hgEq, Auxiliary107.contact_val
        (p.adj_getVert_succ (by simpa using List.idxOf_lt_length_iff.2 hgp)).1]
      exact Sym2.mem_mk_right _ _
    have hh := cut_data p hp h₀p h₁p hfp hgp hf hg h₀ hfg h₁ hw hwu hS hN
    dsimp only at hh
    rw [← setBonds_false_comm] at hh
    obtain ⟨A, B, hA, ha, hB, hc, hsize, hdist, hv⟩ :=
      cut_deleted hh hu hb hd (fun x => (hfin x).subset (cluster_mono (setBonds_false_le _ _) x))
    exact ⟨A, B, hA, ha, hB, ⟨hc, hsize, hdist⟩, hv⟩

theorem count_openEvent {U : Finset Site} {ω : Config} {u v : Site} {m : ℕ} {R : ℝ}
    (hm : 8 ≤ m) (hfin : ∀ x, (cluster ω x).Finite)
    (huv : v ∈ clusterOff U ω u)
    (p : (openGraph (closeAt U ω)).Walk u v) (hp : p.IsPath)
    (hPaths : ∀ e ∈ pivotalBonds (closeAt U ω) u v, e.1 ∈ p.edges)
    {e₀ e₁ : Bond} (h₀p : e₀ ∈ pivotalBonds (closeAt U ω) u v)
    (h₁p : e₁ ∈ pivotalBonds (closeAt U ω) u v)
    (hcard : m ≤ ({e ∈ pivotalBonds (closeAt U ω) u v |
      p.edges.idxOf e₀.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₁.1} :
        Set Bond).ncard)
    {w : Site} (hw : w ∈ e₀.1)
    (hwu : w ∉ cluster (Function.update (closeAt U ω) e₀ false) u)
    (hS : ((cluster (Function.update (Function.update (closeAt U ω) e₀ false)
        e₁ false) w).encard : ℝ≥0∞) ≤ ENNReal.ofReal R) :
    ((m / 4 : ℕ) : ℝ≥0∞) ^ 2 ≤
      ∑' q : Contacts, if ω ∈ openEvent U u v m R q then 1 else 0 := by
  let S : Set Bond := {e ∈ pivotalBonds (closeAt U ω) u v |
      p.edges.idxOf e₀.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₁.1}
  let hSfin : S.Finite := (pivotalBonds_finite huv.2).subset fun _ he => he.1
  let idx (e : Bond) := p.edges.idxOf e.1
  have hInj : Set.InjOn idx S := by
    intro e he f _hfe heq
    exact Subtype.ext ((List.idxOf_inj (hPaths _ he.1)).1 heq)
  let T := hSfin.toFinset.image idx
  have hT : m ≤ T.card := by
    rw [Finset.card_image_of_injOn (by simpa [hSfin] using hInj), ← Set.ncard_eq_toFinset_card S hSfin]
    exact hcard
  let rank := T.orderEmbOfFin rfl
  have hex (i : Fin T.card) : ∃ e ∈ S, idx e = rank i := by
    have hi := T.orderEmbOfFin_mem rfl i
    simpa only [T, Finset.mem_image, Set.Finite.mem_toFinset] using hi
  let E (i : Fin T.card) := (hex i).choose
  have hE (i) : E i ∈ S := (hex i).choose_spec.1
  have hidx (i) : idx (E i) = rank i := (hex i).choose_spec.2
  have hlt (i j : Fin T.card) (hij : i < j) : idx (E i) < idx (E j) := by
    rw [hidx, hidx]
    exact rank.strictMono hij
  let q := m / 4
  let lo (i : Fin q) : Fin T.card := ⟨i, by have := i.isLt; omega⟩
  let hi (i : Fin q) : Fin T.card := ⟨T.card - q + i, by have := i.isLt; omega⟩
  let C (i : Fin T.card) : Site × Site := (p.getVert (idx (E i)), p.getVert (idx (E i) + 1))
  have hC (i : Fin T.card) : Auxiliary107.contact (C i).1 (C i).2 = E i :=
    contact_at p (hPaths _ (hE i).1)
  have hCi : Function.Injective C := by
    intro i j hh
    apply rank.injective
    rw [← hidx, ← hidx, ← hC i, ← hC j, hh]
  let F (ij : Fin q × Fin q) : Contacts := (C (lo ij.1), C (hi ij.2))
  have hF : Function.Injective F := by
    intro ij kl hh
    have h₁ := congrArg Fin.val (hCi (congrArg Prod.fst hh))
    have h₂ := congrArg Fin.val (hCi (congrArg Prod.snd hh))
    apply Prod.ext (Fin.ext h₁) (Fin.ext _)
    change T.card - q + (ij.2 : ℕ) = T.card - q + (kl.2 : ℕ) at h₂
    omega
  have happ (ij : Fin q × Fin q) : ω ∈ openEvent U u v m R (F ij) := by
    let i := lo ij.1
    let j := hi ij.2
    have hval₁ : (i : ℕ) < q := ij.1.isLt
    have hval₂ : T.card - q ≤ (j : ℕ) := Nat.le_add_right _ _
    have hij : i < j := by change (i : ℕ) < (j : ℕ); omega
    apply to_openEvent p hp hPaths huv.1 hfin (hPaths _ h₀p) (hPaths _ h₁p)
      (hE i).1 (hE j).1 (hE i).2.1 (hlt i j hij) (hE j).2.2 hw hwu hS
    let N : Set Bond := {e ∈ pivotalBonds (closeAt U ω) u v |
      idx (E i) < idx e ∧ idx e < idx (E j)}
    have hNfin : N.Finite := (pivotalBonds_finite huv.2).subset fun _ he => he.1
    let K := (j : ℕ) - (i : ℕ) - 1
    have hK : m ≤ 2 * K := by omega
    refine hK.trans (Nat.mul_le_mul_left _ (Set.le_ncard_of_inj_on_range
      (fun k => if hk : k < K then E ⟨(i : ℕ) + k + 1, by omega⟩ else e₀) ?_ ?_ hNfin))
    · intro k hk
      simp only [dite_eq_left hk]
      exact ⟨(hE _).1, hlt _ _ (show (i : ℕ) < (i : ℕ) + k + 1 by omega),
        hlt _ _ (show (i : ℕ) + k + 1 < j by omega)⟩
    · intro k hk l hl hkl
      simp only [dite_eq_left hk, dite_eq_left hl] at hkl
      have hr : rank ⟨(i : ℕ) + k + 1, by omega⟩ = rank ⟨(i : ℕ) + l + 1, by omega⟩ := by
        rw [← hidx, ← hidx, hkl]
      have hv := congrArg Fin.val (rank.injective hr)
      change (i : ℕ) + k + 1 = (i : ℕ) + l + 1 at hv
      omega
  calc
    _ = ∑' ij : Fin q × Fin q, (if ω ∈ openEvent U u v m R (F ij) then (1 : ℝ≥0∞) else 0) := by
      simp [happ, tsum_fintype, pow_two, q]
    _ ≤ _ := tsum_comp_le_tsum_of_injective hF
      (fun q => if ω ∈ openEvent U u v m R q then (1 : ℝ≥0∞) else 0)

theorem closeAt_absorb {A B : Finset Site} (hAB : A ⊆ B) (ω : Config) :
    closeAt B (closeAt A ω) = closeAt B ω := by
  funext e
  by_cases hB : ∃ b ∈ B, b ∈ e.1
  · simp only [closeAt, hB, ite_true]
  · have hA : ¬ ∃ a ∈ A, a ∈ e.1 := fun ⟨a, ha, he⟩ => hB ⟨a, hAB ha, he⟩
    simp only [closeAt, hB, hA, ite_false]

theorem clusterOff_absorb {A B : Finset Site} (hAB : A ⊆ B) (ω : Config) (u : Site) :
    clusterOff B (closeAt A ω) u = clusterOff B ω u := by
  ext x
  simp only [clusterOff, Set.mem_ofPred_eq, closeAt_absorb hAB]

theorem middleTest_absorb {A B : Finset Site} (hAB : A ⊆ B) (ω : Config)
    (u v : Site) (m : ℕ) (R : ℝ) :
    middleTest B u v m R (closeAt A ω) ↔ middleTest B u v m R ω := by
  simp only [middleTest, clusterOff_absorb hAB, closeAt_absorb hAB]

private theorem cluster_sub_of_agree {σ θ : Config} {u : Site} {A : Finset Site}
    (hA : cluster σ u ⊆ (A : Set Site))
    (h : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → σ e = θ e) :
    cluster σ u ⊆ cluster θ u := by
  apply cluster_sub_of_adj
  intro a b ha _ hab
  have he := h (Auxiliary107.contact a b) ⟨a, hA ha, by
    rw [Auxiliary107.contact_val hab.1]
    exact Sym2.mem_mk_left _ _⟩
  exact (adj_contact hab.1).2 (he ▸ (adj_contact hab.1).1 hab)

private theorem update_false_le (ω : Config) (e : Bond) : Function.update ω e false ≤ ω := by
  intro f
  by_cases hf : f = e
  · simp [hf]
  · rw [Function.update_of_ne hf]

private theorem pivotal_touches {σ : Config} {u v : Site} {A : Finset Site}
    (hA : cluster σ u = (A : Set Site)) {e : Bond} (he : e ∈ pivotalBonds σ u v) :
    ∃ a ∈ A, a ∈ e.1 := by
  by_contra h
  apply he.2.2
  apply cluster_sub_of_agree hA.le _ he.2.1
  intro f hf
  have hfe : f ≠ e := fun heq => h (heq ▸ hf)
  rw [Function.update_of_ne hfe]

private theorem pivotal_eq_of_agree {σ θ : Config} {u v : Site} {A : Finset Site}
    (hσ : cluster σ u = (A : Set Site)) (hθ : cluster θ u = (A : Set Site))
    (h : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → σ e = θ e) :
    pivotalBonds σ u v = pivotalBonds θ u v := by
  have cut_sub (ω η : Config) (hω : cluster ω u = (A : Set Site))
      (hag : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → ω e = η e) (e : Bond) :
      cluster (Function.update ω e false) u ⊆ cluster (Function.update η e false) u := by
    apply cluster_sub_of_agree ((cluster_mono (update_false_le ω e) _).trans hω.le)
    intro f hf
    by_cases hfe : f = e
    · simp [hfe]
    · simp only [Function.update_of_ne hfe, hag f hf]
  ext e
  constructor
  · intro he
    exact ⟨h e (pivotal_touches hσ he) ▸ he.1, by rw [hθ, ← hσ]; exact he.2.1,
      fun hc => he.2.2 (cut_sub θ σ hθ (fun f hf => (h f hf).symm) e hc)⟩
  · intro he
    exact ⟨(h e (pivotal_touches hθ he)).symm ▸ he.1, by rw [hσ, ← hθ]; exact he.2.1,
      fun hc => he.2.2 (cut_sub σ θ hσ h e hc)⟩

theorem measurable_clusterOff' (U : Finset Site) (u : Site) :
    Measurable (fun ω : Config => clusterOff U ω u) := by
  by_cases hu : u ∈ U
  · simpa only [clusterOff_of_mem hu] using (measurable_const (a := (∅ : Set Site)))
  · simpa only [clusterOff_of_notMem hu] using measurable_clusterOff U u

theorem measurable_middleTest (U : Finset Site) (u v : Site) (m : ℕ) (R : ℝ) :
    MeasurableSet {ω | middleTest U u v m R ω} := by
  exact (Auxiliary107.measurable_connectionOff U u v).inter
    ((measurableSet_le (Bridge.measurable_coe_encard.comp (measurable_clusterOff' U u))
      measurable_const).inter
      (MeasurableSet.preimage (MeasurableSet.of_discrete (s := {n : ℕ | m ≤ 2 * n}))
        ((Auxiliary107.pivotalDist_measurable u v).comp (measurable_closeAt U))))

def exitEvent (U : Finset Site) (u : Site) (A : Finset Site) (a : Site) : Set Config :=
  {ω | clusterOff U ω u = A ∧ a ∈ A}

def middleExit (U : Finset Site) (u : Site) (A : Finset Site) (a : Site)
    (m : ℕ) (R : ℝ) : Set Config :=
  exitEvent U u A a ∩ {ω | middleTest U u a m R ω}

theorem measurable_exitEvent (U : Finset Site) (u : Site) (A : Finset Site) (a : Site) :
    MeasurableSet (exitEvent U u A a) :=
  ((measurable_clusterOff' U u) (measurableSet_singleton (A : Set Site))).inter (MeasurableSet.const _)

theorem measurable_middleExit (U : Finset Site) (u : Site) (A : Finset Site) (a : Site)
    (m : ℕ) (R : ℝ) : MeasurableSet (middleExit U u A a m R) :=
  (measurable_exitEvent U u A a).inter (measurable_middleTest U u a m R)

theorem measurable_closedEvent (U : Finset Site) (u v : Site) (m : ℕ) (R : ℝ)
    (p : Contacts) : MeasurableSet (closedEvent U u v m R p) := by
  have heq : closedEvent U u v m R p = ⋃ A, ⋃ B,
      exitEvent U u A p.1.1 ∩ (middleExit (U ∪ A) p.1.2 B p.2.1 m R ∩
        {ω | v ∈ clusterOff (U ∪ A ∪ B) ω p.2.2}) := by
    ext ω
    simp only [closedEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, middleExit, exitEvent]
    constructor
    · rintro ⟨A, B, hu, ha, hb, hm, hv⟩
      exact ⟨A, B, ⟨hu, ha⟩, ⟨⟨hb, Finset.mem_coe.mp (hb ▸ hm.1)⟩, hm⟩, hv⟩
    · rintro ⟨A, B, ⟨hu, ha⟩, ⟨⟨hb, -⟩, hm⟩, hv⟩
      exact ⟨A, B, hu, ha, hb, hm, hv⟩
  rw [heq]
  exact MeasurableSet.iUnion fun A => MeasurableSet.iUnion fun B =>
    (measurable_exitEvent U u A p.1.1).inter
      ((measurable_middleExit _ _ B _ _ _).inter (Auxiliary107.measurable_connectionOff _ _ _))

theorem measurable_setBonds (S : Finset Bond) (b : Bool) :
    Measurable (Auxiliary107.setBonds S b) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ S
  · simpa only [Auxiliary107.setBonds, he, ite_true] using
      (measurable_const : Measurable (fun _ : Config => b))
  · simpa only [Auxiliary107.setBonds, he, ite_false] using (measurable_pi_apply e)

theorem measurable_openEvent (U : Finset Site) (u v : Site) (m : ℕ) (R : ℝ)
    (p : Contacts) : MeasurableSet (openEvent U u v m R p) := by
  change MeasurableSet ({ω : Config | ∀ e ∈ cuts p, ω e = true} ∩
    Auxiliary107.setBonds (cuts p) false ⁻¹' closedEvent U u v m R p)
  apply MeasurableSet.inter
  · convert Finset.measurableSet_biInter (cuts p) (fun e _ =>
      (measurable_pi_apply e) (measurableSet_singleton true)) using 1
    ext ω
    simp
  · exact (measurable_closedEvent _ _ _ _ _ _).preimage (measurable_setBonds _ _)

def Touches (A : Finset Site) (e : Bond) : Prop :=
  ∃ a ∈ A, a ∈ e.1

theorem exitEvent_determined (U : Finset Site) (u : Site) (A : Finset Site) (a : Site)
    {ω ω' : Config} (h : ∀ e, Touches A e → ω e = ω' e) :
    ω ∈ exitEvent U u A a ↔ ω' ∈ exitEvent U u A a := by
  have forward (η ξ : Config) (hag : ∀ e, Touches A e → η e = ξ e)
      (hη : η ∈ exitEvent U u A a) : ξ ∈ exitEvent U u A a := by
    have hu : u ∉ U := fun hu => by
      have ha := hη.1
      rw [clusterOff_of_mem hu] at ha
      exact Set.notMem_empty a (ha.symm ▸ (Finset.mem_coe.mpr hη.2))
    have hshape := hη.1
    rw [clusterOff_of_notMem hu] at hshape
    have hmem' : u ∈ (A : Set Site) := hshape ▸ mem_cluster_self _ _
    have hmem : u ∈ A := hmem'
    refine ⟨(clusterOff_of_notMem hu _).trans ?_, hη.2⟩
    apply (Auxiliary59.cluster_eq_of_agree_touching A u hmem (closeAt U η) (closeAt U ξ) ?_).1 hshape
    intro e he
    simp only [closeAt, hag e he]
  exact ⟨forward ω ω' h, forward ω' ω (fun e he => (h e he).symm)⟩

theorem middleExit_determined (U : Finset Site) (u : Site) (A : Finset Site) (a : Site)
    (m : ℕ) (R : ℝ) {ω ω' : Config} (h : ∀ e, Touches A e → ω e = ω' e) :
    ω ∈ middleExit U u A a m R ↔ ω' ∈ middleExit U u A a m R := by
  have forward (η ξ : Config) (hag : ∀ e, Touches A e → η e = ξ e)
      (hη : η ∈ middleExit U u A a m R) : ξ ∈ middleExit U u A a m R := by
    have he := (exitEvent_determined U u A a hag).1 hη.1
    have hu : u ∉ U := fun hu => by
      have ha := hη.1.1
      rw [clusterOff_of_mem hu] at ha
      exact Set.notMem_empty a (ha.symm ▸ (Finset.mem_coe.mpr he.2))
    have hp := pivotal_eq_of_agree ((clusterOff_of_notMem hu η).symm.trans hη.1.1)
      ((clusterOff_of_notMem hu ξ).symm.trans he.1) (v := a) (h := fun e he => by
        simp only [closeAt, hag e he])
    refine ⟨he, ?_⟩
    have hm := hη.2
    change middleTest U u a m R η at hm
    change middleTest U u a m R ξ
    unfold middleTest at hm ⊢
    rwa [he.1, ← hη.1.1, pivotalDist, ← hp]
  exact ⟨forward ω ω' h, forward ω' ω (fun e he => (h e he).symm)⟩

theorem condition_exterior (L : ℕ) (β : ℝ≥0) (U A : Finset Site)
    {P : Set Config} (hP : MeasurableSet P)
    (hdet : ∀ ω ω', (∀ e, Touches A e → ω e = ω' e) → (ω ∈ P ↔ ω' ∈ P))
    (F : Config → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω in P, F (closeAt (U ∪ A) ω) ∂percolationMeasure L β) =
      percolationMeasure L β P * ∫⁻ ω, F (closeAt (U ∪ A) ω) ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  let close := closeAt (U ∪ A)
  have hclose : Measurable close := measurable_closeAt _
  have hcond (E : Set Config) (hE : MeasurableSet E) :
      μ (P ∩ close ⁻¹' E) = μ P * μ (close ⁻¹' E) := by
    let equiv := openSetEquiv Bond
    let S := {e : Bond | Touches A e}
    have hmem (D : Set Config) (ω : Set Bond) : ω ∈ equiv '' D ↔ equiv.symm ω ∈ D := by
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        rwa [equiv.symm_apply_apply]
      · exact fun h => ⟨equiv.symm ω, h, equiv.apply_symm_apply ω⟩
    have agree (T : Set Bond) {ω ω' : Set Bond} (heq : ω ∩ T = ω' ∩ T) :
        ∀ e ∈ T, equiv.symm ω e = equiv.symm ω' e := by
      intro e he
      apply Bool.eq_iff_iff.mpr
      rw [← mem_openSetEquiv, ← mem_openSetEquiv, show openSetEquiv Bond = equiv from rfl,
        equiv.apply_symm_apply, equiv.apply_symm_apply]
      have hh := congrArg (fun s : Set Bond => e ∈ s) heq
      simpa only [Set.mem_inter_iff, he, and_true] using eq_iff_iff.mp hh
    have hdet₁ (ω ω' : Set Bond) (heq : ω ∩ S = ω' ∩ S) :
        ω ∈ equiv '' P ↔ ω' ∈ equiv '' P := by
      rw [hmem, hmem]
      exact hdet _ _ (agree S heq)
    have hdet₂ (ω ω' : Set Bond) (heq : ω ∩ Sᶜ = ω' ∩ Sᶜ) :
        ω ∈ equiv '' (close ⁻¹' E) ↔ ω' ∈ equiv '' (close ⁻¹' E) := by
      rw [hmem, hmem]
      simp only [mem_preimage]
      suffices close (equiv.symm ω) = close (equiv.symm ω') by rw [this]
      apply Auxiliary59.closeAt_eq_of_agree_exterior
      intro e he
      exact agree Sᶜ heq e (fun ⟨a, ha, hae⟩ => he a hae (Finset.mem_union_right U ha))
    have hs : Disjoint S Sᶜ := disjoint_compl_right
    dsimp only [μ]
    simp only [percolationMeasure_eq_bernoulliPi, bernoulliPi_apply, Set.image_inter (openSetEquiv Bond).injective]
    exact PercLib.Probability.prodBernoulli_inter_of_determined (percolationProfile L β)
      hs (equiv.measurableSet_image.2 hP) (equiv.measurableSet_image.2 (hE.preimage hclose))
      hdet₁ hdet₂
  change (∫⁻ ω in P, F (close ω) ∂μ) = μ P * ∫⁻ ω, F (close ω) ∂μ
  rw [← lintegral_map hF hclose, Auxiliary59.map_restrict_of_indep μ P close hclose hcond,
    lintegral_smul_measure, smul_eq_mul, lintegral_map hF hclose]

end Auxiliary108
end Z6
