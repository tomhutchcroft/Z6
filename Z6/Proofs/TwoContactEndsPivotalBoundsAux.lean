module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.TreeWitnesses
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.CovarianceSign
import Z6.Combinatorics.PivotalOrder

public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Entry
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.MarkedContactShortStretchMomentAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.RefinedBranchDiagramThreePointFactors

/-!
# Pivotal intervals between contact ends

A pivotal bond separates the cluster into two sides. A witnessing interval can be restricted to
the pivotal bonds on either side of the volume vertex.
-/

public section

open Classical Set SimpleGraph
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary89

open TreeWitnesses
abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
theorem reach_iff {ω : Config} {x y : Site} :
    (openGraph ω).Reachable x y ↔ y ∈ cluster ω x :=
  SimpleGraph.reachable_iff_reflTransGen x y
private theorem close_le (ω : Config) (e : Bond) : Function.update ω e false ≤ ω := by
  intro f
  by_cases h : f = e
  · subst f
    simp
  · simp [Function.update_of_ne h]

private theorem close_comm (ω : Config) (e f : Bond) :
    Function.update (Function.update ω e false) f false =
      Function.update (Function.update ω f false) e false := by
  ext g
  by_cases he : g = e <;> by_cases hf : g = f <;> simp_all

private theorem avoid_unreachable_edge {ω : Config} {e : Bond} {x y : Site}
    (h : (openGraph ω).Reachable x y)
    (he : ∀ z ∈ e.1, ¬ (openGraph ω).Reachable x z) :
    (openGraph (Function.update ω e false)).Reachable x y := by
  obtain ⟨p⟩ := h
  apply Auxiliary21.walk_avoid ω e p
  intro hp
  obtain ⟨a, b, hab⟩ : ∃ a b, e.1 = s(a, b) := by
    induction e.1 using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl⟩
  have ha : a ∈ p.support := p.fst_mem_support_of_mem_edges (hab ▸ hp)
  exact he a (hab.symm ▸ Sym2.mem_mk_left a b) ⟨p.takeUntil a ha⟩

private theorem lift_reach {ω σ : Config} (h : ω ≤ σ) {x y : Site}
    (hxy : (openGraph ω).Reachable x y) : (openGraph σ).Reachable x y :=
  reach_iff.mpr (cluster_mono h x (reach_iff.mp hxy))

theorem pivotal_symm {ω : Config} {u v : Site} {e : Bond} :
    e ∈ pivotalBonds ω u v ↔ e ∈ pivotalBonds ω v u := by
  constructor <;> intro h
  · exact ⟨h.1, reach_iff.mp (reach_iff.mpr h.2.1).symm,
      fun hv => h.2.2 (reach_iff.mp (reach_iff.mpr hv).symm)⟩
  · exact ⟨h.1, reach_iff.mp (reach_iff.mpr h.2.1).symm,
      fun hv => h.2.2 (reach_iff.mp (reach_iff.mpr hv).symm)⟩

private theorem pivotal_cover {ω : Config} {u v w : Site} (huw : w ∈ cluster ω u) :
    pivotalBonds ω u v ⊆ pivotalBonds ω u w ∪ pivotalBonds ω v w := by
  intro e h
  by_cases hw : (openGraph (Function.update ω e false)).Reachable u w
  · have hvw := (reach_iff.mpr h.2.1).symm.trans (reach_iff.mpr huw)
    exact Or.inr ⟨h.1, reach_iff.mp hvw, fun hh =>
      Auxiliary21.not_reach h (hw.trans (reach_iff.mpr hh).symm)⟩
  · exact Or.inl ⟨h.1, huw, fun hh => hw (reach_iff.mpr hh)⟩

theorem pivotal_triangle {ω : Config} {u v w : Site}
    (huv : v ∈ cluster ω u) (huw : w ∈ cluster ω u) :
    pivotalDist ω u v ≤ pivotalDist ω u w + pivotalDist ω v w := by
  have hvw := reach_iff.mp ((reach_iff.mpr huv).symm.trans (reach_iff.mpr huw))
  unfold pivotalDist
  exact (Set.ncard_le_ncard (pivotal_cover huw)
    ((pivotalBonds_finite huw).union (pivotalBonds_finite hvw))).trans
      (Set.ncard_union_le _ _)

private theorem edges_take_eq {ω : Config} {x y : Site} (p : (openGraph ω).Walk x y)
    (n : ℕ) : (p.take n).edges = p.edges.take n := by
  induction p generalizing n with
  | nil => simp [Walk.take]
  | cons ha p ih => cases n <;> simp [Walk.take, ih]

private theorem edges_drop_eq {ω : Config} {x y : Site} (p : (openGraph ω).Walk x y)
    (n : ℕ) : (p.drop n).edges = p.edges.drop n := by
  induction p generalizing n with
  | nil => simp [Walk.drop]
  | cons ha p ih => cases n <;> simp [Walk.drop, ih]

private theorem before_after {ω : Config} {u v : Site} (p : (openGraph ω).Walk u v)
    (hp : p.IsPath) {e : Bond} (he : e.1 ∈ p.edges) :
    let n := p.edges.idxOf e.1
    e.1 = s(p.getVert n, p.getVert (n + 1)) ∧
      (openGraph (Function.update ω e false)).Reachable u (p.getVert n) ∧
      (openGraph (Function.update ω e false)).Reachable (p.getVert (n + 1)) v := by
  intro n
  have hn : n < p.edges.length := List.idxOf_lt_length_of_mem he
  have hi : p.edges[n] = e.1 := List.getElem_idxOf hn
  refine ⟨hi.symm.trans (Walk.getElem_edges hn), ?_, ?_⟩
  · apply Auxiliary21.walk_avoid ω e (p.take n)
    rw [edges_take_eq]
    exact fun hh => Nat.lt_irrefl _ ((List.mem_take_iff_idxOf_lt he).mp hh)
  · apply Auxiliary21.walk_avoid ω e (p.drop (n + 1))
    rw [edges_drop_eq]
    intro hh
    obtain ⟨i, hi', hei⟩ := List.getElem_of_mem hh
    have hindex : n + 1 + i < p.edges.length := by
      simp only [List.length_drop] at hi'
      omega
    have heq : p.edges[n + 1 + i] = e.1 := by simpa using hei
    have := hp.isTrail.edges_nodup.getElem_inj_iff.mp (heq.trans hi.symm)
    omega

abbrev PathOrder : Prop :=
  ∀ (ω : Config) (u v : Site) (_huv : v ∈ cluster ω u),
    (∀ p : (openGraph ω).Walk u v, p.IsPath →
      ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
    (∀ p q : (openGraph ω).Walk u v, p.IsPath → q.IsPath →
      ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
        p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1)

@[expose] def interval {ω : Config} {u v : Site} (p : (openGraph ω).Walk u v)
    (e₁ e₂ : Bond) : Set Bond :=
  {e ∈ pivotalBonds ω u v |
    p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1}

@[expose] def stretch (ω : Config) (u v : Site) (m : ℕ) (R : ℝ) : Prop :=
  ∃ p : (openGraph ω).Walk u v, p.IsPath ∧
    ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
      p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧ m ≤ (interval p e₁ e₂).ncard ∧
      ∃ x ∈ e₁.1, x ∉ cluster (Function.update ω e₁ false) u ∧
        ((cluster (Function.update (Function.update ω e₁ false) e₂ false) x).encard :
          ℝ≥0∞) ≤ ENNReal.ofReal R

private theorem edge_vertex (e : Bond) : ∃ x, x ∈ e.1 := by
  induction e.1 using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

private theorem strict_order_transfer (horder : PathOrder) {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} {q : (openGraph ω).Walk u w}
    (hp : p.IsPath) (hq : q.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (he' : e ∈ pivotalBonds ω u w) (hf' : f ∈ pivotalBonds ω u w)
    (h : p.edges.idxOf e.1 < p.edges.idxOf f.1) :
    q.edges.idxOf e.1 < q.edges.idxOf f.1 := by
  have hne : f.1 ≠ e.1 := by intro hh; rw [hh] at h; exact (Nat.lt_irrefl _) h
  have hpF := (horder ω u v he.2.1).1 p hp f hf
  have hqE := (horder ω u w he'.2.1).1 q hq e he'
  have hqF := (horder ω u w he'.2.1).1 q hq f hf'
  have hne' : q.edges.idxOf f.1 ≠ q.edges.idxOf e.1 :=
    fun hh => hne ((List.idxOf_inj hqF).1 hh)
  by_contra! h'
  have hrev : q.edges.idxOf f.1 < q.edges.idxOf e.1 := by omega
  obtain ⟨x, hx⟩ := edge_vertex f
  have hpSide := (Auxiliary21.key ω e p hp.isTrail.edges_nodup
    (Reachable.refl u) (Auxiliary21.not_reach he)).2 f.1 hpF hne
  have hqSide := (Auxiliary21.key ω e q hq.isTrail.edges_nodup
    (Reachable.refl u) (Auxiliary21.not_reach he')).2 f.1 hqF hne
  exact hpSide.2 h x hx (hqSide.1 hrev x hx)

private theorem order_transfer (horder : PathOrder) {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} {q : (openGraph ω).Walk u w}
    (hp : p.IsPath) (hq : q.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (he' : e ∈ pivotalBonds ω u w) (hf' : f ∈ pivotalBonds ω u w)
    (h : p.edges.idxOf e.1 ≤ p.edges.idxOf f.1) :
    q.edges.idxOf e.1 ≤ q.edges.idxOf f.1 := by
  rcases h.lt_or_eq with h | h
  · exact (strict_order_transfer horder hp hq he hf he' hf' h).le
  · rw [(List.idxOf_inj ((horder ω u v he.2.1).1 p hp e he)).mp h]

private theorem pivotal_prefix (horder : PathOrder) {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (hf' : f ∈ pivotalBonds ω u w) (h : p.edges.idxOf e.1 ≤ p.edges.idxOf f.1) :
    e ∈ pivotalBonds ω u w := by
  rcases h.lt_or_eq with h | h
  · refine ⟨he.1, hf'.2.1, fun hw => ?_⟩
    have hne : f.1 ≠ e.1 := by intro hh; rw [hh] at h; exact (Nat.lt_irrefl _) h
    have hfmem := (horder ω u v he.2.1).1 p hp f hf
    have hside := (Auxiliary21.key ω e p hp.isTrail.edges_nodup
      (Reachable.refl u) (Auxiliary21.not_reach he)).2 f.1 hfmem hne
    exact Auxiliary21.not_reach hf'
      (lift_reach (update_false_le_update_false (close_le ω e) f)
        (avoid_unreachable_edge (reach_iff.mpr hw) (hside.2 h)))
  · have hef := (List.idxOf_inj ((horder ω u v he.2.1).1 p hp e he)).mp h
    exact Subtype.ext hef ▸ hf'

private theorem middle_subset (horder : PathOrder) {ω : Config} {u v : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f g : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (hg : g ∈ pivotalBonds ω u v) {x : Site} (hx : x ∈ e.1)
    (hef : p.edges.idxOf e.1 < p.edges.idxOf f.1)
    (hfg : p.edges.idxOf f.1 ≤ p.edges.idxOf g.1) :
    cluster (Function.update (Function.update ω e false) f false) x ⊆
      cluster (Function.update (Function.update ω e false) g false) x := by
  rcases hfg.lt_or_eq with hfg | hfg
  · have hfe : e.1 ≠ f.1 := by intro hh; rw [hh] at hef; exact (Nat.lt_irrefl _) hef
    have hgf : g.1 ≠ f.1 := by intro hh; rw [hh] at hfg; exact (Nat.lt_irrefl _) hfg
    have hpE := (horder ω u v he.2.1).1 p hp e he
    have hpG := (horder ω u v he.2.1).1 p hp g hg
    have hside := (Auxiliary21.key ω f p hp.isTrail.edges_nodup (Reachable.refl u)
      (Auxiliary21.not_reach hf)).2
    have hux := (hside e.1 hpE hfe).1 hef x hx
    intro y hy
    apply reach_iff.mp
    apply lift_reach (update_false_le_update_false (close_le _ f) g)
    apply avoid_unreachable_edge (reach_iff.mpr hy)
    intro z hz hxz
    exact (hside g.1 hpG hgf).2 hfg z hz
      (hux.trans (lift_reach (update_false_le_update_false (close_le ω e) f) hxz))
  · have h := (List.idxOf_inj ((horder ω u v hf.2.1).1 p hp f hf)).mp hfg
    rw [show f = g from Subtype.ext h]

theorem reverse_index {ω : Config} {u v : Site} {p : (openGraph ω).Walk u v}
    (hp : p.IsPath) {e : Bond} (he : e.1 ∈ p.edges) :
    p.reverse.edges.idxOf e.1 = p.edges.length - 1 - p.edges.idxOf e.1 := by
  rw [Walk.edges_reverse]
  have hi := List.idxOf_lt_length_of_mem he
  have hk : p.edges.length - 1 - p.edges.idxOf e.1 < p.edges.reverse.length := by
    simp only [List.length_reverse]
    omega
  have hnd : p.edges.reverse.Nodup := List.nodup_reverse.mpr hp.isTrail.edges_nodup
  have h := hnd.idxOf_getElem (p.edges.length - 1 - p.edges.idxOf e.1) hk
  rw [List.getElem_reverse] at h
  have hindex : p.edges.length - 1 - (p.edges.length - 1 - p.edges.idxOf e.1) =
      p.edges.idxOf e.1 := by omega
  simpa only [hindex, List.getElem_idxOf hi] using h

private theorem closed_walk {ω : Config} {u v : Site} (p : (openGraph ω).Walk u v)
    (e : Bond) (he : e.1 ∉ p.edges) :
    ∃ q : (openGraph (Function.update ω e false)).Walk u v, q.edges = p.edges := by
  have h : ∀ f ∈ p.edges, f ∈ (openGraph (Function.update ω e false)).edgeSet := by
    intro f hf
    have hopen := p.edges_subset_edgeSet hf
    induction f using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at hopen ⊢
      obtain ⟨hne, hxy⟩ := hopen
      refine ⟨hne, ?_⟩
      have hne' : (⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e :=
        fun hh => he (congrArg Subtype.val hh ▸ hf)
      simpa [Function.update_of_ne hne'] using hxy
  exact ⟨p.transfer _ h, Walk.edges_transfer _ _⟩

private theorem middle_reach {ω : Config} {u v : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e.1 ∈ p.edges) (hf : f.1 ∈ p.edges)
    (hef : p.edges.idxOf e.1 < p.edges.idxOf f.1) :
    (openGraph (Function.update (Function.update ω e false) f false)).Reachable
      (p.getVert (p.edges.idxOf e.1 + 1)) (p.getVert (p.edges.idxOf f.1)) := by
  let i := p.edges.idxOf e.1
  let k := p.edges.idxOf f.1
  have hi : i < p.edges.length := List.idxOf_lt_length_of_mem he
  have hk : k < p.edges.length := List.idxOf_lt_length_of_mem hf
  let y := p.getVert k
  let q := (p.drop (i + 1)).take (k - (i + 1))
  have hqend : (p.drop (i + 1)).getVert (k - (i + 1)) = y := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hef]
  have havoid (a : Bond) (ha : a.1 ∈ p.edges) (hind : p.edges.idxOf a.1 = i ∨
      p.edges.idxOf a.1 = k) : a.1 ∉ q.edges := by
    intro hmem
    dsimp [q] at hmem
    rw [edges_take_eq, edges_drop_eq] at hmem
    obtain ⟨j, hj, hv⟩ := List.getElem_of_mem hmem
    have hj' : j < k - (i + 1) := hj.trans_le (List.length_take_le _ _)
    have hindex : i + 1 + j < p.edges.length := by omega
    have hval : p.edges[i + 1 + j] = a.1 := by
      simpa only [List.getElem_take, List.getElem_drop] using hv
    have h := hp.isTrail.edges_nodup.getElem_inj_iff.mp
      (hval.trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)).symm)
    omega
  obtain ⟨qe, hqe⟩ := closed_walk q e (havoid e (List.idxOf_lt_length_iff.mp hi) (Or.inl rfl))
  obtain ⟨qef, _⟩ := closed_walk qe f (hqe ▸ havoid f (List.idxOf_lt_length_iff.mp hk) (Or.inr rfl))
  exact ⟨qef.copy rfl hqend⟩

theorem reverse_middle (horder : PathOrder) {ω : Config} {u v : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (hef : p.edges.idxOf e.1 < p.edges.idxOf f.1)
    {x : Site} (hx : x ∈ e.1) (hxu : x ∉ cluster (Function.update ω e false) u) :
    ∃ y ∈ f.1, y ∉ cluster (Function.update ω f false) v ∧
      cluster (Function.update (Function.update ω f false) e false) y =
        cluster (Function.update (Function.update ω e false) f false) x := by
  let i := p.edges.idxOf e.1
  let k := p.edges.idxOf f.1
  have hi : i < p.edges.length := List.idxOf_lt_length_of_mem ((horder ω u v he.2.1).1 p hp e he)
  have hk : k < p.edges.length := List.idxOf_lt_length_of_mem ((horder ω u v hf.2.1).1 p hp f hf)
  obtain ⟨hei, heu, _⟩ := before_after p hp (List.idxOf_lt_length_iff.mp hi)
  obtain ⟨hfk, hfu, _⟩ := before_after p hp (List.idxOf_lt_length_iff.mp hk)
  have hx' : x = p.getVert (i + 1) := by
    rw [hei, Sym2.mem_iff] at hx
    exact hx.resolve_left fun h => hxu (h ▸ reach_iff.mp heu)
  let y := p.getVert k
  refine ⟨y, hfk.symm ▸ Sym2.mem_mk_left _ _, fun hyv =>
    Auxiliary21.not_reach hf (hfu.trans (reach_iff.mpr hyv).symm), ?_⟩
  have hxy : (openGraph (Function.update (Function.update ω e false) f false)).Reachable x y := by
    rw [hx']
    exact middle_reach hp (List.idxOf_lt_length_iff.mp hi) (List.idxOf_lt_length_iff.mp hk) hef
  rw [close_comm ω f e]
  ext t
  simp only [← reach_iff]
  exact ⟨hxy.trans, hxy.symm.trans⟩

private theorem cut_side_cover {ω : Config} {u v w : Site} {e : Bond}
    (he : e ∈ pivotalBonds ω u v) (hw : w ∈ cluster ω u) :
    (openGraph (Function.update ω e false)).Reachable u w ∨
      (openGraph (Function.update ω e false)).Reachable v w := by
  by_cases h : (openGraph (Function.update ω e false)).Reachable u w
  · exact Or.inl h
  · right
    obtain ⟨p, hp⟩ := (reach_iff.mpr he.2.1).exists_isPath
    obtain ⟨q, hq⟩ := (reach_iff.mpr hw).exists_isPath
    have he' : e ∈ pivotalBonds ω u w := ⟨he.1, hw, fun h' => h (reach_iff.mpr h')⟩
    let j := p.edges.idxOf e.1
    let k := q.edges.idxOf e.1
    obtain ⟨hp₁, hp₂, hp₃⟩ := before_after p hp (Auxiliary21.mem_edges p he)
    obtain ⟨hq₁, hq₂, hq₃⟩ := before_after q hq (Auxiliary21.mem_edges q he')
    change e.1 = s(p.getVert j, p.getVert (j + 1)) at hp₁
    change e.1 = s(q.getVert k, q.getVert (k + 1)) at hq₁
    rcases Sym2.eq_iff.mp (hp₁.symm.trans hq₁) with heq | hswap
    · exact hp₃.symm.trans (heq.2.symm ▸ hq₃)
    · exact False.elim (Auxiliary21.not_reach he (hq₂.trans (hswap.2 ▸ hp₃)))

private theorem avoid_cut_of_same_side {ω σ : Config} (hσω : σ ≤ ω)
    {u v x y : Site} {e : Bond} (he : e ∈ pivotalBonds ω u v)
    {p : (openGraph σ).Walk x y} (hp : p.IsPath)
    (hxy : (openGraph (Function.update ω e false)).Reachable x y) :
    e.1 ∉ p.edges := by
  intro hpE
  obtain ⟨q, hq⟩ := (reach_iff.mpr he.2.1).exists_isPath
  obtain ⟨hqE, hqu, hqv⟩ := before_after q hq (Auxiliary21.mem_edges q he)
  obtain ⟨hpE, hpx, hpy⟩ := before_after p hp hpE
  have hsame := (lift_reach (update_false_le_update_false hσω e) hpx).symm.trans
    (hxy.trans (lift_reach (update_false_le_update_false hσω e) hpy).symm)
  rcases Sym2.eq_iff.mp (hqE.symm.trans hpE) with h₁ | h₂
  · exact Auxiliary21.not_reach he (hqu.trans ((h₁.1 ▸ hsame).trans (h₁.2 ▸ hqv)))
  · exact Auxiliary21.not_reach he (hqu.trans ((h₂.1 ▸ hsame.symm).trans (h₂.2 ▸ hqv)))

private theorem middle_of_sides {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (hef : p.edges.idxOf e.1 < p.edges.idxOf f.1)
    (hew : (openGraph (Function.update ω e false)).Reachable v w)
    (hfw : (openGraph (Function.update ω f false)).Reachable u w) :
    w ∈ cluster (Function.update (Function.update ω e false) f false)
      (p.getVert (p.edges.idxOf e.1 + 1)) := by
  have hemem := Auxiliary21.mem_edges p he
  have hfmem := Auxiliary21.mem_edges p hf
  obtain ⟨_, _, hxv⟩ := before_after p hp hemem
  obtain ⟨_, huy, _⟩ := before_after p hp hfmem
  have hxy := middle_reach hp hemem hfmem hef
  have hux := huy.trans (lift_reach (update_false_le_update_false (close_le ω e) f) hxy).symm
  obtain ⟨q, hq⟩ := (hxv.trans hew).exists_isPath
  exact reach_iff.mp (Auxiliary21.walk_avoid _ f q
    (avoid_cut_of_same_side (close_le ω e) hf hq (hux.symm.trans hfw)))

private theorem choose_tail {ω : Config} {u v : Site}
    {p : (openGraph ω).Walk u v} (huv : v ∈ cluster ω u) {k : ℕ}
    (hk : 2 ≤ k) (hkN : k ≤ pivotalDist ω u v) :
    ∃ a b : Bond, a ∈ pivotalBonds ω u v ∧ b ∈ pivotalBonds ω u v ∧
      p.edges.idxOf a.1 < p.edges.idxOf b.1 ∧ k ≤ (interval p a b).ncard ∧
      pivotalDist ω u v - k ≤
        ({g ∈ pivotalBonds ω u v | p.edges.idxOf g.1 < p.edges.idxOf a.1} : Set Bond).ncard ∧
      ∀ f : Bond,
        k < ({g ∈ pivotalBonds ω u v | p.edges.idxOf f.1 < p.edges.idxOf g.1} : Set Bond).ncard →
          p.edges.idxOf f.1 < p.edges.idxOf a.1 := by
  classical
  let N := pivotalDist ω u v
  let P := pivotalBonds ω u v
  let pos (a : Bond) := p.edges.idxOf a.1
  have hf : Set.InjOn pos P := fun a ha b _ hab => Subtype.ext
    ((List.idxOf_inj (Auxiliary21.mem_edges p ha)).mp hab)
  have hfin := pivotalBonds_finite huv
  let S := hfin.toFinset.image pos
  have hN : S.card = N := by
    rw [show S = hfin.toFinset.image pos from rfl, Finset.card_image_of_injOn]
    · exact (Set.ncard_eq_toFinset_card P hfin).symm
    · exact fun _ ha _ hb h => hf (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) h
  let ord := Finset.orderIsoOfFin S hN
  have hchoose (i : Fin N) : ∃ g : Bond, g ∈ P ∧ pos g = (ord i).1 := by
    obtain ⟨g, hg, he⟩ := Finset.mem_image.mp (ord i).2
    exact ⟨g, hfin.mem_toFinset.mp hg, he⟩
  choose t htP htpos using hchoose
  have ht : Function.Injective t := fun i j h => ord.injective (Subtype.ext
    ((htpos i).symm.trans ((congrArg pos h).trans (htpos j))))
  have hmon (i j : Fin N) : i < j ↔ p.edges.idxOf (t i).1 < p.edges.idxOf (t j).1 := by
    change _ ↔ pos (t i) < pos (t j)
    rw [htpos, htpos]
    exact ord.lt_iff_lt.symm
  let a : Fin N := ⟨N - k, by omega⟩
  let b : Fin N := ⟨N - 1, by omega⟩
  let tail (i : Fin k) : Fin N := ⟨N - k + i, by omega⟩
  let head (i : Fin (N - k)) : Fin N := ⟨i, by omega⟩
  have htail : Function.Injective tail := fun i j h => Fin.ext (by
    have := congrArg Fin.val h
    dsimp [tail] at this
    omega)
  have hhead : Function.Injective head := fun _ _ h => Fin.ext (congrArg (fun i : Fin N => i.val) h)
  have htcard := Set.ncard_range_of_injective (ht.comp htail)
  have hhcard := Set.ncard_range_of_injective (ht.comp hhead)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at htcard hhcard
  refine ⟨t a, t b, htP a, htP b, (hmon _ _).mp (by simp [a, b]; omega), ?_, ?_, ?_⟩
  · rw [← htcard]
    refine Set.ncard_le_ncard ?_ (hfin.subset fun _ hg => hg.1)
    rintro _ ⟨i, rfl⟩
    refine ⟨htP (tail i), ?_, ?_⟩
    · exact le_of_not_gt (fun hh => by
        have hh' := (hmon _ _).mpr hh
        change N - k + (i : ℕ) < N - k at hh'
        omega)
    · exact le_of_not_gt (fun hh => by
        have hh' := (hmon _ _).mpr hh
        change N - 1 < N - k + (i : ℕ) at hh'
        omega)
  · rw [← hhcard]
    refine Set.ncard_le_ncard ?_ (hfin.subset fun _ hg => hg.1)
    rintro _ ⟨i, rfl⟩
    exact ⟨htP (head i), (hmon _ _).mp i.2⟩
  · intro f hfcard
    by_contra! hfa
    have hsub : {g ∈ P | p.edges.idxOf f.1 < p.edges.idxOf g.1} ⊆ Set.range (t ∘ tail) := by
      intro g hg
      let z : S := ⟨pos g, Finset.mem_image.mpr ⟨g, hfin.mem_toFinset.mpr hg.1, rfl⟩⟩
      let j := ord.symm z
      have hj : t j = g := hf (htP j) hg.1 ((htpos j).trans
        (congrArg Subtype.val (ord.apply_symm_apply z)))
      have hlt : a < j := (hmon _ _).mpr (hj.symm ▸ hfa.trans_lt hg.2)
      have hj0 : N - k < j.val := hlt
      let i : Fin k := ⟨j.val - (N - k), by omega⟩
      have hji : tail i = j := Fin.ext (by dsimp [tail, i]; omega)
      exact ⟨i, by simp [Function.comp_apply, hji, hj]⟩
    exact (Nat.not_lt_of_ge ((Set.ncard_le_ncard hsub (Set.finite_range _)).trans
      (le_of_eq htcard))) hfcard

theorem interval_reverse (horder : PathOrder) {ω : Config} {u v : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v) :
    interval p.reverse f e = interval p e f := by
  have hmem := (horder ω u v he.2.1).1 p hp
  have hi := List.idxOf_lt_length_of_mem (hmem e he)
  have hj := List.idxOf_lt_length_of_mem (hmem f hf)
  ext g
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [pivotal_symm (u := v) (v := u)]
  by_cases hg : g ∈ pivotalBonds ω u v
  · have hk := List.idxOf_lt_length_of_mem (hmem g hg)
    simp only [hg, true_and, reverse_index hp (hmem e he), reverse_index hp (hmem f hf),
      reverse_index hp (hmem g hg)]
    omega
  · simp [hg]

private theorem pivotal_to_far {ω : Config} {u v w : Site} {e : Bond}
    (he : e ∈ pivotalBonds ω u v) (huw : w ∈ cluster ω u)
    (hvw : (openGraph (Function.update ω e false)).Reachable v w) : e ∈ pivotalBonds ω u w :=
  ⟨he.1, huw, fun h => Auxiliary21.not_reach he ((reach_iff.mpr h).trans hvw.symm)⟩

private theorem prefix_pivotals (horder : PathOrder) {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (_he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (huw : w ∈ cluster ω u) (hvw : (openGraph (Function.update ω f false)).Reachable v w) :
    interval p e f ⊆ pivotalBonds ω u w :=
  fun _ hg => pivotal_prefix horder hp hg.1 hf (pivotal_to_far hf huw hvw) hg.2.2

theorem reverse_lt {ω : Config} {u v : Site} {p : (openGraph ω).Walk u v}
    (hp : p.IsPath) {a b : Bond} (ha : a ∈ pivotalBonds ω u v) (hb : b ∈ pivotalBonds ω u v)
    (hab : p.edges.idxOf a.1 < p.edges.idxOf b.1) :
    p.reverse.edges.idxOf b.1 < p.reverse.edges.idxOf a.1 := by
  have ha' := Auxiliary21.mem_edges p ha
  have hb' := Auxiliary21.mem_edges p hb
  have hbnd := List.idxOf_lt_length_of_mem hb'
  rw [reverse_index hp ha', reverse_index hp hb']
  omega

private theorem reach_nested_cuts {ω : Config} {u v w : Site} {p : (openGraph ω).Walk u v}
    (hp : p.IsPath) {a b : Bond} (ha : a ∈ pivotalBonds ω u v) (hb : b ∈ pivotalBonds ω u v)
    (hab : p.edges.idxOf a.1 < p.edges.idxOf b.1)
    (hw : (openGraph (Function.update ω a false)).Reachable u w) :
    (openGraph (Function.update ω b false)).Reachable u w := by
  have hne : b.1 ≠ a.1 := fun h => (Nat.ne_of_gt hab) (congrArg p.edges.idxOf h)
  have hside := (Auxiliary21.key ω a p hp.isTrail.edges_nodup
    (Reachable.refl u) (Auxiliary21.not_reach ha)).2 b.1 (Auxiliary21.mem_edges p hb) hne
  exact lift_reach (update_false_le_update_false (close_le ω a) b)
    (avoid_unreachable_edge hw (hside.2 hab))

private theorem restrict_interval (horder : PathOrder) {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) {k : ℕ} (hk : 2 ≤ k)
    (hf : f ∈ pivotalBonds ω u v)
    {x : Site} (hx : x ∈ e.1) (hxu : x ∉ cluster (Function.update ω e false) u)
    {R : ℝ} (hR : ((cluster (Function.update (Function.update ω e false) f false) x).encard :
      ℝ≥0∞) ≤ ENNReal.ofReal R)
    (hcard : k ≤ (interval p e f ∩ pivotalBonds ω u w).ncard) :
    stretch ω u w k R := by
  let S := interval p e f ∩ pivotalBonds ω u w
  have hfin : S.Finite := (pivotalBonds_finite he.2.1).subset fun _ hg => hg.1.1
  change k ≤ S.ncard at hcard
  have hnon : S.Nonempty := (Set.ncard_pos hfin).mp (lt_of_lt_of_le (by omega) hcard)
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun a => p.edges.idxOf a.1)
    (by simpa only [Set.Finite.toFinset_nonempty] using hnon)
  have hgS : g ∈ S := hfin.mem_toFinset.mp hg
  have hg₁ := hgS.1.1
  have hg₂ := hgS.2
  have heg : p.edges.idxOf e.1 < p.edges.idxOf g.1 := by
    by_contra! hge
    have hsub : S ⊆ {e} := by
      intro a ha
      have hle := hmax a (hfin.mem_toFinset.mpr ha)
      have hane : p.edges.idxOf a.1 = p.edges.idxOf e.1 := by
        have := ha.1.2.1
        omega
      have hamem := (horder ω u v he.2.1).1 p hp a ha.1.1
      exact Set.mem_singleton_iff.mpr (Subtype.ext ((List.idxOf_inj hamem).mp hane))
    have h := Set.ncard_le_ncard hsub (Set.finite_singleton e)
    simp only [Set.ncard_singleton] at h
    exact (by omega : False)
  have he' := pivotal_prefix horder hp he hg₁ hg₂ heg.le
  obtain ⟨q, hq⟩ := (reach_iff.mpr he'.2.1).exists_isPath
  refine ⟨q, hq, e, g, he', hg₂, strict_order_transfer horder hp hq he hg₁ he' hg₂ heg,
    hcard.trans (Set.ncard_le_ncard ?_ ((pivotalBonds_finite he'.2.1).subset
      fun _ ha => ha.1)), x, hx, hxu, ?_⟩
  · intro a ha
    exact ⟨ha.2, order_transfer horder hp hq he ha.1.1 he' ha.2 ha.1.2.1,
      order_transfer horder hp hq ha.1.1 hg₁ ha.2 hg₂ (hmax a (hfin.mem_toFinset.mpr ha))⟩
  · exact (ENat.toENNReal_mono (Set.encard_mono
      (middle_subset horder hp he hg₁ hf hx heg hgS.1.2.2))).trans hR

private theorem stretch_to_far (horder : PathOrder) {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (huw : w ∈ cluster ω u) (hvw : (openGraph (Function.update ω f false)).Reachable v w)
    {x : Site} (hx : x ∈ e.1) (hxu : x ∉ cluster (Function.update ω e false) u)
    {R : ℝ} (hsize : ((cluster (Function.update (Function.update ω e false) f false) x).encard :
      ℝ≥0∞) ≤ ENNReal.ofReal R)
    {k : ℕ} (hk : 2 ≤ k) (hcard : k ≤ (interval p e f).ncard) :
    stretch ω u w k R := by
  refine restrict_interval horder hp he hk hf hx hxu hsize ?_
  rwa [Set.inter_eq_left.mpr (prefix_pivotals horder hp he hf huw hvw)]

private theorem distance_suffix (horder : PathOrder) {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {f : Bond} (hf : f ∈ pivotalBonds ω u v)
    (hvw : w ∈ cluster ω v) (hfw : (openGraph (Function.update ω f false)).Reachable u w) :
    ({g ∈ pivotalBonds ω u v | p.edges.idxOf f.1 < p.edges.idxOf g.1} : Set Bond).ncard ≤
      pivotalDist ω v w := by
  apply Set.ncard_le_ncard _ (pivotalBonds_finite hvw)
  intro g hg
  exact pivotal_prefix horder hp.reverse (pivotal_symm.mp hg.1) (pivotal_symm.mp hf)
    (pivotal_to_far (pivotal_symm.mp hf) hvw hfw) (reverse_lt hp hf hg.1 hg.2).le

theorem stretch_dist {ω : Config} {u v : Site} {m : ℕ} {R : ℝ}
    (h : stretch ω u v m R) : m ≤ pivotalDist ω u v := by
  obtain ⟨p, _, e, f, he, _, _, hm, _⟩ := h
  exact hm.trans (Set.ncard_le_ncard (fun _ hg => hg.1) (pivotalBonds_finite he.2.1))

theorem middle_subset_cluster {ω : Config} {u v : Site}
    {p : (openGraph ω).Walk u v} {e f : Bond} :
    cluster (Function.update (Function.update ω e false) f false)
      (p.getVert (p.edges.idxOf e.1 + 1)) ⊆ cluster ω u := by
  intro w hw
  have h := (show (openGraph ω).Reachable u _ from ⟨p.take (p.edges.idxOf e.1 + 1)⟩)
  exact reach_iff.mp (h.trans (lift_reach
    ((close_le (Function.update ω e false) f).trans (close_le ω e)) (reach_iff.mpr hw)))

theorem outside_middle (horder : PathOrder) {ω : Config} {u v w : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (hef : p.edges.idxOf e.1 < p.edges.idxOf f.1)
    (huw : w ∈ cluster ω u) {R : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hcard : m ≤ (interval p e f).ncard)
    (hsize : ((cluster (Function.update (Function.update ω e false) f false)
      (p.getVert (p.edges.idxOf e.1 + 1))).encard : ℝ≥0∞) ≤ ENNReal.ofReal R) :
    w ∈ cluster (Function.update (Function.update ω e false) f false)
        (p.getVert (p.edges.idxOf e.1 + 1)) ∨
      stretch ω u w m R ∨ stretch ω v w m R := by
  have hpE := (horder ω u v he.2.1).1 p hp e he
  have hpF := (horder ω u v he.2.1).1 p hp f hf
  obtain ⟨hx, _, hxv⟩ := before_after p hp hpE
  have hxm : p.getVert (p.edges.idxOf e.1 + 1) ∈ e.1 :=
    (congrArg (fun f : Sym2 Site => p.getVert (p.edges.idxOf e.1 + 1) ∈ f) hx.symm).mp
      (Sym2.mem_mk_right _ _)
  have hxn : p.getVert (p.edges.idxOf e.1 + 1) ∉ cluster (Function.update ω e false) u :=
    fun h => Auxiliary21.not_reach he ((reach_iff.mpr h).trans hxv)
  have hvw := reach_iff.mp ((reach_iff.mpr he.2.1).symm.trans (reach_iff.mpr huw))
  rcases cut_side_cover hf huw with hfw | hfw
  · rcases cut_side_cover he huw with hew | hew
    · obtain ⟨y, hy, hyv, heq⟩ := reverse_middle horder hp he hf hef hxm hxn
      refine Or.inr (Or.inr (stretch_to_far horder hp.reverse (pivotal_symm.mp hf)
        (pivotal_symm.mp he) hvw hew hy hyv ?_ hm ?_))
      · rwa [heq]
      · rwa [interval_reverse horder hp he hf]
    · exact Or.inl (middle_of_sides hp he hf hef hew hfw)
  · exact Or.inr (Or.inl (stretch_to_far horder hp he hf huw hfw hxm hxn hsize hm hcard))

theorem tail_mass_right (horder : PathOrder) {ω : Config} {u v : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e f : Bond}
    (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (hef : p.edges.idxOf e.1 < p.edges.idxOf f.1)
    {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hcard : m ≤ (interval p e f).ncard)
    (hN : k ≤ pivotalDist ω u v)
    (htail : k < ({g ∈ pivotalBonds ω u v | p.edges.idxOf f.1 < p.edges.idxOf g.1} :
      Set Bond).ncard)
    (hbig : pivotalDist ω u v ≤ 8 *
      ({g ∈ pivotalBonds ω u v | p.edges.idxOf f.1 < p.edges.idxOf g.1} : Set Bond).ncard)
    (hsizeN : pivotalDist ω u v ≤ 8 * (pivotalDist ω u v - k))
    {R : ℝ}
    (hsize : ((cluster (Function.update (Function.update ω e false) f false)
      (p.getVert (p.edges.idxOf e.1 + 1))).encard : ℝ≥0∞) ≤ ENNReal.ofReal R) :
    let M := cluster (Function.update (Function.update ω e false) f false)
      (p.getVert (p.edges.idxOf e.1 + 1))
    ∃ D ⊆ cluster ω u, M.encard ≤ D.encard ∧ ∀ w ∈ D,
      (stretch ω u w k R ∧ pivotalDist ω u v ≤ 8 * pivotalDist ω u w) ∨
      (stretch ω v w k R ∧ pivotalDist ω u v ≤ 8 * pivotalDist ω v w) := by
  intro M
  obtain ⟨a, b, ha, hb, hab, habC, haC, hlast⟩ := choose_tail (p := p) he.2.1 hk hN
  have hfa := hlast f htail
  let x := p.getVert (p.edges.idxOf e.1 + 1)
  let z := p.getVert (p.edges.idxOf a.1 + 1)
  let Z := cluster (Function.update (Function.update ω a false) b false) z
  obtain ⟨heE, _, hxv⟩ := before_after p hp (Auxiliary21.mem_edges p he)
  obtain ⟨haE, _, hzv⟩ := before_after p hp (Auxiliary21.mem_edges p ha)
  have hxE : x ∈ e.1 :=
    (congrArg (fun b : Sym2 Site => x ∈ b) heE.symm).mp (Sym2.mem_mk_right _ _)
  have hzE : z ∈ a.1 :=
    (congrArg (fun b : Sym2 Site => z ∈ b) haE.symm).mp (Sym2.mem_mk_right _ _)
  have hxCut : x ∉ cluster (Function.update ω e false) u :=
    fun h => Auxiliary21.not_reach he ((reach_iff.mpr h).trans hxv)
  have hzCut : z ∉ cluster (Function.update ω a false) u :=
    fun h => Auxiliary21.not_reach ha ((reach_iff.mpr h).trans hzv)
  by_cases hZ : (Z.encard : ℝ≥0∞) ≤ ENNReal.ofReal R
  · refine ⟨M, middle_subset_cluster, le_rfl, fun w hw => Or.inr ?_⟩
    have huw := middle_subset_cluster hw
    have hvw := reach_iff.mp ((reach_iff.mpr he.2.1).symm.trans (reach_iff.mpr huw))
    obtain ⟨_, huf, _⟩ := before_after p hp (Auxiliary21.mem_edges p hf)
    have hxm := middle_reach hp (Auxiliary21.mem_edges p he) (Auxiliary21.mem_edges p hf) hef
    have hux := huf.trans (lift_reach (update_false_le_update_false (close_le ω e) f) hxm).symm
    have hfw := hux.trans (lift_reach (update_false_le_update_false (close_le ω e) f) (reach_iff.mpr hw))
    have haw := reach_nested_cuts hp hf ha hfa hfw
    obtain ⟨y, hy, hyv, heq⟩ := reverse_middle horder hp ha hb hab hzE hzCut
    refine ⟨stretch_to_far horder hp.reverse (pivotal_symm.mp hb) (pivotal_symm.mp ha)
      hvw haw hy hyv ?_ hk ?_, hbig.trans (Nat.mul_le_mul_left 8 (distance_suffix horder hp hf hvw hfw))⟩
    · rwa [heq]
    · rwa [interval_reverse horder hp ha hb]
  · refine ⟨Z, middle_subset_cluster, ?_, fun w hw => Or.inl ?_⟩
    · exact ENat.toENNReal_le.mp (hsize.trans (lt_of_not_ge hZ).le)
    have huw := middle_subset_cluster hw
    have haw := hzv.symm.trans (lift_reach (close_le (Function.update ω a false) b) (reach_iff.mpr hw))
    have hfw := reach_nested_cuts hp.reverse (pivotal_symm.mp ha) (pivotal_symm.mp hf)
      (reverse_lt hp hf ha hfa) haw
    refine ⟨stretch_to_far horder hp he hf huw hfw hxE hxCut hsize hk (hkm.trans hcard), ?_⟩
    apply hsizeN.trans (Nat.mul_le_mul_left 8 (haC.trans ?_))
    apply Set.ncard_le_ncard _ (pivotalBonds_finite huw)
    exact fun g hg => pivotal_prefix horder hp hg.1 ha (pivotal_to_far ha huw haw) hg.2.le

theorem split_stretch (horder : PathOrder) {ω : Config} {u v w : Site}
    (huw : w ∈ cluster ω u) {m : ℕ} (hm : 8 ≤ m) {R : ℝ}
    (h : stretch ω u v m R) :
    stretch ω u w ((m + 1) / 2) R ∨ stretch ω v w ((m + 1) / 2) R := by
  obtain ⟨p, hp, e, f, he, hf, hef, hcard, x, hx, hxu, hsize⟩ := h
  let S := interval p e f
  let A := S ∩ pivotalBonds ω u w
  let B := S ∩ pivotalBonds ω v w
  change m ≤ S.ncard at hcard
  have hfin : S.Finite := (pivotalBonds_finite he.2.1).subset fun _ ha => ha.1
  have hsub : S ⊆ A ∪ B := by
    intro a ha
    exact (pivotal_cover huw ha.1).imp (fun h => ⟨ha, h⟩) (fun h => ⟨ha, h⟩)
  have hn := (Set.ncard_le_ncard hsub
    ((hfin.subset inter_subset_left).union (hfin.subset inter_subset_left))).trans
      (Set.ncard_union_le A B)
  have hk : 2 ≤ (m + 1) / 2 := by omega
  by_cases hA : (m + 1) / 2 ≤ A.ncard
  · exact Or.inl (restrict_interval horder hp he hk hf hx hxu hsize hA)
  · have hB : (m + 1) / 2 ≤ B.ncard := by omega
    obtain ⟨y, hy, hyv, hEq⟩ := reverse_middle horder hp he hf hef hx hxu
    refine Or.inr (restrict_interval horder hp.reverse (pivotal_symm.mp hf) hk
      (pivotal_symm.mp he) hy hyv ?_ ?_)
    · rwa [hEq]
    · rwa [interval_reverse horder hp he hf]

theorem stretch_mono {ω : Config} {u v : Site} {m m' : ℕ} {R : ℝ}
    (hm : m' ≤ m) (h : stretch ω u v m R) : stretch ω u v m' R := by
  obtain ⟨p, hp, e, f, he, hf, hef, hcard, x, hx, hxu, hsize⟩ := h
  exact ⟨p, hp, e, f, he, hf, hef, hm.trans hcard, x, hx, hxu, hsize⟩

theorem end_vertex_of_witness {ω : Config} {u v : Site}
    {p : (openGraph ω).Walk u v} (hp : p.IsPath) {e : Bond}
    (he : e ∈ pivotalBonds ω u v) {x : Site} (hx : x ∈ e.1)
    (hxu : x ∉ cluster (Function.update ω e false) u) :
    x = p.getVert (p.edges.idxOf e.1 + 1) := by
  obtain ⟨hei, heu, _⟩ := before_after p hp (Auxiliary21.mem_edges p he)
  rw [hei, Sym2.mem_iff] at hx
  exact hx.resolve_left fun h => hxu (h ▸ reach_iff.mp heu)

end Auxiliary89
end Z6

end
