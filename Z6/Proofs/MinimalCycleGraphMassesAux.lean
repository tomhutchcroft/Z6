module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.PathDeficitsLeClosingCycleAux
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
public import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Spatial.PivotalPathSwitching
import Z6.Assembly.SwitchingLemma
import Z6.Proofs.TwoSeededCycleSwitchingAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.Rerooting
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import all Z6.Proofs.AttachmentRowMarginalAndLossBounds
import all Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ChiDerivLeChiSq
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Assembly.ShapeScoreUntruncated
import all Z6.Proofs.MarkedSameEndPairTestContactBound
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import Z6.Proofs.LastVisitPairDeletionBound
/-! # Opening the internal edges of a minimal loop core -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped ENat NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary2974.MinimalCycleGraphMasses
open Finset Equiv Equiv.Perm
variable {v s L : ℕ} {β : ℝ≥0}
open Auxiliary574 Auxiliary107
noncomputable section
abbrev SetS := Set Site
/-- Orient retained contacts outwards from r. Colours distinguish the two lobes when r is unmarked. -/
structure Core (v s : ℕ) where
  a : Fin s → Fin v
  b : Fin s → Fin v
  i : Fin v
  j : Fin v
  ij : i ≠ j
  ll : ∀ k, a k ≠ b k
  r : Fin v
  side : Fin v → Bool
  si : side i = true
  sj : side j = false
  sr : side r = true
  br : ∀ k, b k ≠ r
  same : ∀ k, a k ≠ r → side (a k) = side (b k)
  strip : r = i → ∀ x, x ≠ r → side x = false
  sz : s + (insert r ({i,j} : Finset _)).card = v + (univ.filter fun k => a k = r).card
  small : (univ.filter fun k => a k = r).card ≤ 4
  kind : (univ.filter fun k => a k = r).card = 4 ↔ r ≠ i
  cut : ∀ f : Fin v → Bool, (∃ x, f x ≠ f r) → 2 ≤ (univ.filter fun k => f (a k) ≠ f (b k)).card
namespace Core
variable (g : Core v s)
def D := univ.filter fun k => g.a k = g.r
def E := univ.filter fun k => g.a k ≠ g.r
theorem parts : g.D.card + g.E.card = s := by
  simpa only [D,E,Ne,card_univ,Fintype.card_fin] using
    card_filter_add_card_filter_not (s := univ) fun k => g.a k = g.r
theorem szE : g.E.card + (insert g.r ({g.i,g.j} : Finset _)).card = v := by
  have h : s+(insert g.r ({g.i,g.j} : Finset _)).card = v + g.D.card := g.sz; have := g.parts
  omega
theorem source (k : g.D) : g.a k = g.r := (mem_filter.mp k.2).2
theorem other (k : g.E) : g.a k ≠ g.r := (mem_filter.mp k.2).2
abbrev rep (b : Bool) := if b then g.i else g.j
theorem color (b) : g.side (g.rep b) = b := by cases b <;> simp [rep,g.si,g.sj]
theorem off {x} (hx : x ≠ g.r) : g.rep (g.side x) ≠ g.r := by
  intro he; have eq : g.side x = true := (g.color _).symm.trans ((congrArg g.side he).trans g.sr)
  have hr : g.i = g.r := by simpa [eq,rep] using he
  exact Bool.false_ne_true ((g.strip hr.symm _ hx).symm.trans eq)
def fan (b) := g.D.filter fun k => g.side (g.b k) = b
theorem fan_bound (x) (hx : x ≠ g.r) (b) (hb : g.side x = b) : 2 ≤ (g.fan b).card := by
  let f (u) := decide (u ≠ g.r ∧ g.side u = b); refine (g.cut f ⟨x, by simp [f,hx,hb]⟩).trans (card_le_card ?_)
  intro k hk
  by_cases he : g.a k = g.r
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩, by simpa [f,he,g.br] using (mem_filter.mp hk).2⟩
  simp [f,he,g.br,g.same k he] at hk
theorem fans : (g.fan true).card + (g.fan false).card = g.D.card := by
  simpa [fan] using card_filter_add_card_filter_not (s := g.D) fun k => g.side (g.b k) = true
theorem maxfan (b) : (g.fan b).card ≤ 3 := by
  have h := g.fans; have h1 : g.D.card ≤ 4 := g.small
  have h2 : g.D.card = 4 ↔ g.r ≠ g.i := g.kind; have h3 := g.fan_bound g.j (by have := g.sr; have := g.sj; grind) false g.sj
  cases b
  · by_cases hr : g.r = g.i
    · omega
    have := g.fan_bound g.i (Ne.symm hr) true g.si; omega
  omega
-- Two nonempty colour classes in a lobe would need four retained contacts.
theorem flat {α : Type} (f : Fin v → α) (h : ∀ k : g.E, f (g.a k) = f (g.b k)) (x) (hx : x ≠ g.r) : f x = f (g.rep (g.side x)) := by
  by_contra hn; let z := g.rep (g.side x)
  have part (y : Fin v) (hy : y ≠ g.r) (hy' : g.side y = g.side x) : 2 ≤ ((g.fan (g.side x)).filter fun k => f (g.b k) = f y).card := by
    let d (u) := decide (u ≠ g.r ∧ g.side u = g.side x ∧ f u = f y); refine (g.cut d ⟨y, by simp [d,hy,hy']⟩).trans (card_le_card ?_)
    intro k hk
    by_cases he : g.a k = g.r
    · simpa [fan,D,d,he,g.br] using (mem_filter.mp hk).2
    · have heq : f (g.a k) = f (g.b k) := h ⟨k,mem_filter.mpr ⟨mem_univ _,he⟩⟩
      simp [d,he,g.br,heq,g.same k he] at hk
  have h1 := part x hx rfl; have h2 := (part z (g.off hx) (g.color _)).trans (card_le_card
    (show ((g.fan (g.side x)).filter fun k => f (g.b k) = f z) ⊆ (g.fan (g.side x)).filter fun k => ¬ f (g.b k) = f x from by
        intro k hk; exact mem_filter.mpr ⟨(mem_filter.mp hk).1,fun he => hn (he.symm.trans (mem_filter.mp hk).2)⟩))
  have := card_filter_add_card_filter_not (s := g.fan (g.side x)) fun k => f (g.b k) = f x; have := g.maxfan (g.side x); omega
-- The roots and changes along E determine the colouring, so cardinality gives surjectivity.
theorem splitEdge (k : g.E) : ∃ f : Fin v → Bool, (∀ b, f (g.rep b) = false) ∧ (∀ l : g.E, f (g.a l) ≠ f (g.b l) ↔ l = k) ∧
      ∀ c, ∃ x : g.D, g.side (g.b x) = g.side (g.b k) ∧ f (g.b x) = c := by
  let S := insert g.r ({g.i,g.j} : Finset _); have hrep (b) : g.rep b ∈ S := by cases b <;> simp [S,rep]
  let code (f : Fin v → Bool) : (S → Bool) × (g.E → Bool) := (fun z => f z,fun e => xor (f (g.a e)) (f (g.b e))); have hi : Function.Injective code := by
    intro f h eq; simp only [code, Prod.mk.injEq,funext_iff] at eq
    have h0 (l : g.E) : xor (f (g.a l)) (h (g.a l)) = xor (f (g.b l)) (h (g.b l)) := by
      exact (show ∀ a b c d : Bool, xor a b = xor c d → xor a c = xor b d by decide) _ _ _ _ (eq.2 l)
    funext u
    by_cases hu : u = g.r
    · exact eq.1 ⟨u,by simp [S,hu]⟩
    have ht := g.flat (fun x => xor (f x) (h x)) h0 u hu; have e : f (g.rep (g.side u)) = h (g.rep (g.side u)) := eq.1 ⟨_,hrep _⟩
    simpa [e] using ht
  have hcard : Fintype.card (Fin v → Bool) = Fintype.card ((S → Bool) × (g.E → Bool)) := by
    simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin, Fintype.card_coe,← pow_add,add_comm S.card, S,g.szE]
  obtain ⟨f,hf⟩ := (Fintype.bijective_iff_injective_and_card code).mpr ⟨hi,hcard⟩ |>.surjective
    (fun _ => false,fun l => decide (l = k))
  simp only [code,Prod.mk.injEq,funext_iff] at hf; have hc (l : g.E) : f (g.a l) ≠ f (g.b l) ↔ l = k := by rw [← Bool.xor_iff_ne,hf.2]; simp
  refine ⟨f,fun b => hf.1 ⟨_,hrep b⟩,hc,fun c => ?_⟩
  let F (u) := if u ≠ g.r ∧ g.side u = g.side (g.b k) then f u else !c
  have hn : F (g.a k) ≠ F (g.b k) := by simpa [F,g.other,g.br,g.same k (g.other k)] using (hc k).mpr rfl
  have h := g.cut F (by by_contra! h; exact hn ((h _).trans (h _).symm))
  by_contra! hh; have hs : (univ.filter fun l => F (g.a l) ≠ F (g.b l)) ⊆ {k.val} := by
    intro l hl; have he := (mem_filter.mp hl).2
    by_cases ha : g.a l = g.r
    · have hne : g.side (g.b l) = g.side (g.b k) → f (g.b l) ≠ c := hh ⟨l,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      simp [F,ha,g.br] at he; grind
    · refine mem_singleton.mpr (congrArg Subtype.val ((hc ⟨l,mem_filter.mpr ⟨mem_univ _,ha⟩⟩).mp ?_))
      simp [F,ha,g.br,g.same l ha] at he; grind
  exact absurd (h.trans (card_le_card hs)) (by simp)
abbrev Data := Σ A : Fin v → Shape, (A g.i) × (A g.j) × ((k : Fin s) → A (g.a k)) × ((k : Fin s) → A (g.b k))
variable {g} (t : g.Data)
abbrev X (k : Fin s) : Site := t.2.2.2.1 k
abbrev Y (k : Fin s) : Site := t.2.2.2.2 k
abbrev edge (k : g.E) := contact (X t k) (Y t k)
def cuts := univ.image (edge t)
def Live (ω : Cfg) : Prop := 0 ∈ t.1 g.r ∧ (∀ e ∈ cuts t, ω e = true) ∧ setBonds (cuts t) false ω ∈ tupleEvent t.1
variable {t} {ω : Cfg}
theorem atShape {σ : Cfg} (h : σ ∈ tupleEvent t.1) {u : Fin v} {z : Site} (hz : z ∈ t.1 u) : cluster σ z = t.1 u := Auxiliary1017.cl_at (h.1 _) hz
theorem unique {σ : Cfg} (h : σ ∈ tupleEvent t.1) {u w : Fin v} {z : Site} (hz : z ∈ t.1 u) (hz' : z ∈ t.1 w) : u = w :=
  h.2 (Finset.coe_injective ((atShape h hz).symm.trans (atShape h hz')))
theorem diff {σ : Cfg} (h : σ ∈ tupleEvent t.1) (k : Fin s) : X t k ≠ Y t k := by
  intro he; have hx : X t k ∈ t.1 (g.a k) := (t.2.2.2.1 k).2
  rw [he] at hx; exact g.ll k (unique h hx (t.2.2.2.2 k).2)
theorem cut_inj {σ : Cfg} (h : σ ∈ tupleEvent t.1) : Function.Injective (edge t) := by
  intro k l he; obtain ⟨f,_,hf,_⟩ := g.splitEdge k
  have hne := (hf k).mpr rfl; symm
  apply (hf l).mp
  rcases (Auxiliary107.contact_eq (diff h k) (diff h l)).mp he with ⟨a,b⟩|⟨a,b⟩
  · have e1 := unique h (t.2.2.2.1 k).2 (a.symm ▸ (t.2.2.2.1 l).2 : X t k ∈ t.1 (g.a l))
    have e2 := unique h (t.2.2.2.2 k).2 (b.symm ▸ (t.2.2.2.2 l).2 : Y t k ∈ t.1 (g.b l))
    rwa [← e1,← e2]
  · have e1 := unique h (t.2.2.2.1 k).2 (a.symm ▸ (t.2.2.2.2 l).2 : X t k ∈ t.1 (g.b l))
    have e2 := unique h (t.2.2.2.2 k).2 (b.symm ▸ (t.2.2.2.1 l).2 : Y t k ∈ t.1 (g.a l)); rw [← e1,← e2]; exact hne.symm
theorem Live.colour (h : Live t ω) (f : Fin v → Bool) (σ : Cfg) (hs : σ ≤ ω) (he : ∀ k : g.E, σ (edge t k) = true → f (g.a k) = f (g.b k))
    {u : Fin v} {x : Site} (hx : x ∈ t.1 u) {z : Site} (hz : z ∈ cluster σ x) : ∃ l, z ∈ t.1 l ∧ f l = f u := by
  induction hz with
  | refl => exact ⟨u,hx,rfl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨l,hyl,hl⟩ := ih; let e : Bond := ⟨s(y,z),Sym2.mk_isDiag_iff.not.mpr hyz.1⟩
    have ho : σ e = true := hyz.2
    by_cases hcut : e ∈ cuts t
    · obtain ⟨k,_,hk⟩ := mem_image.mp hcut
      have h1 := he k (hk.symm ▸ ho); have hv := congrArg Subtype.val hk
      rw [edge, contact_val (diff h.2.2 k)] at hv
      rcases Sym2.eq_iff.mp hv with ⟨a,b⟩|⟨a,b⟩
      · have eq := unique h.2.2 hyl (a ▸ (t.2.2.2.1 k).2 : y ∈ t.1 (g.a k))
        exact ⟨_,b ▸ (t.2.2.2.2 k).2,h1.symm.trans (eq ▸ hl)⟩
      · have eq := unique h.2.2 hyl (b ▸ (t.2.2.2.2 k).2 : y ∈ t.1 (g.b k))
        exact ⟨_,a ▸ (t.2.2.2.1 k).2,h1.trans (eq ▸ hl)⟩
    refine ⟨l,?_,hl⟩
    rw [← mem_coe,← atShape h.2.2 hyl]; exact Relation.ReflTransGen.single ⟨hyz.1, (ite_eq_right hcut).trans
      (Bool.le_iff_imp.mp (hs e) ho)⟩
theorem Live.root (h : Live t ω) : cluster ω 0 = t.1 g.r := by
  refine Set.Subset.antisymm (fun z hz => ?_) ?_
  · obtain ⟨l,hl,he⟩ := h.colour (fun x => decide (x = g.r)) ω le_rfl
      (fun k _ => by simp [g.other,g.br]) h.1 hz
    simp at he; exact he ▸ hl
  · rw [← atShape h.2.2 h.1]
    exact cluster_mono (Auxiliary1017.close_le _ _) _
abbrev mark (t : g.Data) (b : Bool) : Site := if b then t.2.1 else t.2.2.1
theorem m_mem (t : g.Data) (b) : mark t b ∈ t.1 (g.rep b) := by
  cases b <;> simp [mark,rep]
theorem Live.merged (h : Live t ω) {l : Fin v} (hl : l ≠ g.r) {x : Site} (hx : x ∈ t.1 l) : cluster ω x = cluster ω (mark t (g.side l)) := by
  choose p hp using h.2.2.1
  have hh {u : Fin v} {a : Site} (ha : a ∈ t.1 u) : cluster ω a = cluster ω (p u) :=
    cluster_eq_of_mem (cluster_mono (Auxiliary1017.close_le _ _) _ (by rw [hp]; exact ha))
  refine (hh hx).trans ((g.flat (fun u => cluster ω (p u)) ?_ l hl).trans (hh (m_mem t _)).symm)
  intro k; rw [← hh (t.2.2.2.1 k).2,← hh (t.2.2.2.2 k).2]
  symm; exact cluster_eq_of_mem (Relation.ReflTransGen.single ⟨diff h.2.2 k, by
    have ho := h.2.1 (edge t k) (mem_image_of_mem _ (mem_univ _))
    simpa only [edge,contact,dite_eq_left (diff h.2.2 k)] using ho⟩)
theorem Live.distinct (h : Live t ω) {b b'} (he : cluster ω (mark t b) = cluster ω (mark t b')) : b = b' := by
  have hx := mem_cluster_self ω (mark t b); rw [he] at hx
  obtain ⟨l,hl,he'⟩ := h.colour g.side ω le_rfl (fun k _ => g.same k (g.other k)) (m_mem t _) hx
  rwa [unique h.2.2 hl (m_mem t _),g.color,g.color] at he'
theorem Live.root_iff (h : Live t ω) (b) : cluster ω (mark t b) = cluster ω 0 ↔ g.rep b = g.r := by
  rw [h.root]
  constructor
  · intro he
    exact unique h.2.2 (m_mem t b) (show mark t b ∈ (t.1 g.r : SetS) by rw [← he]; exact mem_cluster_self _ _)
  intro he; have hm := m_mem t b
  rw [he] at hm; rw [← mem_coe,← h.root] at hm
  rw [← h.root]; exact cluster_eq_of_mem hm
@[expose] def armSet (ω : Cfg) (x y w : Site) := pivotalBonds ω x y ∩ pivotalBonds ω x w
-- The isolated cut witnesses pivotality to both the other endpoint and the mark.
theorem Live.pivot (h : Live t ω) (k : g.E) : ∃ x y : g.D, x ≠ y ∧ g.side (g.b x) = g.side (g.b y) ∧
    edge t k ∈ armSet ω (Y t x) (Y t y) (mark t (g.side (g.b x))) := by
  obtain ⟨f,hj,hf,hit⟩ := g.splitEdge k; obtain ⟨x,hxs,hx⟩ := hit true
  obtain ⟨y,hys,hy⟩ := hit false; have hp {u : Fin v} {z : Site} (hu : u ≠ g.r) (hz : z ∈ t.1 u) (hc : f u = false)
      (hs : g.side u = g.side (g.b x)) : edge t k ∈ pivotalBonds ω (Y t x) z := by
    refine ⟨h.2.1 _ (mem_image_of_mem _ (mem_univ k)),?_,?_⟩
    · rw [h.merged (g.br x) (t.2.2.2.2 x).2,← hs,← h.merged hu hz]
      exact mem_cluster_self _ _
    intro he; have heq (l : g.E) (ho : Function.update ω (edge t k) false (edge t l) = true) : f (g.a l) = f (g.b l) := by
      by_contra hn; rw [(hf l).mp hn,Function.update_self] at ho
      contradiction
    obtain ⟨m,hm,he'⟩ := h.colour f _ (show Function.update ω (edge t k) false ≤ ω by
      intro e; by_cases he : e = edge t k <;> simp [he]) heq (t.2.2.2.2 x).2 he
    rw [unique h.2.2 hm hz,hc,hx] at he'
    contradiction
  exact ⟨x,y,by rintro rfl; simp_all,hxs.trans hys.symm, hp (g.br _) (t.2.2.2.2 y).2 hy (hys.trans hxs.symm),
    hp (g.off (g.br _)) (m_mem t _) (hj _) (g.color _)⟩
theorem Data_ext {t' : g.Data} (h : Live t ω) (h' : Live t' ω)
    (hr : t.2.1.val = t'.2.1.val) (hm : t.2.2.1.val = t'.2.2.1.val) (hx : X t = X t') (hy : Y t = Y t') : t = t' := by
  have hr' : cuts t = cuts t' := by unfold cuts edge; rw [hx,hy]
  have he := h'.2.2; rw [← hr'] at he
  have ha : t.1 = t'.1 := by
    funext u; have hc : ∃ k, g.a k = u ∨ g.b k = u := by
      by_contra! hn; let d := fun x => decide (x = u)
      have hh := g.cut d (if hu : u = g.r then ⟨g.j,by have := g.sr; have := g.sj; simp [d,hu]; grind⟩
        else ⟨u,by simp [d, Ne.symm hu]⟩)
      simp [d,fun k => (hn k).1,fun k => (hn k).2] at hh
    obtain ⟨k, rfl|rfl⟩ := hc
    · exact coe_injective ((atShape h.2.2 (t.2.2.2.1 k).2).symm.trans
        ((congrArg (cluster _) (congrFun hx k)).trans (atShape he (t'.2.2.2.1 k).2)))
    · exact coe_injective ((atShape h.2.2 (t.2.2.2.2 k).2).symm.trans
        ((congrArg (cluster _) (congrFun hy k)).trans (atShape he (t'.2.2.2.2 k).2)))
  obtain ⟨A,r,w,x,y⟩ := t; obtain ⟨A',r',w',x',y'⟩ := t'
  change A = A' at ha; subst A'
  exact congrArg (Sigma.mk A) (Prod.ext (Subtype.ext hr) (Prod.ext (Subtype.ext hm)
    (Prod.ext (funext fun k => Subtype.ext (congrFun hx k)) (funext fun k => Subtype.ext (congrFun hy k)))))
abbrev Out (g : Core v s) := (Bool → Site) × (g.D → Site) × (g.D → Site)
def report (u : {t : g.Data // Live t ω}) : g.Out := (mark u.val, fun k => X u.val k, fun k => Y u.val k)
abbrev col (x : g.D) := g.side (g.b x)
def Good (p : g.D × g.D) := p.1 ≠ p.2 ∧ col p.1 = col p.2
def pool (ω : Cfg) (o : g.Out) (p : g.D × g.D) : Finset Bond := let x := o.2.2 p.1
  let y := o.2.2 p.2
  if h : y ∈ cluster ω x then
    (show (armSet ω x y (o.1 (col p.1))).Finite from (pivotalBonds_finite h).subset Set.inter_subset_left).toFinset
  else ∅
def pairs (g : Core v s) := univ.filter (Good (g := g))
def bank (ω : Cfg) (o : g.Out) := g.pairs.biUnion (pool ω o)
theorem copies (o : g.Out) : ENat.card (report (g := g) (ω := ω) ⁻¹' {o}) ≤ (↑(2 * (bank ω o).card : ℕ) : ℕ∞) ^ g.E.card := by
  obtain ⟨enc,hi⟩ := Countable.exists_injective_nat Site; let F := report (g := g) (ω := ω) ⁻¹' {o}
  let tag (b : F) (k : g.E) : Bool × bank ω o := (decide (enc (X b.val.val k) < enc (Y b.val.val k)),⟨edge b.val.val k,by
      have he : report b.val = o := b.property; rw [← he]
      obtain ⟨x,y,hne,hs,hx⟩ := b.val.2.pivot k; exact mem_biUnion.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hne,hs⟩,by
        have h : (report b.val).2.2 y ∈ cluster ω ((report b.val).2.2 x) := hx.1.2.1; simp only [pool,dite_eq_left h,Set.Finite.mem_toFinset]; exact hx⟩⟩)
  have hinj : Function.Injective tag := by
    intro b c ht; have he : report b.val = report c.val := (show report b.val = o from b.property).trans
      (show report c.val = o from c.property).symm
    have hxy (k : Fin s) : X b.val.val k = X c.val.val k ∧ Y b.val.val k = Y c.val.val k := by
      by_cases hk : g.a k = g.r
      · let l : g.D := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
        exact ⟨congrArg (fun o => o.2.1 l) he,congrArg (fun o => o.2.2 l) he⟩
      let l : g.E := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩; have ht' := congrFun ht l
      have hb := diff b.val.2.2.2 k; have hc := diff c.val.2.2.2 k
      rcases (Auxiliary107.contact_eq hb hc).mp (congrArg (fun p => p.2.val) ht') with h|⟨h,h'⟩
      · exact h
      have ho : decide (enc (X b.val.val k) < enc (Y b.val.val k)) = decide (enc (X c.val.val k) < enc (Y c.val.val k)) := congrArg Prod.fst ht'
      rw [h,h'] at ho; have := hi.ne hc
      grind
    exact Subtype.ext (Subtype.ext (Data_ext b.val.2 c.val.2
      (congrArg (fun o => o.1 true) he) (congrArg (fun o => o.1 false) he) (funext fun k => (hxy k).1) (funext fun k => (hxy k).2)))
  refine (ENat.card_le_card_of_injective hinj).trans_eq ?_
  simp [ENat.card_eq_coe_fintype_card]
variable {d : ℕ}
abbrev Idx (d : ℕ) := Fin 2 ⊕ Fin d
abbrev Order (g : Core v s) (d : ℕ) := Idx d ≃ g.D
@[expose] def count (ω : Cfg) (x y w : Site) := (armSet ω x y w).ncard
theorem pair_exists (g : Core v s) : g.pairs.Nonempty := by
  have h := g.fan_bound g.j (by have := g.sr; have := g.sj; grind) false g.sj
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp h; obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy; exact ⟨(⟨x,hx⟩,⟨y,hy⟩),mem_filter.mpr ⟨mem_univ _,fun e => hn (congrArg Subtype.val e), hx'.trans hy'.symm⟩⟩
theorem arrange (hd : g.D.card = 2+d) (x y : g.D) (h : x ≠ y) (hs : col x = col y) :
    ∃ p : g.Order d, (∀ i, col (p (.inl i)) = col x) ∧ p (.inl 0) = x ∧ p (.inl 1) = y ∧ ∀ i, col (p (.inr i)) = if d = 2 then !(col x) else col x := by
  let z : g.Order d := Fintype.equivOfCardEq (by simp [Idx,hd])
  let z' := z.trans (swap (z (.inl 0)) x); have hx : z' (.inl 0) = x := swap_apply_left _ _
  have hn : x ≠ z' (.inl 1) := fun e => by
    have := z'.injective (hx.trans e); simp at this
  let p := z'.trans (swap (z' (.inl 1)) y); have h0 : p (.inl 0) = x := by simp [p,hx,swap_apply_of_ne_of_ne hn h]
  have h1 : p (.inl 1) = y := swap_apply_left _ _; refine ⟨p,fun i => by fin_cases i <;> simp [h0,h1,hs],h0,h1,fun i => ?_⟩
  have hk : g.D.card = 4 ↔ g.r ≠ g.i := g.kind
  by_cases he : d = 2
  case neg =>
    have hh : g.r = g.i := by by_contra h; have := hk.mpr h; omega
    simp [he,col,g.strip hh _ (g.br _)]
  rw [ite_eq_left he]; have hr := hk.mp (by omega)
  have hl := g.fan_bound g.i hr.symm true g.si; have hj := g.fan_bound g.j (by have := g.sr; have := g.sj; grind) false g.sj
  have hh := g.fans; have hle : (g.fan (col x)).card ≤ 2 := by cases col x <;> omega
  let t := p (.inr i); by_contra hne
  have ht : col t = col x := by change col t ≠ _ at hne; grind
  have hne' : t ≠ x ∧ t ≠ y := by rw [← h0,← h1]; simp [t]
  have hsub : {t.val,x.val,y.val} ⊆ g.fan (col x) := by
    simp [fan]; grind
  have := (card_le_card hsub).trans hle; simp [h,hne'.1,hne'.2] at this
abbrev extra (ω : Cfg) (A B : SetS) (d : ℕ) := {C : SetS // if d = 2 then C ∈ clusters ω ∧ C ≠ A ∧ C ≠ B else C = A}
abbrev Ticket (ω : Cfg) (A : SetS) (d : ℕ) := Σ B : {B : SetS // B ∈ clusters ω ∧ B ≠ A}, Σ C : extra ω A B d,
    B.val × (Fin 2 → A) × (Fin 2 → B.val) × C.val ×
      (Fin d → A) × (Fin d → ↥(if d = 2 then C.val else B.val))
variable {A : SetS}
def decode (p : g.Order d) (z : Ticket ω A d) : g.Out := let b := col (p (.inl 0))
  let u := z.2.2
  (fun c => if c = b then u.1.val else u.2.2.2.1.val, fun k => Sum.elim (fun i => (u.2.1 i).val) (fun i => (u.2.2.2.2.1 i).val) (p.symm k),
   fun k => Sum.elim (fun i => (u.2.2.1 i).val) (fun i => (u.2.2.2.2.2 i).val) (p.symm k))
def peak (z : Ticket ω A d) := count ω (z.2.2.2.2.1 0) (z.2.2.2.2.1 1) z.2.2.1
theorem encode (hd : g.D.card = 2+d) (u : {t : g.Data // Live t ω}) :
    ∃ p : g.Order d, ∃ z : Ticket ω (cluster ω 0) d, decode p z = report u ∧ (bank ω (report u)).card ≤ g.D.card ^ 2 * peak z := by
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image _ (fun l => (pool ω (report u) l).card) g.pair_exists
  obtain ⟨hne,hs⟩ := (mem_filter.mp hxy).2; obtain ⟨p,hl,h0,h1,hr⟩ := arrange hd x y hne hs
  let t := u.val; let H b := cluster ω (mark t b)
  have hm (k : g.D) : Y t k ∈ H (col k) := by
    unfold H col; rw [← u.2.merged (g.br k) (t.2.2.2.2 k).2]; exact mem_cluster_self _ _
  have hx (k : g.D) : X t k ∈ cluster ω 0 := by
    rw [u.2.root,← g.source k]; exact (t.2.2.2.1 k).2
  let b := col x; have hb : H b ≠ cluster ω 0 := fun h => g.off (g.br x) ((u.2.root_iff b).mp h)
  have hc : if d = 2 then H (!b) ∈ clusters ω ∧ H (!b) ≠ cluster ω 0 ∧ H (!b) ≠ H b
      else H (!b) = cluster ω 0 := by
    have hk : g.D.card = 4 ↔ g.r ≠ g.i := g.kind
    split
    · have he := hk.mp (by omega)
      refine ⟨⟨_,rfl⟩,fun h => ?_,fun h => by have := u.2.distinct h; grind⟩
      have := (u.2.root_iff _).mp h; have := g.sj; have := g.sr
      unfold rep at *; grind
    · have he : g.r = g.i := by by_contra h; have := hk.mpr h; omega
      apply (u.2.root_iff _).mpr; simp [rep,b,g.strip he _ (g.br _),he]
  let z : Ticket ω (cluster ω 0) d := ⟨⟨H b,⟨_,rfl⟩,hb⟩,⟨H (!b),hc⟩, ⟨mark t b,mem_cluster_self _ _⟩,fun i => ⟨_,hx (p (.inl i))⟩,
    fun i => ⟨Y t (p (.inl i)),by change _ ∈ H b; simpa only [hl,b] using hm (p (.inl i))⟩,
    ⟨mark t (!b),mem_cluster_self _ _⟩,fun i => ⟨_,hx (p (.inr i))⟩,
    fun i => ⟨Y t (p (.inr i)),by change _ ∈ (if d = 2 then H (!b) else H b); simpa only [hr,apply_ite H,b] using hm (p (.inr i))⟩⟩
  refine ⟨p,z,Prod.ext (funext fun c => ?_) (Prod.ext (funext fun k => ?_) (funext fun k => ?_)),?_⟩
  · change (if c = col (p (.inl 0)) then mark t b else mark t (!b)) = mark t c
    rw [h0]; change (if c = b then _ else _) = _; split <;> grind
  · obtain ⟨i|i,rfl⟩ := p.surjective k <;> simp [decode,z,report,t]
  · obtain ⟨i|i,rfl⟩ := p.surjective k <;> simp [decode,z,report,t]
  have hcard : g.pairs.card ≤ g.D.card ^ 2 := (card_le_univ _).trans_eq (by simp [sq])
  refine le_trans (card_biUnion_le_card_mul _ _ _ hmax) (Nat.mul_le_mul hcard ?_)
  have he : (report u).2.2 y ∈ cluster ω ((report u).2.2 x) := by
    change Y t y ∈ cluster ω (Y t x); rw [u.2.merged (g.br x) (t.2.2.2.2 x).2,← show col x = g.side (g.b x) from rfl,hs]; exact hm y
  simp only [pool,dite_eq_left he,peak,z,h0,h1,count]; exact (Set.ncard_eq_toFinset_card _ _).symm.le
def J (L : ℕ) (x y : Site) := ENNReal.ofReal (interaction L (y-x))
def bill (L : ℕ) (o : g.Out) := ∏ k : g.D, J L (o.2.1 k) (o.2.2 k)
def load (L : ℕ) (t : g.Data) := (∏ k : g.D, J L (X t k) (Y t k)) / (t.1 g.r).card
def mult (g : Core v s) (d : ℕ) : ℕ := Fintype.card (g.Order d) * (2 * g.D.card ^ 2) ^ g.E.card
def price (L : ℕ) (z : Ticket ω A d) := (∏ i, J L (z.2.2.2.1 i) (z.2.2.2.2.1 i)) * ∏ i, J L (z.2.2.2.2.2.2.1 i) (z.2.2.2.2.2.2.2 i)
theorem live_sum (L : ℕ) (ω : Cfg) (hd : g.D.card = 2+d) : (∑' t : g.Data, if Live t ω then load L t else 0) ≤
      (↑(g.mult d) : ℝ≥0∞) * (∑' z : Ticket ω (cluster ω 0) d, price L z * (peak z : ℝ≥0∞) ^ g.E.card) / (cluster ω 0).encard := by
  have ha := _root_.tsum_subtype {t : g.Data | Live t ω} (load L); simp only [Set.indicator_apply,Set.mem_ofPred_eq] at ha; rw [← ha]
  change (∑' b : {t : g.Data // Live t ω}, load L b.val) ≤ _
  rw [← tsum_fiberwise _ (report (g := g) (ω := ω))]; let a : ℝ≥0∞ := ↑((2 * g.D.card ^ 2) ^ g.E.card : ℕ)
  let U := g.Order d × Ticket ω (cluster ω 0) d; let f (z : U) := decode z.1 z.2
  let w (z : U) := a * (price L z.2 * (peak z.2 : ℝ≥0∞) ^ g.E.card) / (cluster ω 0).encard; refine le_trans (b := ∑' z : U, w z) ?_ ?_
  · rw [← tsum_fiberwise w f]
    refine tsum_le_tsum fun o => ?_
    let F := report (g := g) (ω := ω) ⁻¹' {o}
    by_cases hF : Nonempty F
    case neg => have := not_nonempty_iff.mp hF; rw [tsum_empty]; exact zero_le
    obtain ⟨⟨u,hu⟩⟩ := hF; obtain ⟨p,z,hz,hp⟩ := encode hd u
    have ho : report u = o := hu; rw [ho] at hz hp
    refine le_trans ?_ (le_tsum (fun b : f ⁻¹' {o} => w b.val) ⟨(p,z),hz⟩)
    have hpr : price L z = bill L o := by
      rw [← hz,bill,← p.prod_comp,Fintype.prod_sum_type]; simp [decode,price]
    change _ ≤ a * (price L z * (peak z : ℝ≥0∞) ^ g.E.card) / _; rw [hpr]
    have he (b : F) : load L b.val.val = bill L o / (cluster ω 0).encard := by
      rw [← (show report b.val = o from b.property), b.val.2.root, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      rfl
    simp_rw [he]; rw [ENNReal.tsum_const, ← mul_div_assoc]
    apply ENNReal.div_le_div_right; rw [show a * (bill L o * (peak z : ℝ≥0∞) ^ g.E.card) = (↑((2*g.D.card^2 * peak z)^g.E.card : ℕ) : ℝ≥0∞) * bill L o by
      simp only [a,mul_pow, Nat.cast_pow,Nat.cast_mul]; ring]
    apply mul_le_mul_left; have hb : ENat.card F ≤ ↑((2*g.D.card^2 * peak z)^g.E.card : ℕ) := by
      refine (copies (ω := ω) o).trans ?_
      rw [Nat.cast_pow, mul_assoc 2]; gcongr
    simpa using ENat.toENNReal_mono hb
  · simp only [w,U,tsum_prod',div_eq_mul_inv,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
    rw [tsum_fintype,sum_const,card_univ,nsmul_eq_mul]; simp only [mult,a,Nat.cast_mul]; exact le_of_eq (by ring)
theorem prod_weights {r : ℕ} {X : Fin r → Type} (w : (i : Fin r) → X i → ℝ≥0∞) : (∑' u : (i : Fin r) → X i, ∏ i, w i (u i)) = ∏ i, ∑' x, w i x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← (Fin.consEquiv X).tsum_eq, tsum_prod']; simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]; exact ENNReal.tsum_mul_right
theorem rate_sum (L n : ℕ) (A B : SetS) : (∑' (x : Fin n → A) (y : Fin n → B), ∏ j, J L (x j) (y j)) = mergeRate L A B ^ n := by
  have h (x : Fin n → A) := prod_weights (fun i (y : B) => J L (x i) y); simp_rw [h]
  rw [prod_weights (fun _ : Fin n => fun x : A => ∑' y : B, J L x y),prod_const,card_univ, Fintype.card_fin]
  rfl
def old (L : ℕ) (β : ℝ≥0) (t : g.Data) := percolationMeasure L β (tupleEvent t.1) * (∏ k, J L (X t k) (Y t k)) * rootFactor 0 (t.1 g.r)
theorem switch_one (hL : 1 ≤ L) (hb0 : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (t : g.Data) :
    old L β t ≤ ENNReal.ofReal (switchingFactor L β ^ g.E.card) * ∫⁻ ω, if Live t ω then load L t else 0 ∂percolationMeasure L β := by
  by_cases ht : (tupleEvent t.1).Nonempty
  case neg => simp [old,Set.not_nonempty_iff_eq_empty.mp ht]
  obtain ⟨τ,hτ⟩ := ht
  by_cases hr : 0 ∈ t.1 g.r
  case neg => simp [old,rootFactor,hr]
  let R := cuts t; have hR : R.card = g.E.card := by
    rw [show R = univ.image (edge t) from rfl,card_image_of_injective _ (cut_inj hτ)]
    simp
  have closed (σ : Cfg) (h : σ ∈ tupleEvent t.1) (e) (he : e ∈ R) : σ e = false := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp he; by_contra! hh
    have ho : σ (edge t k) = true := Bool.eq_true_of_not_eq_false hh; have hy : Y t k ∈ cluster σ (X t k) := Relation.ReflTransGen.single ⟨diff h k,
      by simpa only [edge,contact,dite_eq_left (diff h k)] using ho⟩
    rw [atShape h (t.2.2.2.1 k).2] at hy; exact g.ll k (unique h hy (t.2.2.2.2 k).2)
  by_cases hz : ∀ k : g.E, interaction L (Y t k - X t k) = entryJ L
  case neg =>
    obtain ⟨k,hk⟩ := not_forall.mp hz; have hj : J L (X t k) (Y t k) = 0 := by
      rw [J,(interaction_cases L _).resolve_right hk,ENNReal.ofReal_zero]
    simp [old,prod_eq_zero (f := fun e => J L (X t e) (Y t e)) (mem_univ k.val) hj]
  have hrate (e) (he : e ∈ R) : bondRate L e = entryJ L := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp he; exact (rate_contact L (diff hτ k)).trans (hz k)
  let G (ω : Cfg) := if setBonds R false ω ∈ tupleEvent t.1 then load L t else 0; have hm : Measurable G := Measurable.ite ((tupleEvent_meas _).preimage
    (setBonds_measurable R false)) measurable_const measurable_const
  have hs := ((switching_lemma hL hb0 hb).1 R hrate G hm).2; have hl (ω : Cfg) : (if Live t ω then load L t else 0) =
      if ∀ e ∈ R, ω e = true then G ω else 0 := by simp only [Live,hr,true_and,ite_and,G,R]
  have hc (ω : Cfg) : (if ∀ e ∈ R, ω e = false then G (setBonds R true ω) else 0) = (tupleEvent t.1).indicator (fun _ => load L t) ω := by
    rw [Set.indicator_apply]
    split
    next h =>
      have he : setBonds R false (setBonds R true ω) = ω := by
        funext e; by_cases hh : e ∈ R <;> simp [setBonds,hh,h e]
      simp only [G,he]
    next h => exact (ite_eq_right (fun h' => h (closed ω h'))).symm
  unfold setBonds at hc; simp_rw [hc, hR] at hs
  rw [lintegral_indicator_const (tupleEvent_meas _)] at hs; simp_rw [hl]
  refine le_trans ?_ hs.le
  have he : (∏ k ∈ g.E, J L (X t k) (Y t k)) = ENNReal.ofReal (entryJ L ^ g.E.card) := by
    rw [← prod_coe_sort]; simp [J,hz,ENNReal.ofReal_pow (entryJ_pos hL).le]
  rw [old,← prod_filter_mul_prod_filter_not univ (fun k => g.a k = g.r)]
  change _ * ((∏ k ∈ g.D, J L (X t k) (Y t k)) * ∏ k ∈ g.E, J L (X t k) (Y t k)) * _ ≤ _
  rw [he,← prod_coe_sort g.D,rootFactor,Set.indicator_of_mem (show (0 : Site) ∈ (t.1 g.r : SetS) from hr)]
  exact le_of_eq (by unfold load; rw [div_eq_mul_inv]; ring)
theorem ms_load (L : ℕ) (t : g.Data) : Measurable (fun ω => if Live t ω then load L t else 0) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Live,Set.ofPred_and,Set.ofPred_forall]; refine (Auxiliary1017.measurableSet_const _).inter (MeasurableSet.inter ?_
    ((tupleEvent_meas _).preimage (setBonds_measurable _ _)))
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply e) (measurableSet_singleton _)
@[expose] def base (L m : ℕ) (ω : Cfg) (A B : SetS) := ∑' (w : B) (x : Fin 2 → A) (y : Fin 2 → B),
    (∏ i, J L (x i) (y i)) * (count ω (y 0) (y 1) w : ℝ≥0∞) ^ m
@[expose] def tail (L d : ℕ) (ω : Cfg) (A B : SetS) := ∑' C : extra ω A B d, (C.val.encard : ℝ≥0∞) * mergeRate L A (if d = 2 then C.val else B) ^ d
@[expose] def total (L : ℕ) (β : ℝ≥0) (m : ℕ) (F : Cfg → SetS → SetS → ℝ≥0∞) :=
  rootBracket L β fun ω A => ∑' B : {B : SetS // B ∈ clusters ω ∧ B ≠ A}, base L m ω A B * F ω A B
/-- Switch E simultaneously and bound the multiplicity of the resulting tickets. -/
theorem open_control (hL : 1 ≤ L) (hb0 : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : g.D.card = 2+d) : ∑' t : g.Data, old L β t ≤ ENNReal.ofReal (switchingFactor L β ^ g.E.card) *
      ((g.mult d : ℝ≥0∞) * total L β g.E.card (tail L d)) := by
  refine (tsum_le_tsum (switch_one (g := g) hL hb0 hb)).trans ?_
  rw [ENNReal.tsum_mul_left,← lintegral_tsum fun t => (ms_load L t).aemeasurable]; apply mul_le_mul_right
  rw [total,rootBracket,← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun ω => (live_sum L ω hd).trans_eq ?_
  rw [mul_div_assoc,tsum_sigma']; congr 2
  refine tsum_congr fun B => ?_
  rw [tail,← ENNReal.tsum_mul_left,tsum_sigma']; refine tsum_congr fun C => ?_
  simp only [tsum_prod',base,← ENNReal.tsum_mul_right]; refine tsum_congr fun w => tsum_congr fun x => tsum_congr fun y => ?_
  simp only [price,peak,mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,rate_sum, ENNReal.tsum_const,Set.encard]; ring
end Core
open Auxiliary574
theorem marks_prod (t : Fin v → ℝ≥0∞) (i j : Fin v) : (∏ k, t k ^ markVector [i,j] k) = t i * t j := by
  have H (k) : markVector [i,j] k = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    simp only [markVector, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> grind
  have p (x : Fin v) : (∏ k, t k ^ (if k = x then 1 else 0 : ℕ)) = t x := by
    rw [prod_eq_single x] <;> simp_all only [ite_true, pow_one, mem_univ, not_true_eq_false, false_implies]
    intro b _ h; simp
  simp only [H, pow_add, prod_mul_distrib, p]
@[expose] def score (L : ℕ) (u w : Fin s → Fin v) (i j : Fin v) (A : Fin v → Shape) : ℝ≥0∞ :=
  (∏ e, mergeRate L (A (u e)) (A (w e))) * ((A i).card * (A j).card : ℝ≥0∞)
abbrev graph (u w : Fin s → Fin v) : ContactGraph := ⟨v, s, fun e => (u e, w e), fun _ => false, false⟩
theorem expose (r : Fin v) (L : ℕ) (β : ℝ≥0) (u w : Fin s → Fin v) (i j root : Fin v) :
    exposureG L β (graph u w) root (markVector [i,j]) (fun _ _ _ _ => 1) = (anchored L β r (score L u w i j)).toReal / cycleUnitT L β s := by
  have moveScore (z : Site) (A : Fin v → Shape) : score L u w i j (move z A) = score L u w i j A := by
    have hm (k) : (move z A k).card = (A k).card := Finset.card_map _; simp only [score, move_coe, Auxiliary45.mergeRate_shift, hm]
  rw [← anchored_congr_root L β root r _ moveScore]; unfold exposureG
  congr 2
  · let E := fun A : Fin v → Shape =>
      (fun ω : Option (Fin v) → Bond → Bool => ω none) ⁻¹' tupleEvent A
    have hm (A) : MeasurableSet (E A) := (tupleEvent_meas A).preimage (measurable_pi_apply none)
    let W := fun A => score L u w i j A * rootFactor 0 (A root); have he (ω : Option (Fin v) → Bond → Bool) (A : Fin v → Shape) :
        (if ((∀ k, (A k : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A) ∧ (0 : Site) ∈ A root then labelledWeight L (graph u w) (markVector [i,j])
              (fun _ _ _ _ => 1) (fun _ => ω none) A / (A root).card else 0) =
        (E A).indicator (fun _ => W A) ω := by
      rw [Auxiliary164.label_identity L (graph u w) (markVector [i,j]) (fun _ => ω none) A (fun _ => 1), mul_one, marks_prod (fun k => ((A k).card : ℝ≥0∞))]
      simp only [W, score, graph, E, rootFactor, Set.indicator_apply, tupleEvent,
        Set.mem_preimage, Set.mem_ofPred_eq, mem_coe, ite_and, div_eq_mul_inv, mul_ite, mul_zero]
    unfold exposureSum anchored; simp_rw [he]
    rw [lintegral_tsum fun A => (measurable_const.indicator (hm A)).aemeasurable]; refine tsum_congr fun A => ?_
    rw [lintegral_indicator_const (hm A)]; unfold E
    rw [(measurePreserving_eval (fun _ : Option (Fin v) => percolationMeasure L β)
      none).measure_preimage (tupleEvent_meas A).nullMeasurableSet]
    simp only [W]; ring
  · simp only [exposureUnit, graph, sum_markVector]; norm_num
open Z6.Auxiliary2974.MinimalCycleGraphMasses.Core
theorem account (g : Core v s) (L : ℕ) (β : ℝ≥0) : anchored L β g.r (score L g.a g.b g.i g.j) = ∑' t : g.Data, old L β t := by
  rw [anchored,tsum_sigma']; refine tsum_congr fun A => ?_
  simp only [tsum_prod',old,X,Y, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]; have hr (x : (k : Fin s) → A (g.a k)) := prod_weights
    (fun k (y : A (g.b k)) => J L (x k) y)
  simp only [hr]; rw [prod_weights (fun k (x : A (g.a k)) => ∑' y : A (g.b k), J L x y)]
  simp [score,mergeRate,J]; ring
theorem incidence (u w : Fin s → Fin v) (hl : ∀ k, u k ≠ w k) : (∑ x, (univ.filter fun k => u k = x ∨ w k = x).card) = s * 2 := by
  have he (k) : (univ.bipartiteAbove (fun e x => u e = x ∨ w e = x) k).card = 2 := by
    rw [show univ.bipartiteAbove (fun e x => u e = x ∨ w e = x) k = {u k,w k} by
      ext x; simp [eq_comm]]
    simp [hl]
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun k x => u k = x ∨ w k = x) (s := univ) (t := univ)
  simp only [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h; exact h.symm
theorem cut_bound (u w : Fin s → Fin v) (hl : ∀ k, u k ≠ w k) (hc : ∀ x y, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) x y)
    (h : (∀ x, (univ.filter fun k => u k = x ∨ w k = x).card = 2) ∨ ∀ j, Relation.ReflTransGen
        (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j))
    (f : Fin v → Bool) (y : Fin v) (hf : ∃ x, f x ≠ f y) : 2 ≤ (univ.filter fun k => f (u k) ≠ f (w k)).card := by
  let S := univ.filter fun k => f (u k) ≠ f (w k); have hn : S.Nonempty := by
    obtain ⟨x,hx⟩ := hf; by_contra h0
    have he (k) : f (u k) = f (w k) := by
      by_contra hh; exact h0 ⟨k,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    apply hx
    induction hc x y with
    | refl => rfl
    | tail _ he' ih => obtain ⟨k,hk⟩ := he'; grind
  rcases h with h|h
  · let U := univ.filter fun a => f a = true
    let R := fun e x => u e = x ∨ w e = x; have he (k) : (U.bipartiteAbove R k).card =
        (if f (u k) ≠ f (w k) then 1 else 0) + (if f (u k) = true ∧ f (w k) = true then 2 else 0) := by
      rw [show U.bipartiteAbove R k = ({u k,w k} : Finset _).filter (fun a => f a = true) by
        ext x; simp [U,R]; grind]
      cases hu : f (u k) <;> cases hw : f (w k) <;> simp [filter_insert,filter_singleton,hu,hw,hl]
    have el := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := univ) (t := U); have hh (k) : (univ.bipartiteBelow R k).card = 2 := h k
    simp only [he,hh,sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at el
    have even : Even (∑ k, if f (u k) = true ∧ f (w k) = true then 2 else 0 : ℕ) := Finset.even_sum _ fun i _ => by split <;> decide
    obtain ⟨a,ha⟩ := even; have hp := hn.card_pos
    unfold S at hp; omega
  obtain ⟨k,hk⟩ := hn; have ha := (mem_filter.mp hk).2
  by_contra! ht; have he (l) (hne : l ≠ k) : f (u l) = f (w l) := by
    by_contra hn; exact hne (card_le_one.mp (show S.card ≤ 1 from Nat.le_of_lt_succ ht) l (mem_filter.mpr ⟨mem_univ _,hn⟩) k hk)
  apply ha; generalize hx : u k = x, hy : w k = z
  have hh := h k; rw [hx,hy] at hh
  clear hx hy
  induction hh with
  | refl => rfl
  | tail _ he' ih => obtain ⟨l,hl',h'⟩ := he'; have := he l hl'; grind
theorem make_core {d : ℕ} (u w : Fin s → Fin v) (i j r : Fin v) (hij : i ≠ j) (hrj : r ≠ j)
    (hl : ∀ k, u k ≠ w k) (hd : d ≤ 2) (hr : d = 2 ↔ r ≠ i) (he : s + (insert r ({i,j} : Finset _)).card = v + (2+d))
    (hdg : (univ.filter fun k => u k = r ∨ w k = r).card = 2+d)
    (hc : ∀ f : Fin v → Bool, (∃ x, f x ≠ f r) → 2 ≤ (univ.filter fun k => f (u k) ≠ f (w k)).card)
    (hs : r ≠ i → ¬ Relation.ReflTransGen (fun x y => x ≠ r ∧ y ≠ r ∧ ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i j) :
    ∃ g : Core v s, g.D.card = 2+d ∧ ∀ L, score L u w i j = score L g.a g.b g.i g.j := by
  let a k := if w k = r then w k else u k; let b k := if w k = r then u k else w k
  have eq : (univ.filter fun k => a k = r).card = 2+d := by
    rwa [show (univ.filter fun k => a k = r) = univ.filter fun k => u k = r ∨ w k = r by
      ext k; simp [a]; grind]
  let R := fun x y => x ≠ r ∧ y ≠ r ∧ ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)
  let side x := decide (x = r ∨ (r ≠ i ∧ Relation.ReflTransGen R i x)); have same (k) (h : a k ≠ r) : side (a k) = side (b k) := by
    have h1 : R (a k) (b k) ∧ R (b k) (a k) := by unfold R a b; constructor <;> refine ⟨?_,?_,k,?_⟩ <;> unfold a at h <;> grind
    have hj : Relation.ReflTransGen R i (a k) ↔ Relation.ReflTransGen R i (b k) := ⟨fun e => e.tail h1.1,fun e => e.tail h1.2⟩; simp [side,h,h1.1.2.1,hj]
  have cut (f : Fin v → Bool) (hf : ∃ x, f x ≠ f r) : 2 ≤ (univ.filter fun k => f (a k) ≠ f (b k)).card := by
    rw [show (univ.filter fun k => f (a k) ≠ f (b k)) = univ.filter fun k => f (u k) ≠ f (w k) by ext; simp [a,b]; grind]; exact hc f hf
  let g : Core v s := ⟨a,b,i,j,hij,by unfold a b; grind,r,side, by simp [side]; grind, by simp [side,hrj.symm]; exact hs,
    by simp [side],by unfold b; grind,same,by intro h x hx; simp [side,h]; grind, by omega,by omega,by omega,cut⟩
  refine ⟨g,eq,fun L => ?_⟩
  funext A; unfold score; congr 1
  refine prod_congr rfl fun k _ => ?_
  dsimp [g,a,b]; split
  · rw [Auxiliary45.mergeRate_symm]
  rfl
private def lead (d m : ℕ) (M : ℝ) := 1 + (2 * (m:ℝ) * (2 * |M|)) ^ d
private def high (m : ℕ) : ℝ := 2 ^ m * (m.factorial:ℝ)
/-- Absorb the pivotal polynomial above the cutoff into a higher factorial moment. -/
private theorem cutoff (a q : ℕ) {m : ℕ} (hm : m = a*((q+1)*2))
    {n M R D : ℝ} (hn : 0 < n) (hn' : n⁻¹ ≤ 2 * |M|) (hR : 1 ≤ R) (hD : 0 ≤ D) (hRD : 1 ≤ D * R ^ q)
    (x : ℕ) (Y : ℝ≥0∞) : ENNReal.ofReal (n ^ a)⁻¹ * (x : ℝ≥0∞) ^ a * Y ≤
      ENNReal.ofReal (lead a m M * R) * Y + (ENNReal.ofReal D * Y ^ 2 + ENNReal.ofReal (D * high m) *
          (ENNReal.ofReal (n ^ m)⁻¹ * (x.choose m : ℝ≥0∞))) := by
  let N := x; let P := ((N:ℝ) * n⁻¹) ^ a
  have hp : 0 ≤ P := by unfold P; positivity
  have hxy : ENNReal.ofReal (n ^ a)⁻¹ * (x : ℝ≥0∞) ^ a ≤ ENNReal.ofReal P := by
    unfold P N; rw [mul_comm (x:ℝ), mul_pow, inv_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (n^a)⁻¹),
      ENNReal.ofReal_pow (by positivity : 0 ≤ (x:ℝ)), ENNReal.ofReal_natCast]
  refine (mul_le_mul_left hxy Y).trans ?_
  by_cases h : P ≤ lead a m M * R
  · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _).trans le_self_add
  have h1 : 1 ≤ lead a m M := by unfold lead; exact le_add_of_nonneg_right (by positivity)
  have hr : R ≤ P := (le_mul_of_one_le_left (by linarith) h1).trans (not_le.mp h).le
  have hN : 2 * m ≤ N := by
    by_contra! hN; apply h
    refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans h1) hR)
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (by exact_mod_cast hN.le) hn'
      (by positivity) (by positivity)) _
  have hM : (N:ℝ) ^ m ≤ high m * N.choose m := by
    have hc := (div_le_iff₀ (by exact_mod_cast m.factorial_pos : (0:ℝ) < m.factorial)).mp
      (Nat.pow_le_choose m N)
    calc
      _ ≤ (2 * ((N+1-m:ℕ):ℝ)) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N ≤ 2 * (N+1-m))) _
      _ ≤ _ := by rw [mul_pow, high, mul_assoc, mul_comm (m.factorial:ℝ)]; gcongr
  have hP : P ^ ((q+1)*2) ≤ high m * ((n ^ m)⁻¹ * N.choose m) := by
    rw [show P ^ ((q+1)*2) = ((N:ℝ) * n⁻¹) ^ m by rw [hm, pow_mul _ a], mul_pow, inv_pow, mul_comm ((N:ℝ)^m), mul_left_comm (high m)]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  refine le_trans ?_ le_add_self
  have hDP : 1 ≤ ENNReal.ofReal D * ENNReal.ofReal P ^ q := by
    rw [← ENNReal.ofReal_pow hp, ← ENNReal.ofReal_mul hD, ENNReal.one_le_ofReal]
    exact hRD.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr _) hD)
  let Z := ENNReal.ofReal P ^ (q+1); have hZ : ENNReal.ofReal P ≤ ENNReal.ofReal D * Z := by
    rw [show Z = ENNReal.ofReal P ^ q * ENNReal.ofReal P from pow_succ _ _, ← mul_assoc]; exact le_mul_of_one_le_left' hDP
  rcases le_total Z Y with hy | hy
  · refine le_trans ?_ le_self_add
    rw [sq, ← mul_assoc]; exact mul_le_mul_left (hZ.trans (mul_le_mul_right hy _)) _
  refine le_trans ?_ le_add_self
  refine (mul_le_mul' hZ hy).trans ?_
  rw [mul_assoc, ← sq, show Z ^ 2 = ENNReal.ofReal P ^ ((q+1)*2) from (pow_mul _ _ _).symm]; rw [ENNReal.ofReal_mul hD, mul_assoc]; apply mul_le_mul_right
  rw [← ENNReal.ofReal_pow hp]; refine (ENNReal.ofReal_le_ofReal hP).trans ?_
  rw [ENNReal.ofReal_mul (by unfold high; positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
private theorem combine {d ν A H C J K t : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (ht : t ≤ 2) (hν : 0 < ν) (hA : 0 < A) (hH : 0 < H) (hC : 0 < C) (hJ : 0 < J) (hK : 0 < K) :
    ENNReal.ofReal (A * d ^ (-ν)) * ENNReal.ofReal (C * d ^ t) + (ENNReal.ofReal (d ^ 5) * ENNReal.ofReal (J / d ^ 3) +
        ENNReal.ofReal (d ^ 5 * H) * (ENNReal.ofReal K)) ≤
    ENNReal.ofReal ((A * C + (J + H * (K))) * d ^ (t - ν)) := by
  have hu : d ^ 2 ≤ d ^ (t - ν) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by push_cast; linarith)
  have hu' : d ^ 5 ≤ d ^ (t - ν) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by push_cast; linarith)
  rw [add_mul, add_mul J, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · rw [← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg, Real.rpow_add hd t (-ν)]
    exact le_of_eq (by congr 1; ring)
  apply add_le_add
  · rw [← ENNReal.ofReal_mul (by positivity), show d ^ 5 * (J / d ^ 3) = J * d^2 by field_simp]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu hJ.le)
  · calc
      _ = ENNReal.ofReal ((d ^ 5 * H) * (K)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ d ^ 5 * H)]
      _ ≤ _ := by
        rw [mul_assoc, mul_comm (d^5)]; exact ENNReal.ofReal_le_ofReal (by gcongr)
private theorem parameters {d ν : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hν : 0 < ν) {q : ℕ} (hq : 5 ≤ ν * q) : 1 ≤ d ^ (-ν) ∧ 1 ≤ d ^ 5 * (d ^ (-ν)) ^ q := by
  refine ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (by linarith), ?_⟩
  rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast, ← Real.rpow_add hd]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (by push_cast; linarith)
section
open Auxiliary83 hiding Site
@[expose] def normalizedRate (L : ℕ) (β : ℝ≥0) (A B : SetS) :=
  mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)
@[expose] def pair (L : ℕ) (β : ℝ≥0) (f : SetS → SetS → ℝ≥0∞) :=
  rootBracket L β (fun ω A => ∑' B : {B : SetS // B ∈ clusters ω ∧ B ≠ A},
    (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
private theorem pair_shapes (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : SetS → SetS → ℝ≥0∞) :
    contactIntegral L β F = Auxiliary1205.pair L β (fun A B => F A B) := by
  let W (B A : SetS) : ℝ≥0∞ := if B.Finite then (B.encard : ℝ≥0∞) * mergeRate L A B * F A B else 0
  rw [contactIntegral_rows hb]
  calc
    _ = ∫⁻ ω, ∑' B : {B : SetS // B ∈ clusters ω ∧ B ≠ cluster ω 0}, W B.val (cluster ω 0)
          ∂percolationMeasure L β := by
        apply lintegral_congr_ae
        filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hfin
        refine tsum_congr fun B => (ite_eq_left ?_).symm
        obtain ⟨x,hx⟩ := B.2.1
        rw [← hx]; exact hfin x
    _ = _ := by
      rw [Auxiliary227.lintegral_pairs_eq_tsum hb W (fun _ _ h => ite_eq_right h),Auxiliary1205.pair]
      refine tsum_congr fun A => congrArg (Auxiliary93.rootProb L β A * ·) ?_
      simp_rw [Auxiliary45.tsum_clustersOff_eq_finset A _ (fun B => W B A) (fun B hB => ite_eq_right hB)]
      simpa only [Set.indicator_apply,W,Finset.finite_toSet,ite_true,Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe,Auxiliary93.edge,mul_assoc]
        using Auxiliary93.shape_lintegral L β A (fun C => C.card * mergeRate L A C * F A C)
private theorem finite_rate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Shape) : ENNReal.ofReal (Auxiliary1205.Y L β A B) = normalizedRate L β A B := by
  rw [Auxiliary1205.Y,normalizedRate,ENNReal.ofReal_div_of_pos (mul_pos (Auxiliary243.flowG_pos hL hb)
    (chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L))),
    ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L A B).ne]
private theorem zeta_bound {M : ℝ} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hB : flowB L β ≤ M) : zetaReal L β ≤ (M * (flowG L β * chiReal L β)) ^ 2 := by
  have hg := Auxiliary243.flowG_pos hL hb
  have hc := chiReal_pos (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L)
  have hz := one_le_zetaReal (by simpa using hb : ENNReal.ofReal (β:ℝ) < criticalIntensity L)
  unfold flowB flowV at hB
  rw [Real.sqrt_div (by linarith), Real.sqrt_sq hc.le,div_le_iff₀ hg,div_le_iff₀ hc,mul_assoc] at hB
  exact (Real.sqrt_le_iff.mp hB).2
private theorem rate_n (n : ℕ) (hn : 1 ≤ n) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc : 0 < c₀) (hc' : c₀ ≤ 1) :
    ∃ D > (0:ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β:ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        Auxiliary1205.pair L β (fun A B => ENNReal.ofReal (Auxiliary1205.Y L β A B)^(2*n)) ≤ susceptibility L β ^ 2 * ENNReal.ofReal D := by
  obtain ⟨A,hA,ha⟩ := Auxiliary1205.pair_score n hn
  obtain ⟨B,hB,N,hN⟩ := stopped_mark_moment n δ M c₀ K K' hc hc'
  refine ⟨A*B*(1+|M|)^(2*n),by positivity,max N 1,fun L hL T H β hb ht hT => ?_⟩
  have h1 : 1 ≤ L := by omega
  have hβ := (Auxiliary269.lambda_le_of_stopped h1 H hb ht hT).1
  have hBflow := (H.1.2.2.2 β β.coe_nonneg (by simpa using hb)
    (by linarith [Auxiliary269.one_le_entryS0 h1]) hT).2.2.2.2
  have hm : 0 < M := by linarith [H.1.2.2.1]
  have hp := hN L (by omega) T H β hb ht hT
  rw [Auxiliary253.volumeBiased_Z_eq hb,Auxiliary2967.volumeBiased_normalizedVolume_pow hb,ENNReal.ofReal_le_ofReal_iff hB.le] at hp
  refine (Auxiliary1205.rate_moment h1 hb (Auxiliary243.flowG_pos h1 hb) hm hA hB (zeta_bound h1 hb hBflow) n (ha h1 hβ hb) hp).trans ?_
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by rw [abs_of_pos hm]; gcongr; linarith)) _
end
end
end Auxiliary2974.MinimalCycleGraphMasses
end Z6
end
