module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import all Z6.Proofs.ClockGenuineTwoContactPathIdentityAux
import all Z6.Proofs.ClockOrderedContactSwitching
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.StoppedClockScalarSourcesProfile
import all Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import all Z6.Proofs.ClockGeometricFiniteCut
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Retaining the spatial labels in the finite clock cut

Auxiliary for clk:spatial-source#cut-identity-curvature.
-/

public section
open Filter MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
namespace Z6
namespace Auxiliary752
open Classical Set Auxiliary107 TreeWitnesses
open Auxiliary574 (Shape tupleEvent rootFactor shapes)
noncomputable section
variable {L d : ℕ} {β : ℝ≥0}
private abbrev Lab (d : ℕ) := (Fin d → Site) × (Fin d → Site)
private abbrev closed (u v : Site) (p : Lab d) := chainEvent ∅ u v p.1 p.2
private abbrev opened (u v : Site) (p : Lab d) := openChainEvent ∅ u v p.1 p.2
private abbrev cut (p : Lab d) := setBonds (contacts p.1 p.2) false
private def rate (L : ℕ) (p : Lab d) := ∏ i, ENNReal.ofReal (interaction L (p.2 i - p.1 i))

private theorem chain_iff {u v : Site} {ω : Config} {p : Lab d} :
    ω ∈ closed u v p ↔ IsChain ω u v p.1 p.2 := by
  simp [closed, mem_chainEvent, Auxiliary678.empty_close]
private abbrev edge (p : Lab d) (i : Fin d) := contact (p.1 i) (p.2 i)
private abbrev first (h : 3 ≤ d) : Fin d := ⟨1, by omega⟩
private abbrev second (h : 3 ≤ d) : Fin d := ⟨2, by omega⟩
-- The two contacts incident to the tested position delimit the unchosen pivotals.
private theorem gap (hd : 3 ≤ d) {u v : Site} {ω : Config} {q : Lab d}
    (h : ω ∈ opened u v q) (p : (openGraph ω).Walk u v) (hp : p.IsPath) (g : Bond) :
    g ∈ pivotalBonds (cut q ω) (q.2 (first hd)) (q.1 (second hd)) ↔ g ∈ pivotalBonds ω u v ∧
      p.edges.idxOf (edge q (first hd)).val < p.edges.idxOf g.val ∧
      p.edges.idxOf g.val < p.edges.idxOf (edge q (second hd)).val := by
  let η := cut q ω
  let i := first hd
  let j := second hd
  let b := q.2 i
  let c := q.1 j
  let X := chainRoot u q.2
  have ht := chain_iff.mp h.2
  obtain ⟨hv,hs⟩ := ht.pivotal (ω := ω) rfl h.1
  have piv (k) : edge q k ∈ pivotalBonds ω u v := hs (mem_contacts.mpr ⟨k,rfl⟩)
  have key (hg : g ∈ pivotalBonds ω u v) :=
    (Auxiliary21.key ω g p hp.isTrail.edges_nodup (SimpleGraph.Reachable.refl _) (Auxiliary21.not_reach hg)).2
  have hle : η ≤ ω := fun r => by simp only [η,cut,setBonds]; split <;> simp
  have hc : c ∈ cluster η b := ht.source_mem j
  have hb : b ∈ (edge q i).val := by rw [edge,contact_val (ht.ne i)]; exact Sym2.mem_mk_right _ _
  have hcc : c ∈ (edge q j).val := by rw [edge,contact_val (ht.ne j)]; exact Sym2.mem_mk_left _ _
  constructor
  · intro hg
    have ne (k) : (edge q k).val ≠ g.val := by
      intro he
      have ht' := hg.1
      rw [← Subtype.ext he] at ht'
      exact Bool.false_ne_true ((ite_eq_left (mem_contacts.mpr ⟨k,rfl⟩)).symm.trans ht')
    have sub : Function.update η g false ≤ η := fun r => by by_cases h : r = g <;> simp [h]
    let W (x : Site) := (∃ k : Fin (d+1), k.val < 2 ∧ x ∈ cluster η (X k)) ∨
      x ∈ cluster (Function.update η g false) b
    have idx {x k} (hx : x ∈ cluster η (X k)) (hw : W x) : k.val ≤ 2 := by
      rcases hw with ⟨l,hl,hx'⟩ | hx'
      · exact (ht.index_eq hx hx') ▸ hl.le
      · have eq : k = i.succ := ht.index_eq hx (cluster_mono sub b hx')
        rw [eq]; exact le_rfl
    have left (z) (hz : z ∈ cluster (Function.update ω g false) u) : W z := by
      induction hz with
      | refl => exact .inl ⟨0,by simp,mem_cluster_self _ _⟩
      | @tail x y _ hxy ih =>
        obtain ⟨hn,ho⟩ := hxy
        let r : Bond := ⟨s(x,y),Sym2.mk_isDiag_iff.not.mpr hn⟩
        change Function.update ω g false r = true at ho
        have hr : r ≠ g := by intro he; simp [he] at ho
        rw [Function.update_of_ne hr] at ho
        by_cases he : r ∈ contacts q.1 q.2
        · obtain ⟨l,hl⟩ := mem_contacts.mp he
          rcases Sym2.eq_iff.mp ((congrArg Subtype.val hl.symm).trans (contact_val (ht.ne l))) with
            ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · have hl' : l.val < 2 := by
              rcases ih with ⟨k,hk,hx⟩ | hx
              · rwa [show l.val = k.val from congrArg Fin.val (ht.index_eq (ht.source_mem l) hx)]
              · have eq : l.castSucc = i.succ := ht.index_eq (ht.source_mem l) (cluster_mono sub b hx)
                have : l = j := Fin.ext (congrArg (Fin.val (n := d+1)) eq)
                subst l; exact (hg.2.2 hx).elim
            by_cases heq : l = i
            · subst l; exact .inr (mem_cluster_self _ _)
            · exact .inl ⟨l.succ,by simp [i,first,Fin.ext_iff] at heq; simp; omega,mem_cluster_self _ _⟩
          · have hl' := idx (k := l.succ) (mem_cluster_self η (q.2 l)) ih
            exact .inl ⟨l.castSucc,by simpa using Nat.lt_of_succ_le hl',ht.source_mem l⟩
        have hh : η r = true := (ite_eq_right he).trans ho
        exact ih.imp (fun ⟨k,hk,hx⟩ => ⟨k,hk,hx.tail ⟨hn,hh⟩⟩)
          (fun hx => hx.tail ⟨hn,(Function.update_of_ne hr _ _).trans hh⟩)
    have hg' : g ∈ pivotalBonds ω u v :=
      ⟨Bool.le_iff_imp.mp (hle g) hg.1,hv,fun hv' => by
        have := idx (ht.1 (Fin.last d)) (by simpa [chainTarget] using left v hv')
        simp at this; omega⟩
    refine ⟨hg',?_,?_⟩
    · have hw : q.1 i ∈ cluster (Function.update ω g false) u := by
        have reach (k : Fin (d+1)) (hk : k.val < 2) (z : Site) (hz : z ∈ cluster η (X k)) :
            z ∈ cluster (Function.update ω g false) (X k) := by
          induction hz with
          | refl => exact mem_cluster_self _ _
          | @tail x y hx hxy ih =>
            obtain ⟨hn,ho⟩ := hxy
            let r : Bond := ⟨s(x,y),Sym2.mk_isDiag_iff.not.mpr hn⟩
            have hr : r ≠ g := by
              intro he
              obtain ⟨w⟩ := Auxiliary678.reachable.mpr hc
              have hm := Auxiliary21.mem_edges w hg
              rw [← he] at hm
              have eq : k = i.succ := ht.index_eq hx (Auxiliary678.reachable.mp
                ⟨w.takeUntil x (w.fst_mem_support_of_mem_edges hm)⟩)
              rw [eq] at hk; exact lt_irrefl _ hk
            exact ih.tail ⟨hn,(Function.update_of_ne hr _ _).trans (Bool.le_iff_imp.mp (hle r) ho)⟩
        let l : Fin d := ⟨0,by omega⟩
        have ha := reach l.castSucc (by simp [l]) _ (ht.source_mem l)
        have ho := (Function.update_of_ne (show edge q l ≠ g from fun h => ne l (congrArg Subtype.val h))
          false ω).trans (piv l).1
        have hb' : q.2 l ∈ cluster (Function.update ω g false) u :=
          ha.tail ⟨ht.ne l,by simpa [edge,contact,ht.ne l] using ho⟩
        rw [← cluster_eq_of_mem hb']
        exact reach i.castSucc (by simp [i,first]) _ (ht.source_mem i)
      have hm := Auxiliary21.mem_edges p (piv i)
      exact lt_of_not_ge fun h => (key hg' _ hm (ne i)).2
        (h.lt_of_ne fun h => ne i ((List.idxOf_inj hm).mp h.symm)) (q.1 i)
        (by rw [edge,contact_val (ht.ne i)]; exact Sym2.mem_mk_left _ _) (Auxiliary678.reachable.mpr hw)
    · have hm := Auxiliary21.mem_edges p (piv j)
      refine lt_of_not_ge fun h => ?_
      have hw := (key hg' _ hm (ne j)).1 (h.lt_of_ne fun h => ne j ((List.idxOf_inj hm).mp h)) c hcc
      rcases left c (Auxiliary678.reachable.mp hw) with ⟨k,hk,hc'⟩ | hc'
      · have eq : k = i.succ := ht.index_eq hc' hc
        rw [eq] at hk; exact lt_irrefl _ hk
      exact hg.2.2 hc'
  · rintro ⟨hg,h₁,h₂⟩
    have hbr := (key hg _ (Auxiliary21.mem_edges p (piv i)) (fun h => h₁.ne (congrArg (fun x => p.edges.idxOf x) h))).1 h₁ b hb
    have hcr := (key hg _ (Auxiliary21.mem_edges p (piv j)) (fun h => h₂.ne (congrArg (fun x => p.edges.idxOf x) h.symm))).2 h₂ c hcc
    exact pivotalBonds_antitone hle hc ⟨hg.1,cluster_mono hle _ hc,fun h => hcr (hbr.trans (Auxiliary678.reachable.mpr h))⟩

private def mid (q : Lab d) (ω : Config) :=
  if h : 3 ≤ d then pivotalDist ω (q.2 (first h)) (q.1 (second h)) else 0
private def total (d : ℕ) (w : ℕ → ℝ≥0∞) (n : ℕ) :=
  ∑ E ∈ (Finset.range n).powersetCard d, w (if 3 ≤ d then (Auxiliary650.gapSet n E 2).card else 0)
private theorem ordered_gap {n : ℕ} {D : Finset ℕ} (hs : D ⊆ Finset.range n) (h : D.card = d)
    (hd : 3 ≤ d) :
    (Auxiliary650.gapSet n D 2 : Set ℕ) = Ioo (D.orderEmbOfFin h (first hd)) (D.orderEmbOfFin h (second hd)) := by
  let a := D.orderEmbOfFin h
  have hm (i) : a i ∈ D := D.orderEmbOfFin_mem h i
  have card (i) : (D.filter (· < a i)).card = i.val := by
    rw [← Fin.card_Iio]
    symm
    refine Finset.card_bij (fun j _ => a j) (fun j hj => Finset.mem_filter.mpr
      ⟨hm j,a.strictMono (Finset.mem_Iio.mp hj)⟩) (fun _ _ _ _ he => a.injective he) ?_
    intro x hx
    obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,rfl⟩ := show x ∈ range a by rw [show range a = _ from D.range_orderEmbOfFin h]; exact hx
    exact ⟨j,Finset.mem_Iio.mpr (a.lt_iff_lt.mp hl),rfl⟩
  have mono {x y : ℕ} (hxy : x ≤ y) : (D.filter (· < x)).card ≤ (D.filter (· < y)).card :=
    Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ h => lt_of_lt_of_le h hxy))
  ext x
  simp only [Auxiliary650.gapSet,Finset.mem_coe,Finset.mem_filter,Finset.mem_range,mem_Ioo]
  constructor
  · rintro ⟨_,hn,hx⟩
    refine ⟨lt_of_not_ge (fun he => ?_),lt_of_not_ge (fun he => ?_)⟩
    · have hh := mono he
      rw [hx,card] at hh; exact absurd (show 2 ≤ 1 from hh) (by decide)
    · have hl := lt_of_le_of_ne he (fun he' => hn (he' ▸ hm (second hd)))
      have hh := Finset.card_lt_card (show D.filter (· < a (second hd)) ⊂ D.filter (· < x) from
        Finset.ssubset_iff.mpr ⟨a (second hd),by simp,by
          intro y hy; simp at hy ⊢; rcases hy with rfl|⟨hy,hy'⟩
          · exact ⟨hm _,hl⟩
          · exact ⟨hy,hy'.trans hl⟩⟩)
      rw [hx,card] at hh; exact lt_irrefl 2 hh
  · rintro ⟨hl,hr⟩
    have he (y) (hy : y ∈ D) : y ≤ a (first hd) ∨ a (second hd) ≤ y := by
      obtain ⟨k,rfl⟩ := show y ∈ range a by rw [show range a = _ from D.range_orderEmbOfFin h]; exact hy
      simp only [a.le_iff_le,Fin.le_def,first,second]; omega
    refine ⟨hr.trans (Finset.mem_range.mp (hs (hm _))),fun hx => (he x hx).elim hl.not_ge hr.not_ge,?_⟩
    rw [show D.filter (· < x) = D.filter (· < a (second hd)) from Finset.filter_congr
      (fun y hy => ⟨fun h => h.trans hr,fun h => lt_of_le_of_lt ((he y hy).resolve_right h.not_ge) hl⟩)]
    exact card _

private theorem realize {ω : Config} {u v : Site} {r : Fin d ↪ Bond}
    (h : Auxiliary652.Ordered r u v ω) : ∃ q : Lab d, ω ∈ opened u v q ∧ ∀ i, edge q i = r i := by
  obtain ⟨A,ha,_⟩ := h.chain
  choose x hx y hy he using ha.2.2.2.2
  let q : Lab d := (x,y)
  have he' (i) : edge q i = r i := Subtype.ext ((contact_val
    (Sym2.mk_isDiag_iff.not.mp ((he i) ▸ (r i).property))).trans (he i).symm)
  have eq : contacts x y = Auxiliary652.selected r := by
    ext e; rw [mem_contacts,Auxiliary652.mem_selected]; exact exists_congr fun i => by rw [← he' i]
  refine ⟨q,⟨?_,?_⟩,he'⟩
  · intro e hm; obtain ⟨i,rfl⟩ := mem_contacts.mp hm; rw [show contact _ _ = _ from he' i]; exact (h.2.1 i).1
  · rw [chain_iff]
    change IsChain (setBonds (contacts x y) false ω) u v x y
    rw [eq]
    have hh (i) : cluster (setBonds (Auxiliary652.selected r) false ω) (chainRoot u y i) = A i := by
      cases i using Fin.cases with
      | zero => exact Auxiliary652.cluster_at (ha.2.1 _) ha.2.2.1
      | succ i => exact Auxiliary652.cluster_at (ha.2.1 _) (hy i)
    simp only [Auxiliary107.IsChain,hh]; refine ⟨?_,ha.1⟩
    intro i; cases i using Fin.lastCases with
    | last => simpa [chainTarget] using ha.2.2.2.1
    | cast i => simpa [chainTarget] using hx i

private theorem count {ω : Config} {u v : Site} (hv : v ∈ cluster ω u) (d : ℕ) (w : ℕ → ℝ≥0∞) :
    (∑' q : Lab d, (opened u v q).indicator (fun ξ => w (mid q (cut q ξ))) ω) =
      total d w (pivotalDist ω u v) := by
  let n := pivotalDist ω u v
  let S := {q : Lab d | ω ∈ opened u v q}
  have hS : (S.encard : ℝ≥0∞) = (n.choose d : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one,tsum_subtype S (fun _ => (1 : ℝ≥0∞))]
    simp only [indicator_apply,S,opened,mem_ofPred_eq]
    simpa only [Auxiliary678.empty_off,Auxiliary678.empty_close,ite_eq_left hv] using
      chain_count ∅ u v d ω (fun _ p _ _ he => Auxiliary21.mem_edges p he)
  have hfin : S.Finite := by by_contra hn; rw [Infinite.encard_eq hn] at hS; simp at hS
  let _ := hfin.fintype
  let _ := (pivotalBonds_finite hv).fintype
  obtain ⟨p,hp⟩ := (Auxiliary678.reachable.mpr hv).exists_isPath
  let pos (g : pivotalBonds ω u v) := p.edges.idxOf g.val.val
  obtain ⟨E,hE⟩ := Auxiliary678.enumerate (n := n)
    (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)) pos (fun g _ h =>
      Subtype.ext (Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p g.property)).mp h)))
  let T := (Finset.range n).powersetCard d
  have sub (D : T) := Finset.mem_powersetCard.mp D.property
  let a (D : T) := D.val.orderEmbOfFin (sub D).2
  let b (D : T) (i : Fin d) : Fin n :=
    ⟨a D i,Finset.mem_range.mp ((sub D).1 (D.val.orderEmbOfFin_mem _ i))⟩
  let r (D : T) : Fin d ↪ Bond := ⟨fun i => (E (b D i)).val, fun i j h =>
    (a D).injective (congrArg Fin.val (E.injective (Subtype.ext h)))⟩
  have ho (D : T) : Auxiliary652.Ordered (r D) u v ω :=
    ⟨hv,fun i => (E (b D i)).property,p,hp,fun i j h => (hE _ _).mpr ((a D).strictMono h)⟩
  choose q hq he using fun D => realize (ho D)
  let f (D : T) : S := ⟨q D,hq D⟩
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    constructor
    · intro D G h
      have eq : a D = a G := by
        ext i
        have hi : r D i = r G i := (he D i).symm.trans (by rw [show q D = q G from congrArg Subtype.val h]; exact he G i)
        exact congrArg Fin.val (E.injective (Subtype.ext hi))
      exact Subtype.ext (Finset.coe_injective ((D.val.range_orderEmbOfFin (sub D).2).symm.trans
        ((congrArg (fun α : Fin d ↪o ℕ => range α) eq).trans (G.val.range_orderEmbOfFin _))))
    · rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_range,← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
      rw [← hfin.cast_ncard_eq,ENat.toENNReal_coe] at hS
      exact_mod_cast hS.symm
  trans ∑' q : S, w (mid q.val (cut q.val ω))
  · exact (tsum_subtype S (fun q => w (mid q (cut q ω)))).symm
  rw [← (Equiv.ofBijective f bij).tsum_eq,
    tsum_fintype,total]
  conv_rhs => rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun D _ => congrArg w ?_
  change mid (q D) (cut (q D) ω) = _
  unfold mid
  split_ifs with hd
  · let l := b D (first hd)
    let k := b D (second hd)
    have eq : pivotalBonds (cut (q D) ω) ((q D).2 (first hd)) ((q D).1 (second hd)) =
        (fun i => (E i).val) '' Ioo l k := by
      ext g; rw [gap hd (hq D) p hp,he,he]
      constructor
      · rintro ⟨hg,h₁,h₂⟩
        obtain ⟨i,hi⟩ := E.surjective ⟨g,hg⟩
        refine ⟨i,⟨(hE _ _).mp ?_,(hE _ _).mp ?_⟩,congrArg Subtype.val hi⟩ <;> rw [hi]
        · exact h₁
        exact h₂
      · rintro ⟨i,hi,rfl⟩
        exact ⟨(E i).property,(hE _ _).mpr hi.1,(hE _ _).mpr hi.2⟩
    have hv' : Fin.val '' Ioo l k = (Auxiliary650.gapSet n D.val 2 : Set ℕ) := by
      rw [ordered_gap (sub D).1 (sub D).2 hd]
      exact Set.ext fun x => ⟨fun ⟨i,hi,h⟩ => h ▸ (show i.val ∈ Ioo l.val k.val from hi),
        fun hx => ⟨⟨x,lt_trans hx.2 k.isLt⟩,hx,rfl⟩⟩
    rw [pivotalDist,eq,ncard_image_of_injective _ (show Function.Injective (fun i => (E i).val) from Subtype.val_injective.comp E.injective),
      ← ncard_image_of_injective _ Fin.val_injective,hv',ncard_coe_finset]
  rfl

private theorem switch_one (hL : 1 ≤ L) (hβ : 0 < β) (p : Lab d) (u v : Site)
    (w : Config → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ ω, rate L p * (closed u v p).indicator w ω
      ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ d) *
        ∫⁻ ω, (opened u v p).indicator (fun ξ => w (cut p ξ)) ω
          ∂percolationMeasure L β := by
  let R := contacts p.1 p.2
  let f := fun ξ => w (cut p ξ)
  have hm : Measurable ((opened u v p).indicator f) :=
    (hw.comp (Auxiliary678.meas_set R false)).indicator (measurable_openChainEvent _ _ _ _ _)
  by_cases hc : (closed u v p).Nonempty
  · obtain ⟨η, hη⟩ := hc
    obtain ⟨hcard, hn⟩ := chainEvent_contacts hη
    have hr (i : Fin d) : bondRate L (contact (p.1 i) (p.2 i)) =
        interaction L (p.2 i - p.1 i) := by
      rw [bondRate_eq, contact_val (hn i)]
      rfl
    by_cases h : ∀ e ∈ R, bondRate L e = entryJ L
    · have he : rate L p = ENNReal.ofReal (entryJ L ^ d) := by
        have hrate (i : Fin d) : interaction L (p.2 i - p.1 i) = entryJ L :=
          (hr i).symm.trans (h _ (mem_contacts.mpr ⟨i, rfl⟩))
        simp [rate, hrate, ENNReal.ofReal_pow (Auxiliary218.entryJ_nonneg' L)]
      rw [lintegral_const_mul _ (hw.indicator (measurable_chainEvent _ _ _ _ _)), he]
      have hs : Auxiliary678.Switch L β := Auxiliary652.switching_rate_identity hL hβ
      have hs' := hs R h _ hm
      rw [show R.card = d from hcard] at hs'
      refine Eq.trans ?_ (hs'.trans ?_)
      · apply congrArg (_ * ·)
        refine lintegral_congr fun ω => ?_
        by_cases ho : ∀ e ∈ R, ω e = false
        · have hfix : cut p (setBonds R true ω) = ω := by
            funext e
            change setBonds R false _ _ = _
            by_cases he : e ∈ R <;> simp [setBonds, he, ho]
          rw [ite_eq_left ho, indicator_apply, indicator_apply, closedChain_iff,
            and_iff_right ho]
          simp only [f, hfix, opened]
          rfl
        · exact (indicator_of_notMem (fun hc' => ho (closedChain_iff.mp hc').1) _).trans
            (ite_eq_right ho).symm
      · apply congrArg (_ * ·)
        refine lintegral_congr fun ω => ?_
        split <;> rename_i ho
        · rfl
        · exact (indicator_of_notMem (fun hw : ω ∈ opened u v p => ho hw.1) f).symm
    · obtain ⟨e, he, hne⟩ := not_forall₂.mp h
      have hzero : rate L p = 0 := by
        obtain ⟨i, rfl⟩ := mem_contacts.mp he
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [← hr, (Auxiliary218.bondRate_cases L _).resolve_right hne, ENNReal.ofReal_zero]
      have hvan : (opened u v p).indicator f =ᵐ[percolationMeasure L β] 0 := by
        filter_upwards [Auxiliary678.ae_rate L β] with ω hw
        exact indicator_of_notMem (fun hω : ω ∈ opened u v p => hne (hw _ (hω.1 e he))) f
      rw [lintegral_congr_ae hvan]
      simp [hzero]
  · have ho : ¬ (opened u v p).Nonempty := fun ⟨_, h⟩ => hc ⟨_, h.2⟩
    simp [Set.not_nonempty_iff_eq_empty.mp hc, Set.not_nonempty_iff_eq_empty.mp ho]

private def outside {n : ℕ} (X : Fin n → Site) (A B : Shape) : Set Config :=
  {ω | (A : Set Site) ∈ clusters ω ∧ (∀ i, X i ∉ A) ∧
    (B : Set Site) ∈ clusters ω ∧ (∀ i, X i ∉ B) ∧ B ≠ A}
private theorem out_meas {n : ℕ} (X : Fin n → Site) (A B : Shape) : MeasurableSet (outside X A B) := by
  simp only [outside,ofPred_and]
  exact (Auxiliary574.clusterEvent_meas _).inter ((MeasurableSet.const _).inter
    ((Auxiliary574.clusterEvent_meas _).inter ((MeasurableSet.const _).inter (MeasurableSet.const _))))
private abbrev extEvt (u : Site) (A B : Shape) := outside (fun _ : Fin 1 => u) A B

private theorem out_eq {u v : Site} {ω : Config} {p : Lab d} (h : ω ∈ opened u v p) (A B : Shape) :
    cut p ω ∈ outside (chainRoot u p.2) A B ↔ ω ∈ extEvt u A B := by
  have ht := chain_iff.mp h.2
  let X := chainRoot u p.2
  let η := cut p ω
  have step (C : Shape) : (C : Set Site) ∈ clusters η ∧ (∀ i, X i ∉ C) ↔
      (C : Set Site) ∈ clusters ω ∧ (∀ _i : Fin 1, u ∉ C) := by
    have hag (he : (C : Set Site) ∈ clusters η ∨ (C : Set Site) ∈ clusters ω)
        (hc : ∀ i, X i ∉ C) (e : Bond) (hm : ∃ a ∈ C, a ∈ e.val) : η e = ω e := by
      apply ite_eq_right
      intro he'
      obtain ⟨i,rfl⟩ := mem_contacts.mp he'
      obtain ⟨a,ha,hmem⟩ := hm
      rw [contact_val (ht.ne i),Sym2.mem_iff] at hmem
      rcases hmem with rfl|rfl
      · apply hc i.castSucc
        have hm' := (mem_cluster_comm _ _ _).mp (ht.source_mem i)
        rcases he with hC|hC
        · rwa [Auxiliary652.cluster_at hC ha] at hm'
        have hl : η ≤ ω := fun r => by simp only [η,cut,setBonds]; split <;> simp
        rw [← Finset.mem_coe,← Auxiliary652.cluster_at hC ha]
        exact cluster_mono hl _ hm'
      exact hc i.succ ha
    constructor
    · rintro ⟨he,hc⟩
      obtain ⟨x,hx⟩ := he
      exact ⟨⟨x,Auxiliary574.touch_cluster_eq hx (hag (.inl ⟨x,hx⟩) hc)⟩,fun _ => hc 0⟩
    · rintro ⟨he,hu⟩
      have hc (i) : X i ∉ C := by
        intro hi
        apply hu 0
        have hm := ht.prefix (ω := ω) (fun r => by simp only [setBonds]; split <;> simp)
          i (fun k _ => h.1 _ (mem_contacts.mpr ⟨k,rfl⟩))
        have hs : chainTarget p.1 v i ∈ cluster ω (X i) :=
          cluster_mono (show η ≤ ω from fun r => by simp only [η,cut,setBonds]; split <;> simp) _ (ht.1 i)
        rw [← Finset.mem_coe,← Auxiliary652.cluster_at he hi,← cluster_eq_of_mem hs,cluster_eq_of_mem hm]
        exact mem_cluster_self _ _
      obtain ⟨x,hx⟩ := he
      exact ⟨⟨x,Auxiliary574.touch_cluster_eq hx fun e h => (hag (.inr ⟨x,hx⟩) hc e h).symm⟩,hc⟩
  simp only [extEvt,outside,mem_ofPred_eq,← and_assoc]
  exact and_congr ((and_assoc.trans ((and_congr (step A) (step B)).trans and_assoc.symm))) Iff.rfl

private def kernel (L : ℕ) (d : ℕ) (w : ℕ → ℝ≥0∞) (A B : Shape) (u v : Site) (ω : Config) :=
  ∑' p : Lab d, rate L p * (closed u v p).indicator
    ((outside (chainRoot u p.2) A B).indicator (fun ξ => w (mid p ξ))) ω
private theorem mid_meas (p : Lab d) (w : ℕ → ℝ≥0∞) : Measurable (fun ξ => w (mid p ξ)) := by
  unfold mid; split
  · exact (measurable_of_countable w).comp (pivotalDist_measurable _ _)
  exact measurable_const
private theorem switched (hL : 1 ≤ L) (hβ : 0 < β) (d : ℕ) (w : ℕ → ℝ≥0∞) (A B : Shape) (u v : Site) :
    (∫⁻ ω, kernel L d w A B u v ω ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ d) *
      ∫⁻ ω, if v ∈ cluster ω u ∧ ω ∈ extEvt u A B then total d w (pivotalDist ω u v) else 0
        ∂percolationMeasure L β := by
  let f (p : Lab d) := (outside (chainRoot u p.2) A B).indicator (fun ξ => w (mid p ξ))
  have hm (p) : Measurable (f p) := (mid_meas p w).indicator (out_meas _ A B)
  unfold kernel
  rw [lintegral_tsum fun p => (((hm p).indicator (measurable_chainEvent _ _ _ _ _)).const_mul
    (rate L p)).aemeasurable]
  simp_rw [switch_one hL hβ _ u v _ (hm _),ENNReal.tsum_mul_left]
  have hm' (p : Lab d) : Measurable ((opened u v p).indicator (fun ξ => f p (cut p ξ))) :=
    ((hm p).comp (Auxiliary678.meas_set _ false)).indicator (measurable_openChainEvent _ _ _ _ _)
  rw [← lintegral_tsum (fun p => (hm' p).aemeasurable)]
  refine congrArg (_ * ·) (lintegral_congr fun ω => ?_)
  split
  next h =>
    rw [← count h.1]
    refine tsum_congr fun p => ?_
    by_cases hp : ω ∈ opened u v p
    · simp only [indicator_of_mem hp,f,indicator_of_mem ((out_eq hp A B).mpr h.2)]
    simp [hp]
  next h =>
    rw [← tsum_zero (α := ℝ≥0∞) (β := Lab d)]
    apply tsum_congr
    intro p
    by_cases hp : ω ∈ opened u v p
    · rw [indicator_of_mem hp]
      exact indicator_of_notMem (fun he => h ⟨((chain_iff.mp hp.2).pivotal rfl hp.1).1,
        (out_eq hp A B).mp he⟩) _
    exact indicator_of_notMem hp _

private theorem tuple_eq {n : ℕ} (D : Fin n → Shape) : tupleEvent D = Auxiliary155.tupleEvent D := by
  ext ω; simp only [tupleEvent,Auxiliary155.tupleEvent,mem_ofPred_eq,Function.Injective,Finset.coe_inj]
open Auxiliary682 (weight)
private def marks (f : Site → ℝ≥0∞) (A B : Shape) := ∑ x ∈ A, ∑ y ∈ B, f (y-x)
private def tri (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (f : Site → ℝ≥0∞) (D : Fin 3 → Shape) :=
  ∑ b ∈ D 0, ∑ c ∈ D 0, (∫⁻ ω, (tupleEvent D).indicator (fun η => w (pivotalDist η b c)) ω
    ∂percolationMeasure L β) * (weight L (D 1) (D 2) b c * marks f (D 1) (D 2))
private theorem reroot (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (f : Site → ℝ≥0∞) :
    (∑' D, tri L β w f D * rootFactor 0 (D 0)) = ∑' D, tri L β w f D * rootFactor 0 (D 1) := by
  let t (x y : Site) := ∑' D, tri L β w f D * rootFactor x (D 0) * rootFactor y (D 1)
  have hs (z : Site) (D : Fin 3 → Shape) : tri L β w f (Auxiliary155.shiftTuple z D) = tri L β w f D := by
    have hh (b c : Site) : (∫⁻ ω, (tupleEvent (Auxiliary155.shiftTuple z D)).indicator
        (fun η => w (pivotalDist η (b+z) (c+z))) ω ∂percolationMeasure L β) =
        ∫⁻ ω, (tupleEvent D).indicator (fun η => w (pivotalDist η b c)) ω ∂percolationMeasure L β := by
      rw [← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
        (shiftConfig z).measurableEmbedding]
      refine lintegral_congr fun ω => ?_
      simp only [indicator_apply,Auxiliary678.pivotal_shift]
      rw [tuple_eq,tuple_eq]; exact if_congr (Auxiliary155.mem_tupleEvent_shift ω z D) rfl rfl
    unfold tri
    rw [Auxiliary155.shiftTuple_apply,Finset.sum_image (add_left_injective z).injOn]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_image (add_left_injective z).injOn]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hh]
    simp only [weight,marks,Auxiliary155.shiftTuple_apply,Finset.coe_image,Auxiliary45.mergeRate_shift,
      attachWeight,Finset.sum_image (add_left_injective z).injOn,add_sub_add_right_eq_sub]
  have ht (x y z : Site) : t (x+z) (y+z) = t x y := by
    unfold t; rw [← (Auxiliary155.shiftTuple z).tsum_eq]
    exact tsum_congr fun D => by
      rw [hs]; simp only [Auxiliary155.shiftTuple_apply,rootFactor,indicator_apply,Finset.mem_coe,
        Finset.card_image_of_injective _ (add_left_injective z)]
      simp
  have one (D : Fin 3 → Shape) (i : Fin 3) :
      tri L β w f D * (∑' x, rootFactor x (D i)) = tri L β w f D := by
    by_cases h : (tupleEvent D).Nonempty
    · obtain ⟨ω,hω⟩ := h
      obtain ⟨x,hx⟩ := hω.1 i
      rw [Auxiliary574.tsum_rootFactor _ ⟨x,Finset.mem_coe.mp (hx.symm ▸ mem_cluster_self ω x)⟩,mul_one]
    simp [tri,Set.not_nonempty_iff_eq_empty.mp h]
  have ho : (∑' y, t 0 y) = ∑' D, tri L β w f D * rootFactor 0 (D 0) := by
    unfold t; rw [tsum_comm]
    exact tsum_congr fun D => by rw [ENNReal.tsum_mul_left,mul_right_comm,one]
  have hi : (∑' x, t x 0) = ∑' D, tri L β w f D * rootFactor 0 (D 1) := by
    unfold t; rw [tsum_comm]
    exact tsum_congr fun D => by rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,one]
  rw [← ho,← hi,← (Equiv.neg Site).tsum_eq (fun x => t x 0)]
  exact tsum_congr fun y => by simpa using (ht 0 y (-y)).symm

private def src (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (f : Site → ℝ≥0∞) :=
  ∫⁻ p, w p.1 * f p.2.2 ∂F18.sourceLaw L β
private theorem source (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (f : Site → ℝ≥0∞) :
    src L β w f = (∑' D, tri L β w f D * rootFactor 0 (D 1)) *
      ENNReal.ofReal (cycleUnitU L β 3)⁻¹ := by
  have aux (F A B : Shape) :
      tri L β w f ![F,A,B] * rootFactor 0 F = {B | B ≠ A}.indicator
        (fun B => ∑ b ∈ F, ∑ c ∈ F, Auxiliary682.mass L β F b c w *
          (Auxiliary682.pair L β F A B b c * marks f A B)) B := by
    unfold tri
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,show ![F,A,B] (2 : Fin 3) = B from rfl,Finset.sum_mul]
    conv_rhs => simp only [indicator_apply,mem_ofPred_eq]
    by_cases h : B ≠ A
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => ?_
      have eq : (∫⁻ ω, (tupleEvent ![F,A,B]).indicator (fun η => w (pivotalDist η b c)) ω
          ∂percolationMeasure L β) * rootFactor 0 F =
          Auxiliary682.mass L β F b c w * percolationMeasure L β (Auxiliary682.outside F A B) := by
        rw [Auxiliary682.mass,← Auxiliary682.separate L β F A B b c hb w,← lintegral_mul_const _
          ((show Measurable (fun ω => w (pivotalDist ω b c)) from (measurable_of_countable w).comp (pivotalDist_measurable b c)).indicator
            (Auxiliary574.tupleEvent_meas _))]
        refine lintegral_congr fun ω => ?_
        have hv := Auxiliary682.valid F A B ω
        change ω ∈ tupleEvent ![F,A,B] ∧ (0 : Site) ∈ F ↔ _ at hv
        simp only [rootFactor,indicator_apply,Finset.mem_coe,Auxiliary682.seed]
        split_ifs <;> first | solve | simp; done | ac_rfl | tauto
      rw [mul_right_comm,eq,Auxiliary682.pair]; ac_rfl
    have he : tupleEvent ![F,A,B] = ∅ := Set.eq_empty_of_forall_notMem fun _ hw =>
      h fun he => (by decide : (2 : Fin 3) ≠ 1) (hw.2 he)
    simp [he,h]
  rw [← reroot,Auxiliary682.triple]
  simp only [Matrix.cons_val_zero,aux,← tsum_subtype]
  simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  unfold src F18.sourceLaw F18.seedClockSum
  simp only [lintegral_sum_measure,lintegral_finsetSum_measure,lintegral_smul_measure,
    lintegral_dirac,smul_eq_mul,← ENNReal.tsum_mul_right,Finset.sum_mul]
  refine tsum_congr fun F => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,Auxiliary682.mass_eq]
  simp only [Finset.sum_mul,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,← Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  conv_rhs => simp only [tsum_comm (ι' := ℕ)]
  refine tsum_congr fun N => tsum_congr fun A => tsum_congr fun B => ?_
  unfold Auxiliary682.pair weight Auxiliary682.outside marks
  ac_rfl

private abbrev PathT (d : ℕ) := Fin (d+1) → Shape
private abbrev pack (A B : Shape) (X : PathT d) : Fin (d+3) → Shape := Fin.cons A (Fin.snoc X B)
private def fits (X : PathT d) (p : Lab d) := ∀ i, p.1 i ∈ X i.castSucc ∧ p.2 i ∈ X i.succ
private theorem split_event (A B : Shape) (X : PathT d) (ω : Config) :
    ω ∈ tupleEvent (pack A B X) ↔ ω ∈ tupleEvent X ∧
      (A : Set Site) ∈ clusters ω ∧ A ∉ range X ∧ (B : Set Site) ∈ clusters ω ∧ B ∉ range X ∧ B ≠ A := by
  rw [pack,Auxiliary574.tupleEvent_cons]
  simp only [Auxiliary574.extensionEvent,Auxiliary574.tupleEvent_snoc,mem_inter_iff,mem_ofPred_eq,mem_range,
    Fin.exists_fin_succ',Fin.snoc_castSucc,Fin.snoc_last]; tauto
private theorem tuple_iff (A B : Shape) (u v : Site) (ω : Config) (X : PathT d) (p : Lab d) :
    ω ∈ tupleEvent (pack A B X) ∧ fits X p ∧ u ∈ X 0 ∧ v ∈ X (Fin.last d) ↔
    ω ∈ closed u v p ∧ ω ∈ outside (chainRoot u p.2) A B ∧
      ∀ i, (X i : Set Site) = cluster ω (chainRoot u p.2 i) := by
  rw [split_event,chain_iff]
  have ext (he : ∀ i, (X i : Set Site) = cluster ω (chainRoot u p.2 i)) (C : Shape)
      (hc : (C : Set Site) ∈ clusters ω) : C ∉ range X ↔ ∀ i, chainRoot u p.2 i ∉ C := by
    simp only [mem_range,not_exists]
    exact forall_congr' fun i => not_congr ⟨fun h => by rw [← h,← Finset.mem_coe,he]; exact mem_cluster_self _ _,
      fun h => Finset.coe_injective ((he i).trans (Auxiliary652.cluster_at hc h))⟩
  constructor
  · rintro ⟨⟨h,ha,na,hb,nb,hne⟩,hf,hu,hv⟩
    have he (i) : (X i : Set Site) = cluster ω (chainRoot u p.2 i) := by
      refine (Auxiliary652.cluster_at (h.1 i) ?_).symm
      cases i using Fin.cases with
      | zero => exact hu
      | succ i => exact (hf i).2
    refine ⟨⟨fun i => ?_,fun i j e => h.2 (Finset.coe_injective ((he i).trans (e.trans (he j).symm)))⟩,
      ⟨ha,(ext he A ha).mp na,hb,(ext he B hb).mp nb,hne⟩,he⟩
    rw [← he]; cases i using Fin.lastCases with
    | last => simpa [chainTarget] using hv
    | cast i => simpa [chainTarget] using (hf i).1
  · rintro ⟨h,⟨ha,na,hb,nb,hne⟩,he⟩
    have hm (i) : chainRoot u p.2 i ∈ X i := by rw [← Finset.mem_coe,he]; exact mem_cluster_self _ _
    refine ⟨⟨⟨fun i => ⟨_,(he i).symm⟩,fun i j e => h.2 ((he i).symm.trans (by rw [e,he]))⟩,
      ha,(ext he A ha).mpr na,hb,(ext he B hb).mpr nb,hne⟩,fun i => ⟨?_,hm i.succ⟩,hm 0,?_⟩
    · rw [← Finset.mem_coe,he]; exact h.source_mem i
    rw [← Finset.mem_coe,he]; simpa [chainTarget] using h.1 (Fin.last d)

private def inside (L : ℕ) (w : ℕ → ℝ≥0∞) (X : PathT d) (ω : Config) :=
  ∑' p : Lab d, (if fits X p then rate L p else 0) * w (mid p ω)
private def links (L : ℕ) (A B : Shape) (X : PathT d) :=
  ∑ u ∈ X 0, ∑ v ∈ X (Fin.last d), weight L A B u v
private def raw (L : ℕ) (β : ℝ≥0) (d : ℕ) (w : ℕ → ℝ≥0∞) (f : Site → ℝ≥0∞) :=
  ∑' A, ∑' B, ∑' X : PathT d, (∫⁻ ω, (tupleEvent (pack A B X)).indicator
    (inside L w X) ω ∂percolationMeasure L β) * links L A B X * marks f A B * rootFactor 0 A
private theorem row (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℕ) (w : ℕ → ℝ≥0∞) (A B : Shape) (u v : Site) :
    (∑' X : PathT d, if u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      (∫⁻ ω, (tupleEvent (pack A B X)).indicator (inside L w X) ω ∂percolationMeasure L β) else 0) =
    ∫⁻ ω, kernel L d w A B u v ω ∂percolationMeasure L β := by
  let R (X : PathT d) (ω : Config) (p : Lab d) :=
    if ω ∈ tupleEvent (pack A B X) ∧ fits X p ∧ u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      rate L p * w (mid p ω) else 0
  have he (X : PathT d) : (if u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      (∫⁻ ω, (tupleEvent (pack A B X)).indicator (inside L w X) ω ∂percolationMeasure L β) else 0) =
      ∫⁻ ω, ∑' p, R X ω p ∂percolationMeasure L β := by
    split
    next h =>
      refine lintegral_congr fun ω => ?_
      by_cases ht : ω ∈ tupleEvent (pack A B X)
      · rw [indicator_of_mem ht]
        exact tsum_congr fun p => by simp [R,ht,h.1,h.2,ite_mul]
      simp [R,ht]
    next h => simp only [R,h, and_false,ite_false,tsum_zero,lintegral_zero]
  have hr (X : PathT d) : Measurable fun ω => ∑' p, R X ω p := by
    refine Measurable.tsum fun p => ?_
    by_cases h : fits X p ∧ u ∈ X 0 ∧ v ∈ X (Fin.last d)
    · simp only [R,h,and_true]; exact ((mid_meas p w).const_mul _).indicator (Auxiliary574.tupleEvent_meas _)
    simp only [R,h,and_false,ite_false]; exact measurable_const
  simp_rw [he]
  rw [← lintegral_tsum (fun X => (hr X).aemeasurable)]
  refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hw => ?_)
  dsimp only [kernel]
  rw [tsum_comm]
  refine tsum_congr fun p => ?_
  let X (i) := (hw (chainRoot u p.2 i)).toFinset
  have eq (i) : (X i : Set Site) = cluster ω (chainRoot u p.2 i) := Set.Finite.coe_toFinset _
  rw [tsum_eq_single X]
  · simp only [R,tuple_iff,eq,implies_true,ite_true,indicator_apply,ite_and,mul_ite,mul_zero]
  intro Y hY
  exact ite_eq_right fun h => hY (funext fun i => Finset.coe_injective
    (((tuple_iff A B u v ω Y p).mp h).2.2 i |>.trans (eq i).symm))

private theorem tri_row (hβ : (β : ℝ≥0∞) < criticalIntensity L) (w : ℕ → ℝ≥0∞) (A B : Shape) (u v : Site) :
    (∑' F : Shape, if u ∈ F ∧ v ∈ F then
      (∫⁻ ω, (tupleEvent ![F,A,B]).indicator (fun η => w (pivotalDist η u v)) ω ∂percolationMeasure L β)
      else 0) = ∫⁻ ω, if v ∈ cluster ω u ∧ ω ∈ extEvt u A B then w (pivotalDist ω u v) else 0
        ∂percolationMeasure L β := by
  let E (F : Shape) := tupleEvent ![F,A,B] ∩ { _ω : Config | u ∈ F ∧ v ∈ F}
  let f (ω : Config) := w (pivotalDist ω u v)
  have he (F) : (if u ∈ F ∧ v ∈ F then
      (∫⁻ ω, (tupleEvent ![F,A,B]).indicator f ω ∂percolationMeasure L β) else 0) =
      ∫⁻ ω, (E F).indicator f ω ∂percolationMeasure L β := by
    split <;> rename_i h <;> simp [E,h]
  have hm (F) : Measurable ((E F).indicator f) :=
    ((measurable_of_countable w).comp (pivotalDist_measurable u v)).indicator
      ((Auxiliary574.tupleEvent_meas _).inter (MeasurableSet.const _))
  simp_rw [show (fun η => w (pivotalDist η u v)) = f from rfl,he]
  rw [← lintegral_tsum fun F => (hm F).aemeasurable]
  refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hw => ?_)
  let F := (hw u).toFinset
  have eq : (F : Set Site) = cluster ω u := Set.Finite.coe_toFinset _
  have hh {G} (h : ω ∈ E G) : G = F := Finset.coe_injective
    ((Auxiliary652.cluster_at (h.1.1 0) h.2.1).symm.trans eq.symm)
  dsimp only
  rw [tsum_eq_single F (fun G h => indicator_of_notMem (fun he => h (hh he)) _)]
  rw [indicator_apply]
  have hu : u ∈ F := by rw [← Finset.mem_coe,eq]; exact mem_cluster_self _ _
  have iff (C : Shape) (hc : (C : Set Site) ∈ clusters ω) : u ∉ C ↔ C ≠ F :=
    not_congr ⟨fun h => Finset.coe_injective ((Auxiliary652.cluster_at hc h).symm.trans eq.symm),fun h => h.symm ▸ hu⟩
  refine if_congr ⟨fun h => ?_,fun h => ?_⟩ rfl rfl
  · exact ⟨eq ▸ Finset.mem_coe.mpr h.2.2,h.1.1 1,fun _ => (iff A (h.1.1 1)).mpr
      (fun e => (by decide : (1 : Fin 3) ≠ 0) (h.1.2 e)),h.1.1 2,fun _ =>
      (iff B (h.1.1 2)).mpr (fun e => (by decide : (2 : Fin 3) ≠ 0) (h.1.2 e)),
      fun e => (by decide : (2 : Fin 3) ≠ 1) (h.1.2 e)⟩
  · obtain ⟨hv,ha,na,hb,nb,hne⟩ := h
    have haf := (iff A ha).mp (na 0)
    have hbf := (iff B hb).mp (nb 0)
    refine ⟨⟨?_,?_⟩,hu,Finset.mem_coe.mp (eq.symm ▸ hv)⟩
    · intro i; fin_cases i
      · exact ⟨u,eq.symm⟩
      · exact ha
      exact hb
    intro i j; fin_cases i <;> fin_cases j <;> simp [haf,hbf,hne,haf.symm,hbf.symm,hne.symm]

private theorem raw_src (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℕ) (w : ℕ → ℝ≥0∞) (f : Site → ℝ≥0∞) :
    raw L β d w f * ENNReal.ofReal (cycleUnitU L β 3)⁻¹ =
      ENNReal.ofReal (switchingFactor L β ^ d) * src L β (total d w) f := by
  rw [source,← mul_assoc]
  congr 1
  rw [Auxiliary682.triple,tsum_comm (ι := Shape)]
  simp_rw [tsum_comm (ι := Shape) (ι' := Shape) (f := fun F B => tri L β _ f ![F,_,B] * _)]
  simp only [raw,← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => tsum_congr fun B => ?_
  simp only [tri,Matrix.cons_val_zero,Matrix.cons_val_one,show ∀ F : Shape, ![F,A,B] 2 = B from fun _ => rfl,
    links,Finset.mul_sum,Finset.sum_mul]
  have pair (F G : Shape) (g : Site → Site → ℝ≥0∞) :
      ∑ u ∈ F, ∑ v ∈ G, g u v = ∑' u, ∑' v, if u ∈ F ∧ v ∈ G then g u v else 0 := by
    rw [tsum_eq_sum (s := F) (fun u hu => by simp [hu])]
    exact Finset.sum_congr rfl fun u hu => by rw [tsum_eq_sum (s := G) (fun v hv => by simp [hv])]; simp [hu]
  simp_rw [pair]
  rw [tsum_comm,tsum_comm (ι := Shape)]
  refine tsum_congr fun u => ?_
  rw [tsum_comm,tsum_comm (ι := Shape)]
  refine tsum_congr fun v => ?_
  have eq := (row hβ d w A B u v).trans (switched hL hb d w A B u v)
  rw [← tri_row hβ] at eq
  have iteM (p : Prop) [Decidable p] (a b : ℝ≥0∞) : (if p then a*b else 0) = (if p then a else 0)*b := by split <;> simp
  simp only [mul_comm (ENNReal.ofReal (switchingFactor L β ^ d))]
  simp only [iteM,ENNReal.tsum_mul_right]
  rw [eq]; ac_rfl

private abbrev EL := Site × Site
private abbrev edges (p : Lab d) := fun i => (p.1 i,p.2 i)
private theorem labels (f : (Fin d → EL) → ℝ≥0∞) :
    (∑' p, f p) = ∑' p : Lab d, f (edges p) :=
  (Equiv.tsum_eq (⟨edges,fun a => (fun i => (a i).1,fun i => (a i).2),
    fun _ => rfl,fun _ => rfl⟩ : Lab d ≃ (Fin d → EL)) f).symm
open Auxiliary170 (edgeWeight)
private theorem path_edges (L : ℕ) (X : PathT d) (p : Lab d) :
    (∏ i, edgeWeight L (X i.castSucc) (X i.succ) (edges p i)) =
      if fits X p then rate L p else 0 := by
  split
  next h => exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
private theorem inside_one (L : ℕ) (X : PathT d) (ω : Config) :
    inside L (fun _ => 1) X ω = pathWeight L X := by
  rw [Auxiliary574.path_prod]
  simp only [inside,mul_one,← path_edges]
  simp_rw [← Auxiliary682.middle]
  rw [← Auxiliary170.prod_tsum_weights (fun i l => edgeWeight L (X i.castSucc) (X i.succ) l),labels]
private theorem link_prod (L : ℕ) (A B : Shape) (X : PathT d) :
    links L A B X = mergeRate L A (X 0) * mergeRate L (X (Fin.last d)) B * mergeRate L A B := by
  have e (C D : Shape) : mergeRate L C D = ∑ x ∈ D, ENNReal.ofReal (attachWeight L C x) := by
    rw [Auxiliary45.mergeRate_symm,mergeRate,Finset.tsum_subtype' D (fun x =>
      ∑' y : (C : Set Site), ENNReal.ofReal (interaction L (y-x)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.tsum_subtype' C (fun y => ENNReal.ofReal (interaction L (y-x))),attachWeight,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
    exact Finset.sum_congr rfl fun y _ => by rw [← Bridge.interaction_neg L (y-x),neg_sub]
  rw [e A (X 0),Auxiliary45.mergeRate_symm L (X (Fin.last d)) B,e B]
  have hn (x) : 0 ≤ attachWeight L A x := Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _
  simp only [links,weight,Finset.sum_mul,Finset.mul_sum,ENNReal.ofReal_mul (hn _)]
  rw [Finset.sum_comm]

private theorem pack_sum (g : (Fin (d+3) → Shape) → ℝ≥0∞) :
    ∑' D, g D = ∑' A, ∑' B, ∑' X : PathT d, g (pack A B X) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+3) => Shape)).tsum_eq,tsum_prod']
  refine tsum_congr fun A => ?_
  rw [← (Fin.snocEquiv (fun _ : Fin (d+2) => Shape)).tsum_eq,tsum_prod']
  rfl
private theorem plain (L : ℕ) (β : ℝ≥0) (d : ℕ) (f : Site → ℝ≥0∞) :
    raw L β d (fun _ => 1) f = Auxiliary574.anchored L β (0 : Fin (d+3))
      (fun D => cycleWeight L (shapes D) * marks f (D 0) (D 1)) := by
  let e : Equiv.Perm (Fin (d+2) → Shape) := Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
  let F (D : Fin (d+3) → Shape) := percolationMeasure L β (tupleEvent D) *
    (cycleWeight L (shapes D) * marks f (D 0) (D 1)) * rootFactor 0 (D 0)
  have he : ∑' D, F D = ∑' A, ∑' B, ∑' X : PathT d, F (Fin.cons A (e (Fin.snoc X B))) := by
    rw [← (Fin.consEquiv (fun _ : Fin (d+3) => Shape)).tsum_eq,tsum_prod']
    refine tsum_congr fun A => ?_
    rw [← e.tsum_eq,← (Fin.snocEquiv (fun _ : Fin (d+2) => Shape)).tsum_eq,tsum_prod']; rfl
  change _ = ∑' D, F D
  rw [he]
  refine tsum_congr fun A => tsum_congr fun B => tsum_congr fun X => ?_
  let Y : Fin (d+2) → Shape := Fin.snoc X B
  have ht : tupleEvent (Fin.cons A (e Y)) = tupleEvent (pack A B X) := by
    rw [pack,Auxiliary574.tupleEvent_cons,Auxiliary574.tupleEvent_cons]
    have eq : e Y = Y ∘ Fin.revPerm := rfl
    ext ω; simp only [Auxiliary574.extensionEvent,tupleEvent,mem_inter_iff,mem_ofPred_eq,eq,
      Function.comp_apply,Equiv.injective_comp,Fin.revPerm.surjective.range_comp]
    exact and_congr (and_congr ⟨fun h j => by obtain ⟨i,rfl⟩ := Fin.revPerm.surjective j; exact h i,fun h j => h _⟩ Iff.rfl) Iff.rfl
  have hw : pathWeight L (e Y) = pathWeight L X * mergeRate L (X (Fin.last d)) B := by
    trans pathWeight L Y
    · rw [Auxiliary574.path_prod,Auxiliary574.path_prod,← Equiv.prod_comp (Fin.revPerm (n := d+1))
        (fun i => mergeRate L (Y i.castSucc) (Y i.succ))]
      refine Finset.prod_congr rfl fun i _ => ?_
      change mergeRate L (Y i.castSucc.rev) (Y i.succ.rev) = _
      rw [Fin.rev_castSucc,Fin.rev_succ,Auxiliary45.mergeRate_symm]; rfl
    rw [Auxiliary574.path_prod,Fin.prod_univ_castSucc,Auxiliary574.path_prod]; simp [Y,← Fin.castSucc_succ]
  have h1 : inside L (fun _ => 1) X = fun _ => pathWeight L X := funext (inside_one L X)
  change _ = F (Fin.cons A (e Y))
  unfold F
  rw [h1,lintegral_indicator_const (Auxiliary574.tupleEvent_meas _),link_prod,ht,Auxiliary574.cycle_cons,hw]
  simp [e,Y,pack,Fin.snoc_apply_zero]
  rw [Auxiliary45.mergeRate_symm L B A,Auxiliary45.mergeRate_symm L (X 0) A]
  ac_rfl

end
end Auxiliary752
end Z6
