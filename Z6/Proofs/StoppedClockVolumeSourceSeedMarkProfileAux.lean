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
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvatureAux
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvature
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
/-!
# Cutting on both sides of the resolved seed label
The ordered contact and tuple arguments extend the single-gap calculations of
StoppedSpatialClockSourceFiniteCutCurvature and its auxiliary module.
-/
public section
open Filter MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
namespace Z6.Auxiliary684
open Classical Set Auxiliary107 TreeWitnesses Auxiliary752
open Auxiliary574 (Shape tupleEvent rootFactor shapes)
noncomputable section
variable {L d : ℕ} {β : ℝ≥0}
private abbrev lo {t : ℕ} (hd : t+1 < d) : Fin d := ⟨t, by omega⟩
private abbrev hi {t : ℕ} (hd : t+1 < d) : Fin d := ⟨t+1, hd⟩
private theorem gap {t : ℕ} (hd : t+1 < d) {u v : Site} {ω : Config} {q : Lab d}
    (h : ω ∈ opened u v q) (p : (openGraph ω).Walk u v) (hp : p.IsPath) (g : Bond) :
    g ∈ pivotalBonds (cut q ω) (q.2 (lo hd)) (q.1 (hi hd)) ↔ g ∈ pivotalBonds ω u v ∧
      p.edges.idxOf (edge q (lo hd)).val < p.edges.idxOf g.val ∧
      p.edges.idxOf g.val < p.edges.idxOf (edge q (hi hd)).val := by
  let η := cut q ω
  let i := lo hd
  let j := hi hd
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
    let W (x : Site) := (∃ k : Fin (d+1), k.val < t+1 ∧ x ∈ cluster η (X k)) ∨
      x ∈ cluster (Function.update η g false) b
    have idx {x k} (hx : x ∈ cluster η (X k)) (hw : W x) : k.val ≤ t+1 := by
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
          · have hl' : l.val < t+1 := by
              rcases ih with ⟨k,hk,hx⟩ | hx
              · rwa [show l.val = k.val from congrArg Fin.val (ht.index_eq (ht.source_mem l) hx)]
              · have eq : l.castSucc = i.succ := ht.index_eq (ht.source_mem l) (cluster_mono sub b hx)
                have : l = j := Fin.ext (congrArg (Fin.val (n := d+1)) eq)
                subst l; exact (hg.2.2 hx).elim
            by_cases heq : l = i
            · subst l; exact .inr (mem_cluster_self _ _)
            · exact .inl ⟨l.succ,by simp [i,lo,Fin.ext_iff] at heq; simp; omega,mem_cluster_self _ _⟩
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
        have reach (k : Fin (d+1)) (hk : k.val < t+1) (z : Site) (hz : z ∈ cluster η (X k)) :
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
        have go (k : Fin (d+1)) (hk : k.val ≤ t) : X k ∈ cluster (Function.update ω g false) u := by
          induction k using Fin.induction with
          | zero => exact mem_cluster_self _ _
          | succ l ih =>
            have ha := reach l.castSucc (by simp at hk ⊢; omega) _ (ht.source_mem l)
            rw [← cluster_eq_of_mem (ih (by simp at hk ⊢; omega))]
            have ho : Function.update ω g false (edge q l) = true :=
              (Function.update_of_ne (show edge q l ≠ g from fun h => ne l (congrArg Subtype.val h))
                false ω).trans (piv l).1
            exact ha.tail ⟨ht.ne l,by simpa [edge,contact,ht.ne l,X] using ho⟩
        rw [← cluster_eq_of_mem (go i.castSucc le_rfl)]
        exact reach i.castSucc (Nat.lt_succ_self _) _ (ht.source_mem i)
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
private theorem ordered_gap {n : ℕ} {D : Finset ℕ} (hs : D ⊆ Finset.range n) (h : D.card = d)
    {t : ℕ} (hd : t+1 < d) :
    (Auxiliary650.gapSet n D (t+1) : Set ℕ) = Ioo (D.orderEmbOfFin h (lo hd)) (D.orderEmbOfFin h (hi hd)) := by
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
      rw [hx,card] at hh; exact absurd (show t+1 ≤ t from hh) (by omega)
    · have hl := lt_of_le_of_ne he (fun he' => hn (he' ▸ hm (hi hd)))
      have hh := Finset.card_lt_card (show D.filter (· < a (hi hd)) ⊂ D.filter (· < x) from
        Finset.ssubset_iff.mpr ⟨a (hi hd),by simp,by
          intro y hy; simp at hy ⊢; rcases hy with rfl|⟨hy,hy'⟩
          · exact ⟨hm _,hl⟩
          · exact ⟨hy,hy'.trans hl⟩⟩)
      rw [hx,card] at hh; exact lt_irrefl (t+1) hh
  · rintro ⟨hl,hr⟩
    have he (y) (hy : y ∈ D) : y ≤ a (lo hd) ∨ a (hi hd) ≤ y := by
      obtain ⟨k,rfl⟩ := show y ∈ range a by rw [show range a = _ from D.range_orderEmbOfFin h]; exact hy
      simp only [a.le_iff_le,Fin.le_def,lo,hi]; omega
    refine ⟨hr.trans (Finset.mem_range.mp (hs (hm _))),fun hx => (he x hx).elim hl.not_ge hr.not_ge,?_⟩
    rw [show D.filter (· < x) = D.filter (· < a (hi hd)) from Finset.filter_congr
      (fun y hy => ⟨fun h => h.trans hr,fun h => lt_of_le_of_lt ((he y hy).resolve_right h.not_ge) hl⟩)]
    exact card _
private def left (ω : Config) (u v x : Site) :=
  {g ∈ pivotalBonds ω u v | x ∉ cluster (Function.update ω g false) u}.ncard
private theorem piece {u v x : Site} {ω : Config} {q : Lab d}
    (h : ω ∈ opened u v q) (hx : x ∈ cluster ω u) :
    ∃ k : Fin (d+1), (∀ j, x ∈ cluster (cut q ω) (chainRoot u q.2 j) ↔ k = j) ∧
      ∀ i, x ∉ cluster (Function.update ω (edge q i) false) u ↔ i.val < k.val := by
  let η := cut q ω
  let X := chainRoot u q.2
  have ht := chain_iff.mp h.2
  let r : Fin d ↪ Bond := ⟨edge q,ht.contact_injective⟩
  have eq (e) : e ∈ Auxiliary652.selected r ↔ e ∈ contacts q.1 q.2 := Auxiliary652.mem_selected.trans mem_contacts.symm
  have hc : Auxiliary652.Chain r u v η (fun j => cluster η (X j)) :=
    ⟨ht.2,fun i => ⟨_,rfl⟩,mem_cluster_self _ _,by simpa using ht.1 (Fin.last d),
      fun i => ⟨_, ht.source_mem i, _, mem_cluster_self _ (q.2 i),contact_val (ht.ne i)⟩⟩
  obtain ⟨k,_,hk⟩ := hc.bound (Fin.last d) (fun e he ho =>
    (ite_eq_right (mt (eq e).mpr he)).trans ho) (fun i hi => (i.isLt.ne hi).elim) hx
  refine ⟨k,fun j => ⟨ht.index_eq hk,fun e => e ▸ hk⟩,fun i => not_iff_comm.mpr ?_⟩
  rw [not_lt]
  constructor
  · intro hki
    apply hc.prefix (ω := Function.update ω (r i) false) _ k _ hk
    · intro e
      by_cases he : e = r i
      · subst e; simp [η,cut,setBonds,(eq _).mp (Auxiliary652.selected_mem r i)]
      rw [Function.update_of_ne he]; simp only [η,cut,setBonds]; split <;> simp
    intro l hl
    rw [Function.update_of_ne (fun e => (hl.trans_le hki).ne (congrArg Fin.val (r.injective e)))]
    exact h.1 _ (mem_contacts.mpr ⟨l,rfl⟩)
  · intro hxi
    obtain ⟨j,hj,hxj⟩ := ht.cut (ω := ω) rfl i hxi
    rwa [ht.index_eq hk hxj]
private def readGap (p : Lab d) (ω : Config) (t : ℕ) :=
  if h : t+1 < d then pivotalDist ω (p.2 (lo h)) (p.1 (hi h)) else 0
private def num (n : ℕ) (D : Finset ℕ) (t : ℕ) := (Auxiliary650.gapSet n D (t+1)).card
private lemma count_lt {D : Finset ℕ} (h : D.card = d) (m : ℕ) (j : Fin (d+1))
    (hj : ∀ i, D.orderEmbOfFin h i < m ↔ i.val < j.val) : (D.filter (· < m)).card = j.val := by
  rw [← Finset.card_range j.val]; symm
  refine Finset.card_bij (fun i hi => D.orderEmbOfFin h ⟨i,by have := Finset.mem_range.mp hi; omega⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨D.orderEmbOfFin_mem _ _,(hj _).mpr (Finset.mem_range.mp hi)⟩)
    (fun i _ l _ e => congrArg Fin.val ((D.orderEmbOfFin h).injective e)) ?_
  intro x hx
  obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
  obtain ⟨i,rfl⟩ := show x ∈ range (D.orderEmbOfFin h) by rw [D.range_orderEmbOfFin]; exact hx
  exact ⟨i.val,Finset.mem_range.mpr ((hj i).mp hl),rfl⟩
private theorem count {ω : Config} {u v x : Site} (hv : v ∈ cluster ω u) (hx : x ∈ cluster ω u)
    (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) (hw : ∀ f g, (∀ t, t+1 < d → f t = g t) → w f = w g) :
    (∑' q : Lab d, (opened u v q).indicator (fun ξ =>
      if x ∈ cluster (cut q ξ) (chainRoot u q.2 k) then w (readGap q (cut q ξ)) else 0) ω) =
      ∑ D ∈ (Finset.range (pivotalDist ω u v)).powersetCard d,
        if (D.filter (· < left ω u v x)).card = k.val then w (num (pivotalDist ω u v) D) else 0 := by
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
  let full : Fin n ↪ Bond := ⟨fun i => (E i).val,Subtype.val_injective.comp E.injective⟩
  obtain ⟨q₀,h₀,e₀⟩ := realize (show Auxiliary652.Ordered full u v ω from
    ⟨hv,fun i => (E i).property,p,hp,fun i j h => (hE i j).mpr h⟩)
  obtain ⟨m,_,hm⟩ := piece h₀ hx
  have hleft : left ω u v x = m.val := by
    have hset : {g ∈ pivotalBonds ω u v | x ∉ cluster (Function.update ω g false) u} =
        full '' {i | i.val < m.val} := by
      ext g; constructor
      · rintro ⟨hg,hn⟩
        obtain ⟨i,hi⟩ := E.surjective ⟨g,hg⟩
        have eq : full i = g := congrArg Subtype.val hi
        exact ⟨i,(hm i).mp (by rw [e₀,eq]; exact hn),eq⟩
      rintro ⟨i,hi,rfl⟩
      exact ⟨(E i).property,by rw [← e₀]; exact (hm i).mpr hi⟩
    rw [left,hset,ncard_image_of_injective _ full.injective]
    have he : Fin.val '' {i : Fin n | i.val < m.val} = ↑(Finset.range m.val) :=
      Set.ext fun y => ⟨fun ⟨i,hi,e⟩ => e ▸ Finset.mem_range.mpr hi,fun h =>
        ⟨⟨y,by simp at h; omega⟩,Finset.mem_range.mp h,rfl⟩⟩
    rw [← ncard_image_of_injective _ Fin.val_injective,he,ncard_coe_finset,Finset.card_range]
  trans ∑' q : S, if x ∈ cluster (cut q.val ω) (chainRoot u q.val.2 k) then w (readGap q.val (cut q.val ω)) else 0
  · exact (tsum_subtype S (fun q => if x ∈ cluster (cut q ω) (chainRoot u q.2 k) then w (readGap q (cut q ω)) else 0)).symm
  rw [← (Equiv.ofBijective f bij).tsum_eq,tsum_fintype,hleft]
  conv_rhs => rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun D _ => ?_
  obtain ⟨j,hj,hj'⟩ := piece (hq D) hx
  have hjm (i) : (a D i < m.val) ↔ i.val < j.val := by
    rw [← hj',he]
    have h := (hm (b D i)).symm; rw [e₀] at h; exact h
  have eq := count_lt (sub D).2 m.val j hjm
  refine if_congr ((hj k).trans (by rw [eq,Fin.ext_iff])) (hw (readGap (q D) (cut (q D) ω)) _ ?_) rfl
  intro t hd
  rw [readGap,dite_eq_left hd,num]
  let l := b D (lo hd)
  let k := b D (hi hd)
  have eq : pivotalBonds (cut (q D) ω) ((q D).2 (lo hd)) ((q D).1 (hi hd)) =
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
  have hv' : Fin.val '' Ioo l k = (Auxiliary650.gapSet n D.val (t+1) : Set ℕ) := by
    rw [ordered_gap (sub D).1 (sub D).2 hd]
    exact Set.ext fun x => ⟨fun ⟨i,hi,h⟩ => h ▸ (show i.val ∈ Ioo l.val k.val from hi),
      fun hx => ⟨⟨x,lt_trans hx.2 k.isLt⟩,hx,rfl⟩⟩
  rw [pivotalDist,eq,ncard_image_of_injective _ (show Function.Injective (fun i => (E i).val) from Subtype.val_injective.comp E.injective),
    ← ncard_image_of_injective _ Fin.val_injective,hv',ncard_coe_finset]
private def part (i t : ℕ) (f : ℕ → ℝ≥0∞) (a : ℕ) :=
  ∑ D ∈ (Finset.range a).powersetCard i, f (num a D t)
private def two (i t : ℕ) (f g : ℕ → ℝ≥0∞) (N : ℕ → ℕ) := f (N 1) * g (N (i+t))
private lemma split_sum (a b i j t : ℕ) {f g : ℕ → ℝ≥0∞} (hf : 2 < i ∨ f = 1) (hg : t+1 < j ∨ g = 1) :
    (∑ D ∈ (Finset.range (a+b)).powersetCard (i+j),
      if (D.filter (· < a)).card = i then two i t f g (num (a+b) D) else 0) =
    part i 1 f a * part j t g b := by
  let join (P : Finset ℕ × Finset ℕ) := P.1 ∪ P.2.image (a + ·)
  let splitD (D : Finset ℕ) := (D.filter (· < a),(D.filter (¬ · < a)).image (· - a))
  have key (A B : Finset ℕ) (ha : ∀ x ∈ A, x < a) :
      Disjoint A (B.image (a + ·)) ∧ splitD (join (A,B)) = (A,B) := by
    have h : Disjoint A (B.image (a + ·)) := Finset.disjoint_left.mpr fun x hx h => by
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h; have := ha _ hx; omega
    refine ⟨h,?_⟩
    have he : A.filter (¬ · < a) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx => not_not.mpr (ha _ hx)
    dsimp only [splitD,join]
    rw [Finset.filter_union,Finset.filter_union,Finset.filter_image,Finset.filter_image,
      Finset.filter_true_of_mem ha,he]; simp [Finset.image_image,Function.comp_def]
  rw [← Finset.sum_filter,part,part,Finset.sum_mul_sum,← Finset.sum_product' ]
  symm
  refine Finset.sum_bij' (fun P _ => join P) (fun D _ => splitD D) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,B⟩ h
    simp only [Finset.mem_product,Finset.mem_powersetCard] at h
    obtain ⟨⟨ha,eq⟩,hb,eq'⟩ := h
    obtain ⟨hd,hs⟩ := key A B (fun x hx => Finset.mem_range.mp (ha hx))
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,
      (congrArg (fun P => P.1.card) hs).trans eq⟩
    · intro x hx; apply Finset.mem_range.mpr
      rcases Finset.mem_union.mp hx with hx|hx
      · exact (Finset.mem_range.mp (ha hx)).trans_le (by omega)
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact Nat.add_lt_add_left (Finset.mem_range.mp (hb hy)) _
    dsimp only [join]; rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (add_right_injective a),eq,eq']
  · intro D h
    obtain ⟨h,he⟩ := Finset.mem_filter.mp h
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp h
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2,he⟩, Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have := Finset.mem_range.mp (hs (Finset.mem_filter.mp hy).1); apply Finset.mem_range.mpr
      have := (Finset.mem_filter.mp hy).2; omega
    have hsum := Finset.card_filter_add_card_filter_not (s := D) (fun x => x < a)
    dsimp only [splitD]; rw [Finset.card_image_of_injOn]; omega
    intro x hx y hy; simp at hx hy ⊢; omega
  · rintro ⟨A,B⟩ h
    exact (key A B (fun x hx => Finset.mem_range.mp
      ((Finset.mem_powersetCard.mp (Finset.mem_product.mp h).1).1 hx))).2
  · intro D _
    unfold join splitD; dsimp only
    rw [Finset.image_image,Finset.image_congr (g := id) (by
      intro x hx; exact Nat.add_sub_of_le (le_of_not_gt (Finset.mem_filter.mp hx).2)),Finset.image_id,
      Finset.filter_union_filter_not_eq]
  rintro ⟨A,B⟩ h
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ha
  subst i; dsimp only at hf hs ⊢
  have lt (x) (hx : x ∈ A) := Finset.mem_range.mp (hs hx)
  let D := join (A,B)
  have before (x : ℕ) (hx : x < a) : D.filter (· < x) = A.filter (· < x) := by
    ext y; simp [D,join]; grind
  have after (x : ℕ) : (D.filter (· < a+x)).card = A.card + (B.filter (· < x)).card := by
    have h := (key A (B.filter (· < x)) lt).1
    simp only [D,join,Finset.filter_union,Finset.filter_image,Nat.add_lt_add_iff_left,
      Finset.filter_true_of_mem (show ∀ y ∈ A, y < a+x from fun y hy => (lt y hy).trans_le (by omega))]
    rw [Finset.card_union_of_disjoint h,Finset.card_image_of_injective _ (add_right_injective a)]
  change f (num a A 1) * g (num b B t) = f (num (a+b) D 1) * g (num (a+b) D (A.card+t))
  congr 1
  · rcases hf with hf|rfl
    · apply congrArg f; unfold num; congr 1; ext x
      by_cases hx : x < a
      · simp only [Auxiliary650.gapSet,Finset.mem_filter,Finset.mem_range,before x hx]; simp [D,join]; grind
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hx)
      simp only [Auxiliary650.gapSet,Finset.mem_filter,Finset.mem_range,after]; omega
    rfl
  rcases hg with hg|rfl
  · have eq : Auxiliary650.gapSet (a+b) D (A.card+t+1) = (Auxiliary650.gapSet b B (t+1)).image (a + ·) := by
      ext x
      by_cases hx : x < a
      · have := Finset.card_filter_le A (· < x)
        simp only [Auxiliary650.gapSet,Finset.mem_filter,Finset.mem_image,before x hx]; grind
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hx)
      have hy : a+y ∉ A := fun h => (lt _ h).not_ge (by omega)
      simp only [Auxiliary650.gapSet,Finset.mem_filter,Finset.mem_range,after]
      simp [D,join,hy,add_assoc]
    unfold num; rw [eq,Finset.card_image_of_injective _ (add_right_injective a)]
  rfl
open Auxiliary682 (weight)
private def loadAt (u v : Site) (w : ℕ → ℕ → ℝ≥0∞) (ω : Config) :=
  ∑' x : cluster ω u, w (left ω u v x) (pivotalDist ω u v - left ω u v x)
private def src2 (L : ℕ) (β : ℝ≥0) (w : ℕ → ℕ → ℝ≥0∞) :=
  ∑' A, ∑' B, ∑' u, ∑' v, (∫⁻ ω, if v ∈ cluster ω u ∧ ω ∈ extEvt u A B then loadAt u v w ω else 0
    ∂percolationMeasure L β) * weight L A B u v * A.card * B.card * rootFactor 0 A
private def obs (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) (u : Site) (p : Lab d) (ω : Config) :=
  w (readGap p ω) * ((cluster ω (chainRoot u p.2 k)).encard : ℝ≥0∞)
private lemma obs_meas (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) (hw : Measurable w) (u : Site) (p : Lab d) :
    Measurable (obs k w u p) := by
  refine (hw.comp (show Measurable (readGap p) from Measurable.of_eval fun i => ?_)).mul ?_
  · unfold readGap; split
    · exact pivotalDist_measurable _ _
    exact measurable_const
  exact Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster _)
private def kernel2 (L : ℕ) (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) (A B : Shape) (u v : Site) (ω : Config) :=
  ∑' p : Lab d, rate L p * (closed u v p).indicator
    ((outside (chainRoot u p.2) A B).indicator (obs k w u p)) ω
private abbrev midIdx (i j : ℕ) : Fin (i+j+1) := ⟨i,by omega⟩
private lemma switched2 (hL : 1 ≤ L) (hβ : 0 < β) (i j t : ℕ)
    {f g : ℕ → ℝ≥0∞} (hf : 2 < i ∨ f = 1) (hg : t+1 < j ∨ g = 1) (A B : Shape) (u v : Site) :
    (∫⁻ ω, kernel2 L (midIdx i j) (two i t f g) A B u v ω ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ (i+j)) *
      ∫⁻ ω, if v ∈ cluster ω u ∧ ω ∈ extEvt u A B then
        loadAt u v (fun a b => part i 1 f a * part j t g b) ω else 0 ∂percolationMeasure L β := by
  let k := midIdx i j
  let w := two i t f g
  have hw : Measurable w := ((measurable_of_countable f).comp (measurable_pi_apply _)).mul
    ((measurable_of_countable g).comp (measurable_pi_apply _))
  let F (p : Lab (i+j)) := (outside (chainRoot u p.2) A B).indicator (obs k w u p)
  have hm (p) : Measurable (F p) := (obs_meas k w hw u p).indicator (out_meas _ A B)
  unfold kernel2
  rw [lintegral_tsum fun p => (((hm p).indicator (measurable_chainEvent _ _ _ _ _)).const_mul
    (rate L p)).aemeasurable]
  simp_rw [switch_one hL hβ _ u v _ (hm _),ENNReal.tsum_mul_left]
  have hm' (p : Lab (i+j)) : Measurable ((opened u v p).indicator (fun ξ => F p (cut p ξ))) :=
    ((hm p).comp (Auxiliary678.meas_set _ false)).indicator (measurable_openChainEvent _ _ _ _ _)
  rw [← lintegral_tsum (fun p => (hm' p).aemeasurable)]
  refine congrArg (_ * ·) (lintegral_congr fun ω => ?_)
  split
  next h =>
    trans ∑' p : Lab (i+j), ∑' x : cluster ω u, (opened u v p).indicator (fun ξ =>
      if x.val ∈ cluster (cut p ξ) (chainRoot u p.2 k) then w (readGap p (cut p ξ)) else 0) ω
    · refine tsum_congr fun p => ?_
      by_cases hp : ω ∈ opened u v p
      · have sub : cluster (cut p ω) (chainRoot u p.2 k) ⊆ cluster ω u := by
          have ht := chain_iff.mp hp.2
          have hl : cut p ω ≤ ω := fun e => by simp only [cut,setBonds]; split <;> simp
          have hh := ht.prefix (ω := ω) hl k (fun l _ => hp.1 _ (mem_contacts.mpr ⟨l,rfl⟩))
          rw [← cluster_eq_of_mem (ht.1 k),← cluster_eq_of_mem hh]; exact cluster_mono hl _
        simp only [indicator_of_mem hp,F,indicator_of_mem ((out_eq hp A B).mpr h.2),obs,
          ← ENNReal.tsum_set_one,← ENNReal.tsum_mul_left,mul_one]
        rw [tsum_subtype _ (fun _ => w _),tsum_subtype _ (fun x => if x ∈ cluster (cut p ω)
          (chainRoot u p.2 k) then w (readGap p (cut p ω)) else 0)]
        refine tsum_congr fun x => ?_
        simp only [indicator_apply]; split_ifs <;> first | rfl | solve | tauto
      simp [hp]
    rw [tsum_comm]
    refine tsum_congr fun x => ?_
    have ha : left ω u v x ≤ pivotalDist ω u v :=
      ncard_le_ncard (fun _ h => h.1) (pivotalBonds_finite h.1)
    rw [count h.1 x.property k w (by
      intro a b he; unfold w two; congr 1
      · rcases hf with hf|rfl; rw [he 1 (by omega)]; rfl
      rcases hg with hg|rfl; rw [he (i+t) (by omega)]; rfl)]
    simpa only [Nat.add_sub_of_le ha] using split_sum (left ω u v x) (pivotalDist ω u v - left ω u v x) i j t hf hg
  next h =>
    rw [← tsum_zero (α := ℝ≥0∞) (β := Lab (i+j))]
    refine tsum_congr fun p => ?_
    by_cases hp : ω ∈ opened u v p
    · rw [indicator_of_mem hp]
      exact indicator_of_notMem (fun he => h ⟨((chain_iff.mp hp.2).pivotal rfl hp.1).1,
        (out_eq hp A B).mp he⟩) _
    exact indicator_of_notMem hp _
private lemma gap_meas (p : Lab d) : Measurable (readGap p) := by
  refine Measurable.of_eval fun i => ?_
  unfold readGap; split
  · exact pivotalDist_measurable _ _
  exact measurable_const
private def inner2 (L : ℕ) (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) (X : PathT d) (ω : Config) :=
  ∑' p : Lab d, (if fits X p then rate L p else 0) * (w (readGap p ω) * (X k).card)
private def raw2 (L : ℕ) (β : ℝ≥0) (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) :=
  ∑' A, ∑' B, ∑' X : PathT d, (∫⁻ ω, (tupleEvent (pack A B X)).indicator
    (inner2 L k w X) ω ∂percolationMeasure L β) * links L A B X * A.card * B.card * rootFactor 0 A
private theorem row2 (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) (hm : Measurable w) (A B : Shape) (u v : Site) :
    (∑' X : PathT d, if u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      (∫⁻ ω, (tupleEvent (pack A B X)).indicator (inner2 L k w X) ω ∂percolationMeasure L β) else 0) =
    ∫⁻ ω, kernel2 L k w A B u v ω ∂percolationMeasure L β := by
  let R (X : PathT d) (ω : Config) (p : Lab d) :=
    if ω ∈ tupleEvent (pack A B X) ∧ fits X p ∧ u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      rate L p * (w (readGap p ω) * (X k).card) else 0
  have he (X : PathT d) : (if u ∈ X 0 ∧ v ∈ X (Fin.last d) then
      (∫⁻ ω, (tupleEvent (pack A B X)).indicator (inner2 L k w X) ω ∂percolationMeasure L β) else 0) =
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
    · simp only [R,h,and_true]; exact (((hm.comp (gap_meas p)).mul_const _).const_mul _).indicator (Auxiliary574.tupleEvent_meas _)
    simp only [R,h,and_false,ite_false]; exact measurable_const
  simp_rw [he]
  rw [← lintegral_tsum (fun X => (hr X).aemeasurable)]
  refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hw => ?_)
  dsimp only [kernel2]
  rw [tsum_comm]
  refine tsum_congr fun p => ?_
  let X (i) := (hw (chainRoot u p.2 i)).toFinset
  have eq (i) : (X i : Set Site) = cluster ω (chainRoot u p.2 i) := Set.Finite.coe_toFinset _
  rw [tsum_eq_single X]
  · have he := congrArg Set.encard (eq k).symm
    rw [encard_coe_eq_coe_finsetCard] at he
    simp only [R,tuple_iff,eq,implies_true,ite_true,indicator_apply,ite_and,mul_ite,mul_zero,obs,he,ENat.toENNReal_coe]
  intro Y hY
  exact ite_eq_right fun h => hY (funext fun i => Finset.coe_injective
    (((tuple_iff A B u v ω Y p).mp h).2.2 i |>.trans (eq i).symm))
private lemma pair (F G : Shape) (g : Site → Site → ℝ≥0∞) :
    ∑ u ∈ F, ∑ v ∈ G, g u v = ∑' u, ∑' v, if u ∈ F ∧ v ∈ G then g u v else 0 := by
  rw [tsum_eq_sum (s := F) (fun u hu => by simp [hu])]
  exact Finset.sum_congr rfl fun u hu => by rw [tsum_eq_sum (s := G) (fun v hv => by simp [hv])]; simp [hu]
private lemma iteM (p : Prop) [Decidable p] (a b : ℝ≥0∞) : (if p then a*b else 0) = (if p then a else 0)*b := by split <;> simp
private lemma rawSwitch (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (i j t : ℕ) {f g : ℕ → ℝ≥0∞} (hf : 2 < i ∨ f = 1) (hg : t+1 < j ∨ g = 1) :
    raw2 L β (midIdx i j) (two i t f g) = ENNReal.ofReal (switchingFactor L β ^ (i+j)) *
      src2 L β (fun a b => part i 1 f a * part j t g b) := by
  have hm : Measurable (two i t f g) := ((measurable_of_countable f).comp (measurable_pi_apply _)).mul
    ((measurable_of_countable g).comp (measurable_pi_apply _))
  simp only [raw2,src2,← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => tsum_congr fun B => ?_
  simp only [links,Finset.mul_sum,Finset.sum_mul]
  simp_rw [pair]
  rw [tsum_comm]; refine tsum_congr fun u => ?_
  rw [tsum_comm]; refine tsum_congr fun v => ?_
  simp only [iteM,ENNReal.tsum_mul_right]
  rw [row2 hβ _ _ hm,switched2 hL hb i j t hf hg]; simp only [mul_assoc]
open Auxiliary170 (edgeWeight)
private def labGap (d : ℕ) (η : Fin (d+3) → Config) (ℓ : Fin (d+3) → EL) (t : ℕ) :=
  if h : t+1 < d then pivotalDist (η (hi h).castSucc.castSucc.succ)
    (ℓ (lo h).castSucc.castSucc.succ).2 (ℓ (hi h).castSucc.castSucc.succ).1 else 0
private def vec (k : Fin (d+1)) := markVector [(0 : Fin (d+3)),k.castSucc.succ,Fin.last (d+2)]
private lemma prod {r : ℕ} (a : Fin r → ℝ≥0∞) (l : List (Fin r)) :
    ∏ j, a j ^ markVector l j = (l.map a).prod := by
  rw [Finset.prod_list_map_count]
  refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  rw [markVector, List.count_eq_zero.mpr (by simpa using hj), pow_zero]
private lemma cutEdges2 (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) (A B : Shape) (X : PathT d) (ω : Bond → Bool) :
    (∑' ℓ, E L (pack A B X) ℓ * (w (labGap d (fun _ => ω) ℓ) * (X k).card)) =
      inner2 L k w X ω * links L A B X := by
  rw [link_prod,Auxiliary45.mergeRate_symm L A B,← Auxiliary682.middle,← Auxiliary682.middle,← Auxiliary682.middle,
    ← (Fin.consEquiv (fun _ : Fin (d+3) => EL)).tsum_eq,tsum_prod']
  simp only [← mul_assoc,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  conv_rhs => enter [1,y]; rw [tsum_comm]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [← (Fin.snocEquiv (fun _ : Fin (d+2) => EL)).tsum_eq,tsum_prod']
  refine tsum_congr fun y => ?_
  rw [← (Fin.snocEquiv (fun _ : Fin (d+1) => EL)).tsum_eq,tsum_prod']
  refine tsum_congr fun z => ?_
  rw [labels]
  simp only [inner2,← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [Fin.consEquiv_apply,Fin.snocEquiv_apply,factor]
  have h (i : Fin d) : (Fin.cons x (Fin.snoc (Fin.snoc (edges p) z) y) : Fin (d+3) → EL) i.castSucc.castSucc.succ = edges p i := by simp only [Fin.cons_succ,Fin.snoc_castSucc]
  have he : labGap d (fun _ => ω) (Fin.cons x (Fin.snoc (Fin.snoc (edges p) z) y)) = readGap p ω := by
    funext t; unfold labGap readGap; split
    · rw [h,h]
    rfl
  rw [he]; ac_rfl
private def mass2 (L : ℕ) (β : ℝ≥0) (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) :=
  exposureSum L β (graph (d+3)) 0 (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧
    Function.Injective A) (fun ω _ _ => ω none) (vec k) (fun η _ ℓ _ => w (labGap d η ℓ))
private lemma exposed2 (k : Fin (d+1)) (w : (ℕ → ℕ) → ℝ≥0∞) (hw : Measurable w) :
    mass2 L β k w = raw2 L β k w := by
  let term (A B : Shape) (X : PathT d) (ω : Config) :=
    (tupleEvent (pack A B X)).indicator (inner2 L k w X) ω *
      links L A B X * A.card * B.card * rootFactor 0 A
  have hi (X : PathT d) : Measurable (inner2 L k w X) :=
    Measurable.tsum fun p => ((hw.comp (gap_meas p)).mul_const _).const_mul _
  have hm (A B X) : Measurable (term A B X) :=
    (((((hi X).indicator (Auxiliary574.tupleEvent_meas _)).mul_const _).mul_const _).mul_const _).mul_const _
  let g (ω) := ∑' A, ∑' B, ∑' X, term A B X ω
  have hg : Measurable g := Measurable.tsum fun A => Measurable.tsum fun B => Measurable.tsum (hm A B)
  trans ∫⁻ ω : Option (Fin (d+3)) → Bond → Bool, g (ω none) ∂Measure.pi fun _ => percolationMeasure L β
  · unfold mass2 exposureSum
    refine lintegral_congr fun ω => ?_
    rw [pack_sum]
    refine tsum_congr fun A => tsum_congr fun B => tsum_congr fun X => ?_
    have hw' : labelledWeight L (graph (d+3)) (vec k) (fun η _ ℓ _ => w (labGap d η ℓ))
        (fun _ => ω none) (pack A B X) =
        (inner2 L k w X (ω none) * links L A B X) * A.card * B.card := by
      rw [← cutEdges2]
      unfold labelledWeight
      simp only [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
      erw [Auxiliary170.count_vertices (vec k) (pack A B X)]
      simp only [vec,prod,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        pack,Fin.cons_zero,← Fin.succ_last (d+1),Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last,← ENNReal.tsum_mul_right]
      refine tsum_congr fun ℓ => ?_
      unfold E edgeWeight graph; ac_rfl
    rw [hw']
    simp only [term,tupleEvent,mem_ofPred_eq,rootFactor,indicator_apply,Finset.mem_coe,pack,
      Fin.cons_zero,div_eq_mul_inv,ite_and]
    split_ifs <;> simp
  rw [(measurePreserving_eval (fun _ : Option (Fin (d+3)) => percolationMeasure L β) none).lintegral_comp hg]
  unfold g raw2
  rw [lintegral_tsum fun A => (Measurable.tsum fun B => Measurable.tsum (hm A B)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_tsum fun B => (Measurable.tsum (hm A B)).aemeasurable]
  refine tsum_congr fun B => ?_
  rw [lintegral_tsum fun X => (hm A B X).aemeasurable]
  refine tsum_congr fun X => ?_
  have h := (hi X).indicator (Auxiliary574.tupleEvent_meas (pack A B X))
  unfold term
  rw [lintegral_mul_const _ (((h.mul_const _).mul_const _).mul_const _),lintegral_mul_const _ ((h.mul_const _).mul_const _),lintegral_mul_const _ (h.mul_const _),
    lintegral_mul_const _ h]
private theorem plain2 (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Fin (d+1)) :
    mass2 L β k 1 = cycleSum L β (d+3) (vec k) := by
  rw [exposed2 k 1 (by exact measurable_const),Auxiliary711.expand hβ,Auxiliary574.anchored,pack_sum]
  refine tsum_congr fun A => tsum_congr fun B => tsum_congr fun X => ?_
  have he (ω : Config) : inner2 L k 1 X ω * links L A B X =
      cycleWeight L (shapes (pack A B X)) * (X k).card := by
    rw [← cutEdges2]
    simp only [Pi.one_apply,one_mul,ENNReal.tsum_mul_right,E,
      Auxiliary170.prod_tsum_weights (fun i => edgeWeight L (pack A B X i) (pack A B X (finRotate _ i))),Auxiliary682.middle]
    rfl
  rw [← lintegral_mul_const _ ((show Measurable (inner2 L k 1 X) from Measurable.tsum
    fun _ => by simp only [Pi.one_apply]; exact measurable_const).indicator (Auxiliary574.tupleEvent_meas _))]
  have ho (ω : Config) : (tupleEvent (pack A B X)).indicator (inner2 L k 1 X) ω * links L A B X =
      (tupleEvent (pack A B X)).indicator (fun _ => cycleWeight L (shapes (pack A B X)) * (X k).card) ω := by
    simp only [indicator_apply,ite_mul,zero_mul,he]
  simp only [ho,lintegral_indicator (Auxiliary574.tupleEvent_meas _),setLIntegral_const,vec,prod,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,pack,Fin.cons_zero,← Fin.succ_last (d+1),Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last]
  ac_rfl
private theorem reroot2 (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (f : Site → ℝ≥0∞) :
    (∑' D, tri L β w f D * (D 0).card * rootFactor 0 (D 0)) = ∑' D, tri L β w f D * (D 0).card * rootFactor 0 (D 1) := by
  let t (x y : Site) := ∑' D, tri L β w f D * (D 0).card * rootFactor x (D 0) * rootFactor y (D 1)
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
      tri L β w f D * (D 0).card * (∑' x, rootFactor x (D i)) = tri L β w f D * (D 0).card := by
    by_cases h : (tupleEvent D).Nonempty
    · obtain ⟨ω,hω⟩ := h
      obtain ⟨x,hx⟩ := hω.1 i
      rw [Auxiliary574.tsum_rootFactor _ ⟨x,Finset.mem_coe.mp (hx.symm ▸ mem_cluster_self ω x)⟩,mul_one]
    simp [tri,Set.not_nonempty_iff_eq_empty.mp h]
  have ho : (∑' y, t 0 y) = ∑' D, tri L β w f D * (D 0).card * rootFactor 0 (D 0) := by
    unfold t; rw [tsum_comm]
    exact tsum_congr fun D => by rw [ENNReal.tsum_mul_left,mul_right_comm,one]
  have hi : (∑' x, t x 0) = ∑' D, tri L β w f D * (D 0).card * rootFactor 0 (D 1) := by
    unfold t; rw [tsum_comm]
    exact tsum_congr fun D => by rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,one]
  rw [← ho,← hi,← (Equiv.neg Site).tsum_eq (fun x => t x 0)]
  exact tsum_congr fun y => by simpa using (ht 0 y (-y)).symm
private theorem tri_row2 (hβ : (β : ℝ≥0∞) < criticalIntensity L) (w : ℕ → ℝ≥0∞) (A B : Shape) (u v : Site) :
    (∑' F : Shape, if u ∈ F ∧ v ∈ F then
      (∫⁻ ω, (tupleEvent ![F,A,B]).indicator (fun η => w (pivotalDist η u v) * F.card) ω ∂percolationMeasure L β)
      else 0) = ∫⁻ ω, if v ∈ cluster ω u ∧ ω ∈ extEvt u A B then loadAt u v (fun a b => w (a+b)) ω else 0
        ∂percolationMeasure L β := by
  let E (F : Shape) := tupleEvent ![F,A,B] ∩ { _ω : Config | u ∈ F ∧ v ∈ F}
  let f (F : Shape) (ω : Config) := w (pivotalDist ω u v) * F.card
  have he (F) : (if u ∈ F ∧ v ∈ F then
      (∫⁻ ω, (tupleEvent ![F,A,B]).indicator (f F) ω ∂percolationMeasure L β) else 0) =
      ∫⁻ ω, (E F).indicator (f F) ω ∂percolationMeasure L β := by
    split <;> rename_i h <;> simp [E,h]
  have hm (F) : Measurable ((E F).indicator (f F)) :=
    ((measurable_of_countable w).comp (pivotalDist_measurable u v) |>.mul_const _).indicator
      ((Auxiliary574.tupleEvent_meas _).inter (MeasurableSet.const _))
  simp_rw [show ∀ F : Shape, (fun η => w (pivotalDist η u v) * F.card) = f F from fun _ => rfl,he]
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
  refine if_ctx_congr ⟨fun h => ?_,fun h => ?_⟩ (fun h => ?_) (fun _ => rfl)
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
  · have hv : v ∈ cluster ω u := h.1
    have hh (x : cluster ω u) : left ω u v x ≤ pivotalDist ω u v := ncard_le_ncard (fun _ h => h.1) (pivotalBonds_finite hv)
    simp only [loadAt,Nat.add_sub_of_le (hh _),f]
    conv_rhs => enter [1,x]; rw [← mul_one (w _)]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_set_one,← eq,encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe]

private lemma triangle (hβ : (β : ℝ≥0∞) < criticalIntensity L) (w : ℕ → ℝ≥0∞) :
    Auxiliary682.raw L β Auxiliary682.seedMarks w = src2 L β (fun a b => w (a+b)) := by
  let F (D : Fin 3 → Shape) (ω : Config) := ∑ u ∈ D 0, ∑ v ∈ D 0, (tupleEvent D).indicator
    (fun η => w (pivotalDist η u v)) ω * (weight L (D 1) (D 2) u v * marks 1 (D 1) (D 2)) *
      (D 0).card * rootFactor 0 (D 0)
  have hm (D : Fin 3 → Shape) (u v) := ((measurable_of_countable w).comp
    (pivotalDist_measurable u v)).indicator (Auxiliary574.tupleEvent_meas D)
  have hf D : Measurable (F D) := Finset.measurable_fun_sum _ fun u _ => Finset.measurable_fun_sum _
    fun v _ => (((hm D u v).mul_const _).mul_const _).mul_const _
  trans ∑' D, tri L β w 1 D * (D 0).card * rootFactor 0 (D 0)
  · trans ∫⁻ ω, ∑' D, F D ω ∂percolationMeasure L β
    · rw [← (measurePreserving_eval (fun _ : Option (Fin 3) => percolationMeasure L β) none).lintegral_comp
        (Measurable.tsum hf)]
      unfold Auxiliary682.raw exposureSum
      refine lintegral_congr fun ω => tsum_congr fun D => ?_
      obtain ⟨U,A,B,he⟩ : ∃ U A B, D = ![U,A,B] :=
        ⟨D 0,D 1,D 2,by funext i; fin_cases i <;> rfl⟩
      subst D; rw [Auxiliary682.labelled]
      simp only [F,rootFactor,indicator_apply,Finset.mem_coe,tupleEvent,mem_ofPred_eq,ite_and]
      split_ifs <;> simp [Auxiliary682.marks,Auxiliary682.seedMarks,marks,div_eq_mul_inv,Finset.mul_sum,
        mul_assoc,mul_comm,mul_left_comm]
    rw [lintegral_tsum (fun D => (hf D).aemeasurable)]
    refine tsum_congr fun D => ?_
    simp only [tri,F,Finset.sum_mul]
    erw [lintegral_finsetSum _ (fun u _ => Finset.measurable_fun_sum _ fun v _ =>
      (((hm D u v).mul_const _).mul_const _).mul_const _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    erw [lintegral_finsetSum _ (fun v _ => (((hm D u v).mul_const _).mul_const _).mul_const _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    erw [lintegral_mul_const _ (((hm D u v).mul_const _).mul_const _),lintegral_mul_const _ ((hm D u v).mul_const _),
      lintegral_mul_const _ (hm D u v)]; rfl
  rw [reroot2,Auxiliary682.triple,tsum_comm (ι := Shape)]
  simp_rw [tsum_comm (ι := Shape) (ι' := Shape) (f := fun U B => tri L β _ _ ![U,_,B] * _ * _)]
  refine tsum_congr fun A => tsum_congr fun B => ?_
  simp only [tri,Matrix.cons_val_zero,Matrix.cons_val_one,show ∀ U : Shape, ![U,A,B] 2 = B from fun _ => rfl,Finset.sum_mul]
  simp_rw [pair]; rw [tsum_comm]; refine tsum_congr fun u => ?_
  rw [tsum_comm]; refine tsum_congr fun v => ?_
  rw [← tri_row2 hβ w]
  simp only [← ENNReal.tsum_mul_right]
  refine tsum_congr fun U => ?_
  split
  · rw [lintegral_indicator (Auxiliary574.tupleEvent_meas _),lintegral_indicator (Auxiliary574.tupleEvent_meas _)]
    erw [lintegral_mul_const _ ((measurable_of_countable w).comp (pivotalDist_measurable u v))]
    simp [marks,mul_assoc,mul_comm,mul_left_comm]
  simp
end
end Z6.Auxiliary684
