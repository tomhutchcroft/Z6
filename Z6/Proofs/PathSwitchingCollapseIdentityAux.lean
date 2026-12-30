module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoStageClusterExplorationTranscript
public import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.LastVisitPairDeletionBoundAux

/-!
# Switching the contacts of a finite path
For fixed union and endpoints resolve each contact as a bond. After switching, the set of chosen
bonds determines the ordered tuple and its contacts.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary556
noncomputable section

open Auxiliary107

abbrev Site := Fin 6 → ℤ
abbrev Shape := Finset Site
abbrev Tuple (n : ℕ) := Fin n → Shape
abbrev Ω := Bond → Bool

variable {L n d : ℕ} {β : ℝ≥0}

def valid (A : Tuple n) : Set Ω :=
  {ω | Function.Injective A ∧ (∀ j, (A j : Set Site) ∈ clusters ω)}

theorem valid_meas (A : Tuple n) : MeasurableSet (valid A) := by
  have h (B : Shape) :
      {ω : Ω | (B : Set Site) ∈ clusters ω} =
        ⋃ x : Site, {ω | cluster ω x = (B : Set Site)} := by
    ext ω
    simp [clusters]
  rw [show valid A = {ω | Function.Injective A} ∩
      (⋂ j, {ω | (A j : Set Site) ∈ clusters ω}) by ext; simp [valid]]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => by
    rw [h]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _)

theorem component {ω : Ω} {B : Shape} {x : Site} (h : (B : Set Site) ∈ clusters ω)
    (hx : x ∈ B) : (B : Set Site) = cluster ω x := by
  obtain ⟨y, hy⟩ := h
  exact hy.symm.trans (cluster_eq_of_mem (show x ∈ cluster ω y by rw [hy]; exact hx)).symm

theorem included (A : Tuple n) (j : Fin n) : A j ⊆ pathUnion A :=
  Finset.subset_biUnion_of_mem A (Finset.mem_univ j)

private theorem same {A : Tuple n} {ω : Ω} (h : ω ∈ valid A) {i j : Fin n} {x : Site}
    (hi : x ∈ A i) (hj : x ∈ A j) : i = j :=
  h.1 (Finset.coe_injective ((component (h.2 i) hi).trans (component (h.2 j) hj).symm))

private def link (B C : Shape) (e : Bond) : Prop :=
  ∃ x ∈ B, ∃ y ∈ C, e.val = s(x, y)

private def fits (A : Tuple (d+1)) (p : Fin d → Bond) : Prop :=
  ∀ i, link (A i.castSucc) (A i.succ) (p i)

private theorem merge (L : ℕ) (B C : Shape) (h : ∀ x ∈ B, x ∉ C) :
    mergeRate L B C = ∑' e : Bond, if link B C e then ENNReal.ofReal (bondRate L e) else 0 := by
  let S : Set Bond := {e | link B C e}
  let g (p : B × C) : S := ⟨contact p.1 p.2, p.1, p.1.2, p.2, p.2.2,
    contact_val (fun he => h _ p.1.2 (he.symm ▸ p.2.2))⟩
  have hg (p : B × C) : (g p).val.val = s(p.1.val, p.2.val) :=
    contact_val (fun he => h _ p.1.2 (he.symm ▸ p.2.2))
  have hb : Function.Bijective g := by
    constructor
    · intro p q hpq
      have he := congrArg (fun a : S => a.val.val) hpq
      change (g p).val.val = (g q).val.val at he
      rw [hg, hg, Sym2.eq_iff] at he
      exact he.elim (fun t => Prod.ext (Subtype.ext t.1) (Subtype.ext t.2))
        (fun t => False.elim (h _ p.1.2 (t.1.symm ▸ q.2.2)))
    · rintro ⟨e, x, hx, y, hy, he⟩
      refine ⟨(⟨x,hx⟩, ⟨y,hy⟩), Subtype.ext (Subtype.ext ?_)⟩
      exact (hg _).trans he.symm
  calc
    _ = ∑' p : B × C, ENNReal.ofReal (bondRate L (g p)) := by
      rw [tsum_prod']
      refine tsum_congr fun x => tsum_congr fun y => ?_
      rw [bondRate_eq, hg]
      rfl
    _ = ∑' e : S, ENNReal.ofReal (bondRate L e) :=
      (Equiv.ofBijective g hb).tsum_eq (fun e : S => ENNReal.ofReal (bondRate L e))
    _ = _ := tsum_subtype S (fun e => ENNReal.ofReal (bondRate L e))

-- From Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux.
private theorem prod_tsum_weights {n : ℕ} {X : Fin n → Type*} (w : (i : Fin n) → X i → ℝ≥0∞) :
    (∑' u : (i : Fin n) → X i, ∏ i, w i (u i)) = ∏ i, ∑' x, w i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv X).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    exact ENNReal.tsum_mul_right

private def rates (L : ℕ) (p : Fin d → Bond) := ∏ i, ENNReal.ofReal (bondRate L (p i))

-- The index change follows Z6.Proofs.PhasedDeficitPathInnerDerivative.
private theorem resolve (L : ℕ) (A : Tuple (d+1)) {ω : Ω} (h : ω ∈ valid A) :
    pathWeight L A = ∑' p : Fin d → Bond, if fits A p then rates L p else 0 := by
  have hw : pathWeight L A = ∏ i : Fin d, mergeRate L (A i.castSucc) (A i.succ) := by
    symm
    unfold pathWeight
    rw [Fin.rev_zero]
    refine Finset.prod_bij (fun i _ => i.castSucc) (fun i _ =>
      Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _, Finset.mem_univ _⟩)
      (fun _ _ _ _ t => Fin.castSucc_injective _ t) ?_ ?_
    · intro j hj
      exact ⟨j.castPred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, by simp⟩
    · intro i _
      rw [show finRotate (d+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
  let w (i : Fin d) (e : Bond) := if link (A i.castSucc) (A i.succ) e then
    ENNReal.ofReal (bondRate L e) else 0
  rw [hw]
  refine Eq.trans ?_ ((prod_tsum_weights (X := fun _ => Bond) w).symm.trans ?_)
  · refine Finset.prod_congr rfl fun i _ => merge _ _ _ fun x hx hy => ?_
    have := congrArg Fin.val (same h hx hy)
    simp at this
  · refine tsum_congr fun p => ?_
    unfold w
    rw [Fintype.prod_ite_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem rigid {A : Tuple (d+1)} {p : Fin d → Bond} {ω : Ω}
    (h : ω ∈ valid A) (hp : fits A p) : Function.Injective p := by
  intro i j hij
  obtain ⟨x,hx,y,hy,he⟩ := hp i
  obtain ⟨u,hu,v,hv,hf⟩ := hp j
  rw [hij, hf, Sym2.eq_iff] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Fin.castSucc_injective _ (same h hx hu)
  · have h₁ := congrArg Fin.val (same h hx hv)
    have h₂ := congrArg Fin.val (same h hy hu)
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

private abbrev edges (p : Fin d → Bond) := Finset.univ.image p

private theorem shut {A : Tuple (d+1)} {p : Fin d → Bond} {ω : Ω}
    (h : ω ∈ valid A) (hp : fits A p) : ∀ e ∈ edges p, ω e = false := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨x,hx,y,hy,hxy⟩ := hp i
  by_contra! ht
  have hne := Sym2.mk_isDiag_iff.not.mp (hxy ▸ (p i).property : ¬ s(x,y).IsDiag)
  have he : (⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = p i := Subtype.ext hxy.symm
  have hy' : y ∈ A i.castSucc := by
    change y ∈ (A i.castSucc : Set Site)
    rw [component (h.2 _) hx]
    exact Relation.ReflTransGen.single ⟨hne, by rw [he]; simpa using ht⟩
  have := congrArg Fin.val (same h hy' hy)
  simp at this

private theorem unchanged {A : Tuple (d+1)} {p : Fin d → Bond} (hp : fits A p)
    (ω : Ω) : closeAt (pathUnion A) (setBonds (edges p) true ω) = closeAt (pathUnion A) ω := by
  funext e
  by_cases h : e ∈ edges p
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨x,hx,y,_,hxy⟩ := hp i
    have ht : ∃ a ∈ pathUnion A, a ∈ (p i).val := ⟨x, included A _ hx, by rw [hxy]; simp⟩
    simp only [closeAt, ht, ite_true]
  · simp only [closeAt, setBonds, h, ite_false]

private theorem joined {A : Tuple (d+1)} {p : Fin d → Bond} {η : Ω} {b : Site}
    (h : setBonds (edges p) false η ∈ valid A) (hb : b ∈ A 0)
    (hp : fits A p) (ho : ∀ e ∈ edges p, η e = true) :
    cluster η b = (pathUnion A : Set Site) := by
  let σ := setBonds (edges p) false η
  have hle : σ ≤ η := fun e => by simp only [σ, setBonds]; split <;> simp
  have spread (i : Fin (d+1)) {x : Site} (hx : x ∈ A i) (hx' : x ∈ cluster η b) :
      (A i : Set Site) ⊆ cluster η b := by
    rw [component (h.2 i) hx, ← cluster_eq_of_mem hx']
    exact cluster_mono hle _
  apply Set.Subset.antisymm
  · intro z hz
    induction hz with
    | refl => exact included A 0 hb
    | @tail x y _ hxy ih =>
      obtain ⟨hne, ht⟩ := hxy
      let e : Bond := ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hne⟩
      by_cases he : e ∈ edges p
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
        obtain ⟨u,hu,v,hv,hf⟩ := hp i
        have heq : s(x,y) = s(u,v) := (congrArg Subtype.val hi.symm).trans hf
        rcases Sym2.eq_iff.mp heq with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact included A _ hv
        · exact included A _ hu
      · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (show x ∈ pathUnion A from ih)
        have hs : σ e = true := (ite_eq_right he).trans ht
        apply included A i
        change y ∈ (A i : Set Site)
        rw [component (h.2 i) hi]
        exact Relation.ReflTransGen.single ⟨hne, hs⟩
  · have hall (i : Fin (d+1)) : (A i : Set Site) ⊆ cluster η b := by
      induction i using Fin.induction with
      | zero => exact spread _ hb (mem_cluster_self _ _)
      | succ j ih =>
        obtain ⟨x,hx,y,hy,he⟩ := hp j
        have hne := Sym2.mk_isDiag_iff.not.mp (he ▸ (p j).property : ¬ s(x,y).IsDiag)
        have heq : (⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = p j := Subtype.ext he.symm
        exact spread _ hy (Relation.ReflTransGen.tail (ih hx)
          ⟨hne, by rw [heq]; exact ho _ (Finset.mem_image_of_mem p (Finset.mem_univ j))⟩)
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (show x ∈ pathUnion A from hx)
    exact hall i hi

def before (F : Shape) (b c : Site) (A : Tuple (d+1)) : Set Ω :=
  {ω | ω ∈ valid A ∧ pathUnion A = F ∧ b ∈ A 0 ∧ c ∈ A (Fin.last d)}

theorem before_meas (F : Shape) (b c : Site) (A : Tuple (d+1)) :
    MeasurableSet (before F b c A) :=
  (valid_meas A).inter (MeasurableSet.const _)

private def after (F : Shape) (b c : Site) (A : Tuple (d+1)) (p : Fin d → Bond) : Set Ω :=
  {η | (∀ e ∈ edges p, η e = true) ∧ fits A p ∧
    setBonds (edges p) false η ∈ before F b c A}

private theorem after_meas (F : Shape) (b c : Site) (A : Tuple (d+1)) (p : Fin d → Bond) :
    MeasurableSet (after F b c A p) := by
  have hm : Measurable (setBonds (edges p) false) := by
    refine measurable_pi_iff.mpr fun e => ?_
    by_cases h : e ∈ edges p
    · simp only [setBonds, h, ite_true]; exact measurable_const
    · simp only [setBonds, h, ite_false]; exact measurable_pi_apply _
  have h : MeasurableSet {η : Ω | ∀ e ∈ edges p, η e = true} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  exact h.inter ((MeasurableSet.const _).inter (hm (before_meas F b c A)))

@[expose] def cut (η : Ω) (F : Shape) (b c : Site) (d : ℕ) (E : Finset Bond)
    (A : Tuple (d+1)) (p : Fin d → Bond) :=
  pathUnion A = F ∧ Function.Injective A ∧
  (∀ j, (A j : Set Site) ∈ clusters (setBonds E false η)) ∧ b ∈ A 0 ∧ c ∈ A (Fin.last d) ∧
  E = Finset.univ.image p ∧ Function.Injective p ∧
  ∀ j : Fin d, η (p j) = true ∧ ∃ x ∈ A j.castSucc, ∃ y ∈ A j.succ, (p j).val = s(x,y)

@[expose] def Bijection : Prop := ∀ (η : Ω) (F : Shape) (b c : Site),
  cluster η b = (F : Set Site) → c ∈ F → ∀ d : ℕ,
  (∀ E A p, cut η F b c d E A p → E.card = d ∧ (E : Set Bond) ⊆ pivotalBonds η b c) ∧
  ∀ E : Finset Bond, E.card = d → (E : Set Bond) ⊆ pivotalBonds η b c →
    ∃! q : Tuple (d+1) × (Fin d → Bond), cut η F b c d E q.1 q.2

private theorem post_cut {η : Ω} {F : Shape} {b c : Site} {A : Tuple (d+1)} {p : Fin d → Bond}
    (h : η ∈ after F b c A p) : cut η F b c d (edges p) A p := by
  obtain ⟨ho,hp,hv,hu,hb,hc⟩ := h
  exact ⟨hu,hv.1,hv.2,hb,hc,rfl,rigid hv hp,fun i =>
    ⟨ho _ (Finset.mem_image_of_mem p (Finset.mem_univ i)),hp i⟩⟩

private theorem cut_post {η : Ω} {F : Shape} {b c : Site} {A : Tuple (d+1)} {p : Fin d → Bond}
    {E : Finset Bond} (h : cut η F b c d E A p) : η ∈ after F b c A p := by
  obtain ⟨hu,hi,hv,hb,hc,rfl,_,hp⟩ := h
  refine ⟨?_,fun i => (hp i).2,⟨hi,hv⟩,hu,hb,hc⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact (hp i).1

private theorem count (bij : Bijection) (η : Ω) (F : Shape) (b c : Site) (hc : c ∈ F)
    (d : ℕ) (g : Ω → ℝ≥0∞) :
    (∑' A : Tuple (d+1), ∑' p : Fin d → Bond, (after F b c A p).indicator g η) =
      if cluster η b = (F : Set Site) then ((pivotalDist η b c).choose d : ℝ≥0∞) * g η else 0 := by
  by_cases hf : cluster η b = (F : Set Site)
  · rw [ite_eq_left hf, ← tsum_prod' (f := fun q : Tuple (d+1) × (Fin d → Bond) =>
      (after F b c q.1 q.2).indicator g η)]
    have hfin := pivotalBonds_finite (show c ∈ cluster η b by rw [hf]; exact hc)
    let P := hfin.toFinset
    let S : Set (Tuple (d+1) × (Fin d → Bond)) := {q | η ∈ after F b c q.1 q.2}
    have hpowers (E : Finset Bond) :
        E ∈ P.powersetCard d ↔ E.card = d ∧ (E : Set Bond) ⊆ pivotalBonds η b c := by
      rw [Finset.mem_powersetCard, and_comm]
      simp only [Finset.subset_iff, Set.Finite.mem_toFinset, Finset.mem_coe, P, Set.subset_def]
    obtain ⟨fw,bw⟩ := bij η F b c hf hc d
    let f (q : S) : P.powersetCard d :=
      ⟨edges q.val.2, (hpowers _).mpr (fw _ _ _ (post_cut q.2))⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro q r he
        have he' : edges q.val.2 = edges r.val.2 := congrArg Subtype.val he
        obtain ⟨hd,hs⟩ := (hpowers _).mp (f q).2
        exact Subtype.ext ((bw (edges q.val.2) hd hs).unique (post_cut q.2) (by rw [he']; exact post_cut r.2))
      · intro E
        obtain ⟨hd,hs⟩ := (hpowers _).mp E.2
        obtain ⟨q,hq,_⟩ := bw _ hd hs
        exact ⟨⟨q,cut_post hq⟩,Subtype.ext hq.2.2.2.2.2.1.symm⟩
    calc
      _ = ∑' _ : S, g η := (tsum_subtype S (fun _ => g η)).symm
      _ = ∑' _ : P.powersetCard d, g η := (Equiv.ofBijective f hbij).tsum_eq (fun _ => g η)
      _ = _ := by
        rw [tsum_fintype]
        simp [Finset.card_powersetCard, P, pivotalDist, Set.ncard_eq_toFinset_card _ hfin,
          nsmul_eq_mul]
  · have hn (A : Tuple (d+1)) (p : Fin d → Bond) : η ∉ after F b c A p := by
      rintro ⟨ho,hp,hv,hu,hb,_⟩
      exact hf ((joined hv hb hp ho).trans (by rw [hu]))
    simp [hf,hn]

@[expose] def Switch (L : ℕ) (β : ℝ≥0) : Prop :=
  ∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = entryJ L) →
    ∀ G : Ω → ℝ≥0∞, Measurable G →
      ENNReal.ofReal (entryJ L ^ R.card) *
          (∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (setBonds R true ω) else 0)
              ∂percolationMeasure L β) =
        ENNReal.ofReal (switchingFactor L β ^ R.card) *
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β

private theorem toggle (F : Shape) (b c : Site) (A : Tuple (d+1)) (p : Fin d → Bond)
    (hp : fits A p) (g : Ω → ℝ≥0∞) (ω : Ω) :
    (if ∀ e ∈ edges p, ω e = false then
      (after F b c A p).indicator (g ∘ closeAt F) (setBonds (edges p) true ω) else 0) =
      (before F b c A).indicator (g ∘ closeAt F) ω := by
  split
  next hc =>
    have undo : setBonds (edges p) false (setBonds (edges p) true ω) = ω := by
      funext e
      by_cases he : e ∈ edges p <;> simp [setBonds, he, hc]
    have ho : ∀ e ∈ edges p, setBonds (edges p) true ω e = true := fun _ he => ite_eq_left he
    have he : setBonds (edges p) true ω ∈ after F b c A p ↔ ω ∈ before F b c A := by
      change (_ ∧ _ ∧ _ ∈ before F b c A) ↔ _
      rw [undo, and_iff_right ho, and_iff_right hp]
    rw [indicator_apply, indicator_apply, he]
    split
    next h => rw [Function.comp_apply, Function.comp_apply, ← h.2.1, unchanged hp]
    rfl
  next hc => exact (indicator_of_notMem (fun hw : ω ∈ before F b c A => hc (shut hw.1 hp)) _).symm

-- The zero-rate case uses the one-bond marginal, as in GenuineOpenPathSwitchingCounts.
private theorem switch_one (hs : Switch L β) (F : Shape) (b c : Site) (A : Tuple (d+1))
    (p : Fin d → Bond) (g : Ω → ℝ≥0∞) (hg : Measurable g) :
    (if fits A p then rates L p else 0) *
        (∫⁻ ω, (before F b c A).indicator (g ∘ closeAt F) ω ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ d) *
        ∫⁻ ω, (after F b c A p).indicator (g ∘ closeAt F) ω ∂percolationMeasure L β := by
  let R := edges p
  let G := (after F b c A p).indicator (g ∘ closeAt F)
  have hm : Measurable G := (hg.comp (measurable_closeAt F)).indicator (after_meas _ _ _ _ _)
  by_cases hv : (after F b c A p).Nonempty
  · obtain ⟨η,ho,hp,hv⟩ := hv
    have hcard : R.card = d := by
      rw [show R = Finset.univ.image p from rfl, Finset.card_image_of_injective _ (rigid hv.1 hp)]
      simp
    rw [ite_eq_left hp]
    by_cases h : ∀ e ∈ R, bondRate L e = entryJ L
    · have hr (i : Fin d) : bondRate L (p i) = entryJ L :=
        h _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
      have he : rates L p = ENNReal.ofReal (entryJ L ^ d) := by
        simp [rates, hr, ENNReal.ofReal_pow (Auxiliary218.entryJ_nonneg' L)]
      rw [he]
      have ht := hs R h G hm
      rw [hcard] at ht
      refine Eq.trans ?_ (ht.trans ?_)
      · exact congrArg (_ * ·) (lintegral_congr fun ω => (toggle F b c A p hp g ω).symm)
      · refine congrArg (_ * ·) (lintegral_congr fun ω => ?_)
        split
        · rfl
        next hn => exact (indicator_of_notMem (fun hw : ω ∈ after F b c A p => hn hw.1) _).symm
    · obtain ⟨e, he, hne⟩ := not_forall₂.mp h
      have hz := (Auxiliary218.bondRate_cases L e).resolve_right hne
      have hzero : rates L p = 0 := by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hz, ENNReal.ofReal_zero]
      have hnull : percolationMeasure L β {ω | ω e = true} = 0 := by
        rw [Auxiliary218.percolation_eval_true, hz]
        simp
      have hvan : G =ᵐ[percolationMeasure L β] 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hw
        exact indicator_of_notMem (fun hω : ω ∈ after F b c A p => hw (hω.1 e he)) _
      rw [lintegral_congr_ae hvan]
      simp [hzero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hv]
    by_cases hp : fits A p
    · have hn : before F b c A = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨ω,hw⟩
        have hc := shut hw.1 hp
        refine hv ⟨setBonds (edges p) true ω, fun _ he => ite_eq_left he, hp, ?_⟩
        have he : setBonds (edges p) false (setBonds (edges p) true ω) = ω := by
          funext e
          by_cases h : e ∈ edges p <;> simp [setBonds, h, hc]
        rwa [he]
      simp [hn]
    · simp [hp]

theorem fixed (hs : Switch L β) (bij : Bijection) (F : Shape) (b c : Site) (hc : c ∈ F)
    (d : ℕ) (g : Ω → ℝ≥0∞) (hg : Measurable g) :
    (∑' A : Tuple (d+1), pathWeight L A *
      (∫⁻ ω, (before F b c A).indicator (g ∘ closeAt F) ω ∂percolationMeasure L β)) =
    ENNReal.ofReal (switchingFactor L β ^ d) *
      ∫⁻ η, (if cluster η b = (F : Set Site) then
        ((pivotalDist η b c).choose d : ℝ≥0∞) * g (closeAt F η) else 0) ∂percolationMeasure L β := by
  have hm (A : Tuple (d+1)) (p : Fin d → Bond) :
      Measurable ((after F b c A p).indicator (g ∘ closeAt F)) :=
    (hg.comp (measurable_closeAt F)).indicator (after_meas _ _ _ _ _)
  simp_rw [show ∀ η, (if cluster η b = (F : Set Site) then
        ((pivotalDist η b c).choose d : ℝ≥0∞) * g (closeAt F η) else 0) = _ from
      fun η => (count bij η F b c hc d (g ∘ closeAt F)).symm]
  rw [lintegral_tsum (fun A => (Measurable.tsum (hm A)).aemeasurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  rw [lintegral_tsum (fun p => (hm A p).aemeasurable), ← ENNReal.tsum_mul_left]
  simp_rw [← switch_one hs F b c A _ g hg, ENNReal.tsum_mul_right]
  by_cases hv : (valid A).Nonempty
  · obtain ⟨ω,hω⟩ := hv
    rw [resolve L A hω]
  · have hn : before F b c A = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun ⟨ω,hω⟩ => hv ⟨ω,hω.1⟩
    simp [hn]

abbrev Test (E : Type) := Shape → Site → Site → Ω → E

@[expose] def Exterior {E : Type} [MeasurableSpace E] (ψ : Test E) :=
  (∀ F b c, Measurable (ψ F b c)) ∧
    ∀ F b c ω z, ψ (F.image (· + z)) (b + z) (c + z) (shiftConfig z ω) = ψ F b c ω

@[expose] def pairSum {E : Type} [AddCommMonoid E] [NeZero n] (ψ : Test E) (A : Tuple n) (ω : Ω) :=
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ψ (pathUnion A) b c (closeAt (pathUnion A) ω)

@[expose] def rooted (n : ℕ) [NeZero n] (ω : Ω) : Set (Tuple n) :=
  {A | (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)}

@[expose] def leftFn (L n : ℕ) [NeZero n] (ψ : Test ℝ≥0∞) (m : Tuple n → ℝ≥0∞) (ω : Ω) :=
  (∑' A : rooted n ω, pathWeight L A.val * m A.val * pairSum ψ A.val ω) /
    ((cluster ω 0).encard : ℝ≥0∞)

@[expose] def rightFn (d : ℕ) (ψ : Test ℝ≥0∞) (ω : Ω) :=
  finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
    ((pivotalDist ω b c).choose d : ℝ≥0∞) * 1 * ψ F b c (closeAt F ω)) (cluster ω 0) /
    ((cluster ω 0).encard : ℝ≥0∞)

private def siteWeight (B : Shape) (x : Site) : ℝ≥0∞ :=
  if x ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0

private theorem tsum_siteWeight (B : Shape) (hB : B.Nonempty) :
    ∑' x, siteWeight B x = 1 := by
  rw [show siteWeight B = (B : Set Site).indicator (fun _ => (B.card : ℝ≥0∞)⁻¹) by
      funext x
      simp [siteWeight, Set.indicator_apply],
    ← tsum_subtype, ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.mul_inv_cancel]
  · exact_mod_cast hB.card_ne_zero
  · exact ENNReal.natCast_ne_top _

private def moved (z : Site) : Equiv.Perm (Tuple n) :=
  Equiv.piCongrRight fun _ => (Equiv.addRight z).finsetCongr

private theorem moved_apply (z : Site) (A : Tuple n) (j : Fin n) :
    moved z A j = (A j).image (· + z) := by
  simp [moved, Equiv.finsetCongr, Finset.map_eq_image]

private theorem union_shift (z : Site) (A : Tuple n) :
    pathUnion (moved z A) = (pathUnion A).image (· + z) := by
  ext x
  simp only [pathUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, moved_apply, Finset.mem_image]
  aesop

private theorem valid_shift (ω : Ω) (z : Site) (A : Tuple n) :
    shiftConfig z ω ∈ valid (moved z A) ↔ ω ∈ valid A := by
  have hInject := (add_left_injective z : Function.Injective (fun x : Site => x + z)).image_injective
  have h (B : Set Site) : (· + z) '' B ∈ clusters (shiftConfig z ω) ↔ B ∈ clusters ω := by
    change (∃ x, cluster (shiftConfig z ω) x = (· + z) '' B) ↔ ∃ x, cluster ω x = B
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (Equiv.addRight z).surjective x
      exact ⟨y, hInject (by simpa only [Equiv.coe_addRight, cluster_shiftConfig] using hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x + z, by rw [cluster_shiftConfig, hx]⟩
  simp only [valid, Set.mem_ofPred_eq, moved_apply, Finset.coe_image, h]
  exact and_congr_left' ((Equiv.addRight z).finsetCongr.injective.of_comp_iff A)

private theorem siteWeight_shift (B : Shape) (x z : Site) :
    siteWeight (B.image (· + z)) (x + z) = siteWeight B x := by
  have hm : x + z ∈ B.image (· + z) ↔ x ∈ B := by simp
  simp only [siteWeight, Finset.card_image_of_injective B (add_left_injective z), hm]

variable {ψ : Test ℝ≥0∞}

private theorem pair_meas [NeZero n] (h : Exterior ψ) (A : Tuple n) :
    Measurable (pairSum ψ A) :=
  Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
    (h.1 _ b c).comp (measurable_closeAt _)

private theorem pair_shift [NeZero n] (h : Exterior ψ) (A : Tuple n) (z : Site) (ω : Ω) :
    pairSum ψ (moved z A) (shiftConfig z ω) = pairSum ψ A ω := by
  simp only [pairSum, moved_apply, union_shift, Auxiliary227.closeAt_shiftConfig,
    Finset.sum_image (add_left_injective z).injOn, h.2]

private theorem left_expand [NeZero n] (L : ℕ) (m : Tuple n → ℝ≥0∞) (ω : Ω) :
    leftFn L n ψ m ω = ∑' A : Tuple n, siteWeight (A 0) 0 *
      (pathWeight L A * m A * (valid A).indicator (pairSum ψ A) ω) := by
  rw [leftFn, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    tsum_subtype (rooted n ω) (fun A : Tuple n =>
      pathWeight L A * m A * pairSum ψ A ω * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)]
  refine tsum_congr fun A => ?_
  have hm : A ∈ rooted n ω ↔ ω ∈ valid A ∧ 0 ∈ A 0 := by
    constructor
    · rintro ⟨hc,hi,he⟩
      change (A 0 : Set Site) = cluster ω 0 at he
      exact ⟨⟨fun _ _ e => hi (congrArg (fun B : Shape => (B : Set Site)) e),hc⟩,
        Finset.mem_coe.mp (he.symm ▸ mem_cluster_self ω 0)⟩
    · rintro ⟨⟨hi,hc⟩,h0⟩
      exact ⟨hc, Finset.coe_injective.comp hi, component (hc 0) h0⟩
  by_cases hv : ω ∈ valid A
  · by_cases h0 : (0 : Site) ∈ A 0
    · rw [indicator_of_mem (hm.mpr ⟨hv,h0⟩), indicator_of_mem hv,
        ← component (hv.2 0) h0, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        siteWeight, ite_eq_left h0, mul_comm]
    · simp [indicator_apply, hm, siteWeight, h0]
  · simp [hm, hv]

theorem left_meas [NeZero n] (L : ℕ) (h : Exterior ψ) (m : Tuple n → ℝ≥0∞) :
    Measurable (leftFn L n ψ m) := by
  simp_rw [show leftFn L n ψ m = _ from funext (left_expand (ψ := ψ) L m)]
  exact Measurable.tsum fun A =>
    (((pair_meas h A).indicator (valid_meas A)).const_mul _).const_mul _

private theorem reroot [NeZero n] (L : ℕ) (β : ℝ≥0) (h : Exterior ψ) :
    (∫⁻ ω, leftFn L n ψ (fun _ => 1) ω ∂percolationMeasure L β) =
    ∑' A : Tuple n, siteWeight (pathUnion A) 0 *
      (pathWeight L A * ∫⁻ ω, (valid A).indicator (pairSum ψ A) ω ∂percolationMeasure L β) := by
  let W (A : Tuple n) := pathWeight L A *
    ∫⁻ ω, (valid A).indicator (pairSum ψ A) ω ∂percolationMeasure L β
  have hW (A : Tuple n) (z : Site) : W (moved z A) = W A := by
    unfold W
    rw [← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
      (shiftConfig z).measurableEmbedding]
    simp only [pathWeight, moved_apply, Finset.coe_image, Auxiliary45.mergeRate_shift,
      indicator_apply, valid_shift, pair_shift h]
  have hm (A : Tuple n) := (pair_meas h A).indicator (valid_meas A)
  simp_rw [left_expand, mul_one]
  rw [lintegral_tsum fun A => (((hm A).const_mul _).const_mul _).aemeasurable]
  let tr (x y : Site) := ∑' A : Tuple n, siteWeight (A 0) x * (siteWeight (pathUnion A) y * W A)
  have ht : (∑' y, tr 0 y) = ∑' x, tr x 0 := by
    rw [← (Equiv.neg Site).tsum_eq (fun x => tr x 0)]
    refine tsum_congr fun y => ?_
    have hs (x y z : Site) : tr (x + z) (y + z) = tr x y := by
      unfold tr
      rw [← (moved z).tsum_eq]
      simp only [moved_apply, union_shift, siteWeight_shift, hW]
    simpa using (hs 0 y (-y)).symm
  have hn (A : Tuple n) (ha : W A ≠ 0) : (A 0).Nonempty := by
    by_cases hv : (valid A).Nonempty
    · obtain ⟨ω,hw⟩ := hv
      obtain ⟨x,hx⟩ := hw.2 0
      exact ⟨x,Finset.mem_coe.mp (hx.symm ▸ mem_cluster_self ω x)⟩
    exact False.elim (ha (by simp [W, Set.not_nonempty_iff_eq_empty.mp hv]))
  refine Eq.trans ?_ (ht.trans ?_) <;> unfold tr <;> rw [tsum_comm]
  · refine tsum_congr fun A => ?_
    rw [lintegral_const_mul _ ((hm A).const_mul _), lintegral_const_mul _ (hm A)]
    change siteWeight (A 0) 0 * W A = _
    by_cases ha : W A = 0
    · simp [ha]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      tsum_siteWeight _ ((hn A ha).mono (included A 0)), one_mul]
  · refine tsum_congr fun A => ?_
    change _ = siteWeight (pathUnion A) 0 * W A
    by_cases ha : W A = 0
    · simp [ha]
    rw [ENNReal.tsum_mul_right, tsum_siteWeight _ (hn A ha), one_mul]

private def post (d : ℕ) (ψ : Test ℝ≥0∞) (F : Shape) (b c : Site) (ω : Ω) :=
  if cluster ω b = (F : Set Site) then
    ((pivotalDist ω b c).choose d : ℝ≥0∞) * ψ F b c (closeAt F ω) else 0

private theorem post_meas (d : ℕ) (h : Exterior ψ) (F : Shape) (b c : Site) :
    Measurable (post d ψ F b c) :=
  Measurable.ite (measurableSet_cluster_eq b _) (((measurable_of_countable
    (fun k : ℕ => (k.choose d : ℝ≥0∞))).comp (pivotalDist_measurable b c)).mul
      ((h.1 F b c).comp (measurable_closeAt _))) measurable_const

private theorem right_expand (d : ℕ) (ψ : Test ℝ≥0∞) (ω : Ω) :
    rightFn d ψ ω = ∑' F : Shape, siteWeight F 0 *
      ∑ b ∈ F, ∑ c ∈ F, post d ψ F b c ω := by
  have hz (F : Shape) (he : cluster ω 0 ≠ (F : Set Site)) :
      siteWeight F 0 * (∑ b ∈ F, ∑ c ∈ F, post d ψ F b c ω) = 0 := by
    by_cases h0 : (0 : Site) ∈ F
    · have hn (b : Site) : cluster ω b ≠ (F : Set Site) := by
        intro hb
        exact he ((cluster_eq_of_mem (show (0 : Site) ∈ cluster ω b by rw [hb]; exact h0)).trans hb)
      simp [post, hn]
    simp [siteWeight,h0]
  by_cases hf : (cluster ω 0).Finite
  · let F := hf.toFinset
    have he : cluster ω 0 = (F : Set Site) := hf.coe_toFinset.symm
    have h0 : (0 : Site) ∈ F := hf.mem_toFinset.mpr (mem_cluster_self ω 0)
    rw [tsum_eq_single F (fun B hB => hz B fun hb => hB (Finset.coe_injective (hb.symm.trans he))),
      rightFn, he, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      siteWeight, ite_eq_left h0, div_eq_mul_inv, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := (cluster_eq_of_mem (hf.mem_toFinset.mp hb)).trans he
    simp [post,hb']
  · rw [tsum_eq_zero_iff.mpr (fun F => hz F fun he => hf (he.symm ▸ F.finite_toSet))]
    simp [rightFn, finLift,hf]

theorem right_meas (d : ℕ) (h : Exterior ψ) : Measurable (rightFn d ψ) := by
  rw [show rightFn d ψ = _ from funext (right_expand d ψ)]
  exact Measurable.tsum fun F => (Finset.measurable_fun_sum _ fun b _ =>
    Finset.measurable_fun_sum _ fun c _ => post_meas d h F b c).const_mul _

private theorem pre_expand (d : ℕ) (h : Exterior ψ) (L : ℕ) (β : ℝ≥0) (A : Tuple (d+1)) :
    siteWeight (pathUnion A) 0 *
      (pathWeight L A * ∫⁻ ω, (valid A).indicator (pairSum ψ A) ω ∂percolationMeasure L β) =
    ∑' F : Shape, siteWeight F 0 * ∑ b ∈ F, ∑ c ∈ F, pathWeight L A *
      ∫⁻ ω, (before F b c A).indicator (ψ F b c ∘ closeAt F) ω ∂percolationMeasure L β := by
  rw [tsum_eq_single (pathUnion A)]
  · simp_rw [← Finset.mul_sum]
    congr 2
    have hm (b c : Site) :=
      ((h.1 (pathUnion A) b c).comp (measurable_closeAt (pathUnion A))).indicator
        (before_meas (pathUnion A) b c A)
    simp_rw [← lintegral_finsetSum _ (fun c _ => hm _ c)]
    rw [← lintegral_finsetSum _ (fun b _ => Finset.measurable_fun_sum _ fun c _ => hm b c)]
    refine lintegral_congr fun ω => ?_
    by_cases hv : ω ∈ valid A
    · rw [indicator_of_mem hv, pairSum, Fin.rev_zero]
      symm
      rw [← Finset.sum_subset (included A 0)]
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.sum_subset (included A (Fin.last d))]
        · exact Finset.sum_congr rfl fun c hc => by simp [before,hv,hb,hc]
        · intro c _ hc
          simp [before,hc]
      · intro b _ hb
        simp [before,hb]
    simp [before,hv]
  · intro F hF
    have hz (b c : Site) : before F b c A = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun ⟨_,hw⟩ => hF hw.2.1.symm
    simp [hz]

theorem collapse (hs : Switch L β) (bij : Bijection) (d : ℕ) (h : Exterior ψ) :
    (∫⁻ ω, leftFn L (d+1) ψ (fun _ => 1) ω ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ d) *
      ∫⁻ ω, rightFn d ψ ω ∂percolationMeasure L β := by
  have hm (F : Shape) (b : Site) :=
    Finset.measurable_fun_sum F fun c _ => post_meas d h F b c
  have hm' (F : Shape) := Finset.measurable_fun_sum F fun b _ => hm F b
  rw [reroot L β h]
  simp_rw [pre_expand d h L β, right_expand]
  rw [tsum_comm, lintegral_tsum (fun F => ((hm' F).const_mul _).aemeasurable),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun F => ?_
  rw [ENNReal.tsum_mul_left, lintegral_const_mul _ (hm' F),
    lintegral_finsetSum _ (fun b _ => hm F b), mul_left_comm (ENNReal.ofReal _)]
  congr 1
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    lintegral_finsetSum _ (fun c _ => post_meas d h F b c), Finset.mul_sum]
  exact Finset.sum_congr rfl fun c hc => fixed hs bij F b c hc d _ (h.1 F b c)

theorem marked (hs : Switch L β) (bij : Bijection) (d : ℕ) (h : Exterior ψ) (i : Fin (d+1)) :
    (∫⁻ ω, leftFn L (d+1) ψ (fun A => (A i).card) ω ∂percolationMeasure L β) ≤
      ENNReal.ofReal (switchingFactor L β ^ d) *
      rootBracket L β (fun ω K =>
        finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
          ((pivotalDist ω b c).choose d : ℝ≥0∞) * F.card * ψ F b c (closeAt F ω)) K) := by
  let φ : Test ℝ≥0∞ := fun F b c ω => F.card * ψ F b c ω
  have hm : Exterior φ := by
    refine ⟨fun F b c => (h.1 F b c).const_mul _, fun F b c ω z => ?_⟩
    simp only [φ, h.2, Finset.card_image_of_injective _ (add_left_injective z)]
  have he (ω : Ω) : rightFn d φ ω = finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
      ((pivotalDist ω b c).choose d : ℝ≥0∞) * F.card * ψ F b c (closeAt F ω)) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞) := by
    simp only [rightFn, φ, mul_one, mul_assoc]
  have hc := collapse hs bij d hm
  simp_rw [he] at hc
  rw [rootBracket, ← hc]
  refine lintegral_mono fun ω => ?_
  unfold leftFn
  apply ENNReal.div_le_div_right
  refine tsum_le_tsum fun A => ?_
  have ha : ((A.val i).card : ℝ≥0∞) ≤ (pathUnion A.val).card :=
    Nat.cast_le.mpr (Finset.card_le_card (included _ _))
  simp only [pairSum, φ, ← Finset.mul_sum, mul_one, mul_assoc]
  gcongr

end
end Auxiliary556
end Z6
