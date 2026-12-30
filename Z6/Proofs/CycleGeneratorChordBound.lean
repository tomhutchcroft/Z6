module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Proofs.CycleGeneratorChordBoundAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Foundations.TwoPoint.Translation
import PercLib.Probability.MassTransport

/-!
# Chord term of the marked cycle generator
Reroot on the arc carrying a seed and a chord endpoint, then apply the switching equality. The
second and fourth moments come from the triple-contact input. The joining-pair input supplies the
high moments used to bound the discarded part of the cutoff.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary367

variable {L r : ℕ} {β : ℝ≥0}
noncomputable section

private def root (A : Shape) (x : Site) : ℝ≥0∞ := if x ∈ A then (size A)⁻¹ else 0

private def good (ω : Conf) (q : Fin r → Shape) :=
  (∀ j, q j ∈ clusters ω) ∧ Function.Injective q ∧ ∀ j, (q j).Finite

private def row (F : (Fin r → Shape) → ℝ≥0∞) (i : (Fin r → Shape) → Shape) (ω : Conf) :=
  ∑' q : Fin r → Shape, if good ω q then F q * root (i q) 0 else 0

private theorem size_sum {A : Shape} (h : A.Finite) (hne : A.Nonempty) :
    ∑' x, root A x = 1 := by
  have h0 : size A ≠ 0 := by simp [size, hne.ne_empty]
  have ht : size A ≠ ⊤ := by simp [size, h.encard_eq_coe_toFinset_card]
  change (∑' x, A.indicator (fun _ => (size A)⁻¹) x) = 1
  rw [← tsum_subtype, ENNReal.tsum_set_const]
  exact ENNReal.mul_inv_cancel h0 ht

private theorem good_meas (q : Fin r → Shape) : MeasurableSet {ω | good ω q} := by
  have h (j : Fin r) : MeasurableSet {ω | q j ∈ clusters ω} := by
    simp only [clusters, Set.mem_range, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
  simp only [good, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter h).inter ((MeasurableSet.const _).inter (MeasurableSet.iInter fun _ => MeasurableSet.const _))

private theorem root_mem {ω : Conf} {A : Shape} (h : A ∈ clusters ω) (x : Site) :
    x ∈ A ↔ A = cluster ω x := by
  rcases h with ⟨z, rfl⟩
  exact ⟨fun hx => (cluster_eq_of_mem hx).symm, fun hx => hx.symm ▸ mem_cluster_self ω x⟩

private def tr (z : Site) : Equiv.Perm Shape where
  toFun A := (· + z) '' A
  invFun A := (· - z) '' A
  left_inv A := by beta_reduce; rw [Set.image_image]; simp
  right_inv A := by beta_reduce; rw [Set.image_image]; simp

private theorem good_tr (z : Site) (ω : Conf) (q : Fin r → Shape) :
    good (shiftConfig z ω) (tr z ∘ q) ↔ good ω q := by
  have he (A : Shape) : tr z A ∈ clusters (shiftConfig z ω) ↔ A ∈ clusters ω := by
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x-z, (tr z).injective ?_⟩
      change (· + z) '' _ = _
      rwa [← cluster_shiftConfig, sub_add_cancel]
    · rintro ⟨x,rfl⟩
      exact ⟨x+z, cluster_shiftConfig z ω x⟩
  have hf (A : Shape) : (tr z A).Finite ↔ A.Finite :=
    Set.finite_image_iff (add_left_injective z).injOn
  have hi : Function.Injective (tr z ∘ q) ↔ Function.Injective q :=
    ⟨Function.Injective.of_comp, fun h => (tr z).injective.comp h⟩
  simp only [good, hi, Function.comp_apply, he, hf]

private def trans (F : (Fin r → Shape) → ℝ≥0∞) (i j : (Fin r → Shape) → Shape) (ω : Conf) (x y : Site) :=
  ∑' q : Fin r → Shape, if good ω q then F q * root (i q) x * root (j q) y else 0

private theorem trans_meas (F : (Fin r → Shape) → ℝ≥0∞) (i j : (Fin r → Shape) → Shape) (x y : Site) :
    Measurable fun ω => trans F i j ω x y := by
  let s := {q : Fin r → Shape | ∀ k, (q k).Finite}
  have hs : s.Countable := Set.countable_pi (s := fun _ : Fin r => {A : Shape | A.Finite})
    (fun _ => Set.Countable.ofPred_finite)
  have := hs.to_subtype
  unfold trans
  have h (ω : Conf) : Function.support (fun q => if good ω q then
      F q * root (i q) x * root (j q) y else 0) ⊆ s := by
    intro q hq
    by_cases hg : good ω q
    · exact hg.2.2
    · exact (hq (ite_eq_right hg)).elim
  simp_rw [← tsum_subtype_eq_of_support_subset (h _)]
  exact Measurable.tsum fun q => Measurable.ite (good_meas _) measurable_const measurable_const

private theorem trans_shift (F : (Fin r → Shape) → ℝ≥0∞)
    (hF : ∀ z q, F (tr z ∘ q) = F q) (i j : (Fin r → Shape) → Shape)
    (hi : ∀ z q, i (tr z ∘ q) = tr z (i q)) (hj : ∀ z q, j (tr z ∘ q) = tr z (j q))
    (ω : Conf) (z x y : Site) :
    trans F i j (shiftConfig z ω) (z+x) (z+y) = trans F i j ω x y := by
  have he (A : Shape) : size (tr z A) = size A :=
    congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) ((add_left_injective z).encard_image A)
  have ht (A : Shape) (u : Site) : root (tr z A) (z+u) = root A u := by
    simp only [root, he, add_comm z u]
    simp [tr]
  unfold trans
  rw [← (Equiv.piCongrRight fun _ : Fin r => tr z).tsum_eq]
  refine tsum_congr fun q => ?_
  change (if good _ (tr z ∘ q) then F (tr z ∘ q) * root (i (tr z ∘ q)) _ *
    root (j (tr z ∘ q)) _ else 0) = _
  rw [good_tr, hF, hi, hj, ht, ht]

private theorem trans_row (F : (Fin r → Shape) → ℝ≥0∞) (i j : (Fin r → Shape) → Shape)
    (hj : ∀ ω q, good ω q → (j q).Finite ∧ (j q).Nonempty) (ω : Conf) :
    (∑' y, trans F i j ω 0 y) = row F i ω := by
  unfold trans
  rw [tsum_comm]
  refine tsum_congr fun q => ?_
  by_cases h : good ω q
  · obtain ⟨hf,hn⟩ := hj ω q h
    simp only [ite_eq_left h, ENNReal.tsum_mul_left, size_sum hf hn, mul_one]
  · simp [h]

private theorem reroot (L : ℕ) (β : ℝ≥0) (F : (Fin r → Shape) → ℝ≥0∞)
    (hF : ∀ z q, F (tr z ∘ q) = F q) (i j : (Fin r → Shape) → Shape)
    (hi : ∀ z q, i (tr z ∘ q) = tr z (i q)) (hj : ∀ z q, j (tr z ∘ q) = tr z (j q))
    (hi' : ∀ ω q, good ω q → (i q).Finite ∧ (i q).Nonempty)
    (hj' : ∀ ω q, good ω q → (j q).Finite ∧ (j q).Nonempty) :
    (∫⁻ ω, row F i ω ∂percolationMeasure L β) =
      ∫⁻ ω, row F j ω ∂percolationMeasure L β := by
  have h := PercLib.Probability.lintegral_mass_transport_add (fun z ω => shiftConfig z ω)
    (fun z => measurePreserving_shiftConfig L β z) (trans F i j) (trans_meas F i j) (trans_shift F hF i j hi hj)
  simp_rw [trans_row F i j hj'] at h
  refine h.trans (lintegral_congr fun ω => ?_)
  rw [← trans_row F j i hi']
  refine tsum_congr fun x => tsum_congr fun q => ?_
  rw [mul_right_comm]

variable [NeZero r]

private def marks (i : Fin r) (e : Option (Fin r)) :=
  e.elim (markVector [0,i]) (fun l => markVector [0,i,l])

private def chord (L : ℕ) (β : ℝ≥0) (i : Fin r) (e : Option (Fin r)) (j l : Fin r) :=
  rootBracket L β fun ω K =>
    ∑' A : {A : Fin r → Finset Site // (fun j => (A j : Shape)) ∈ cycleTuples r ω K},
      cycleWeight L (fun j => (A.val j : Shape)) *
        (∏ h, ((A.val h).card : ℝ≥0∞) ^ marks i e h) * mergeRate L (A.val j) (A.val l)

private def atom (L : ℕ) (i : Fin r) (e : Option (Fin r)) (j l : Fin r) (q : Fin r → Shape) :=
  cycleWeight L q * (∏ h, size (q h) ^ marks i e h) * mergeRate L (q j) (q l)

private theorem atom_tr (L : ℕ) (i : Fin r) (e : Option (Fin r)) (j l : Fin r)
    (z : Site) (q : Fin r → Shape) : atom L i e j l (tr z ∘ q) = atom L i e j l q := by
  have he (A : Shape) : size (tr z A) = size A :=
    congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) ((add_left_injective z).encard_image A)
  have hw (A B) : mergeRate L (tr z A) (tr z B) = mergeRate L A B := Auxiliary45.mergeRate_shift _ _ _ _
  simp only [atom, cycleWeight, Function.comp_apply, he, hw]

private theorem chord_row (L : ℕ) (β : ℝ≥0) (i : Fin r) (e : Option (Fin r)) (j l : Fin r) :
    chord L β i e j l ≤ ∫⁻ ω, row (atom L i e j l) (fun q => q 0) ω ∂percolationMeasure L β := by
  refine lintegral_mono fun ω => ?_
  let T := {A : Fin r → Finset Site // (fun j => (A j : Shape)) ∈ cycleTuples r ω (cluster ω 0)}
  let inc : T → Fin r → Shape := fun A h => A.val h
  have hi : Function.Injective inc := fun _ _ he => Subtype.ext
    (funext fun h => Finset.coe_injective (congrFun he h))
  unfold row
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective hi _)
  dsimp only
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => ?_
  have hg : good ω (inc A) := ⟨A.2.1,A.2.2.1,fun h => (A.val h).finite_toSet⟩
  have h0 : inc A 0 = cluster ω 0 := A.2.2.2
  rw [ite_eq_left hg, root, h0, ite_eq_left (mem_cluster_self ω 0)]
  simp only [atom, inc, size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, le_refl]

private def fstArc (k : Fin r) (q : Fin r → Shape) := ⋃ j : {j : Fin r // j ≤ k}, q j.val
private def sndArc (k : Fin r) (q : Fin r → Shape) := ⋃ j : {j : Fin r // k < j}, q j.val

omit [NeZero r] in
private theorem sub_fst (q : Fin r → Shape) {j k : Fin r} (hj : j ≤ k) : q j ⊆ fstArc k q :=
  Set.subset_iUnion (fun h : {j : Fin r // j ≤ k} => q h.val) ⟨j,hj⟩

omit [NeZero r] in
private theorem sub_snd (q : Fin r → Shape) {j k : Fin r} (hj : k < j) : q j ⊆ sndArc k q :=
  Set.subset_iUnion (fun h : {j : Fin r // k < j} => q h.val) ⟨j,hj⟩

private theorem arc_root (L : ℕ) (β : ℝ≥0) (i : Fin r) (e : Option (Fin r)) (j l : Fin r)
    (p : Equiv.Perm (Fin r)) (k : Fin r) :
    chord L β i e j l ≤ ∫⁻ ω, row (atom L i e j l) (fun q => fstArc k (q ∘ p)) ω
      ∂percolationMeasure L β := by
  have hn (ω : Conf) (q : Fin r → Shape) (h : good ω q) (a : Fin r) : (q a).Nonempty := by
    obtain ⟨x,hx⟩ := h.1 a
    exact ⟨x, (root_mem (h.1 a) x).mpr hx.symm⟩
  apply (chord_row L β i e j l).trans_eq
  apply reroot L β _ (atom_tr _ _ _ _ _) _ _ (fun _ _ => rfl) _ (fun ω q h => ⟨h.2.2 0, hn ω q h 0⟩)
  · intro ω q h
    exact ⟨Set.finite_iUnion (fun j : {j : Fin r // j ≤ k} => h.2.2 (p j)),
      (hn ω q h (p k)).mono (sub_fst (q ∘ p) (le_refl k))⟩
  · intro z q
    simp only [fstArc, Function.comp_apply, tr, Equiv.coe_fn_mk, Set.image_iUnion]

private structure Cut (i j l : Fin r) where
  p : Equiv.Perm (Fin r)
  k : Fin r
  t : Fin r
  lt : k < t
  rot : ∀ a, p (finRotate r a) = finRotate r (p a)
  seeds : (p 0 = 0 ∧ p t = i) ∨ (p 0 = i ∧ p t = 0)
  ends : ∃ v, k < v ∧ ((p k = j ∧ p v = l) ∨ (p k = l ∧ p v = j))

private theorem cut_exists {i j l : Fin r} (hi : i ≠ 0) (hj : j ≠ l) : Nonempty (Cut i j l) := by
  obtain ⟨u,v,huv,he⟩ : ∃ u v : Fin r, u < v ∧ ((u = j ∧ v = l) ∨ (u = l ∧ v = j)) := by
    rcases lt_or_gt_of_ne hj with h|h
    · exact ⟨j,l,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨l,j,h,Or.inr ⟨rfl,rfl⟩⟩
  by_cases h : u < i
  · exact ⟨⟨Equiv.refl _,u,i,h,fun _ => rfl,Or.inl ⟨rfl,rfl⟩,v,huv,he⟩⟩
  have hi' := Fin.pos_iff_ne_zero.mpr hi
  have hui : i ≤ u := le_of_not_gt h
  have hu : u - i < -i := by
    rw [Fin.lt_def, Fin.sub_val_of_le hui, Fin.val_neg']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨⟨Equiv.addRight i,u-i,-i,hu,?_,Or.inr ⟨zero_add _,neg_add_cancel _⟩,v-i,?_,?_⟩⟩
  · intro a
    simp [finRotate_apply, add_right_comm]
  · rw [Fin.lt_def, Fin.sub_val_of_le hui, Fin.sub_val_of_le (hui.trans huv.le)]
    omega
  · simpa only [Equiv.coe_addRight, sub_add_cancel] using he

private theorem merge_le {A B U V : Shape} (hu : A ⊆ U) (hv : B ⊆ V) :
    mergeRate L A B ≤ mergeRate L U V := by
  refine le_trans ?_ (tsum_mono_subtype (fun x => ∑' y : V, J L x y) hu)
  exact tsum_le_tsum fun x => tsum_mono_subtype (J L x) hv

private theorem end_bound {i j l : Fin r} (c : Cut i j l) (q : Fin r → Shape) :
    mergeRate L (q j) (q l) ≤ mergeRate L (fstArc c.k (q ∘ c.p)) (sndArc c.k (q ∘ c.p)) := by
  obtain ⟨v,hv,h⟩ := c.ends
  have he := merge_le (L := L) (sub_fst (q ∘ c.p) (le_refl c.k)) (sub_snd (q ∘ c.p) hv)
  simp only [Function.comp_apply] at he
  rcases h with ⟨hj,hl⟩|⟨hl,hj⟩
  · rwa [hj,hl] at he
  · rwa [hj,hl,Auxiliary45.mergeRate_symm L (q l) (q j)] at he

omit [NeZero r] in
private theorem mark_prod (q : Fin r → Shape) (m : List (Fin r)) :
    (∏ h, size (q h) ^ markVector m h) = (m.map (fun h => size (q h))).prod := by
  induction m with
  | nil => simp [markVector]
  | cons a m ih =>
    unfold markVector at *
    have he (h : Fin r) : size (q h) ^ (if a = h then 1 else 0 : ℕ) =
        if a = h then size (q h) else 1 := by split <;> simp
    simp only [List.count_cons, beq_iff_eq, pow_add, he, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte, ih,
      List.map_cons, List.prod_cons, mul_comm]

private def extraScale (ζ : ℝ) (b : Bool) : ℝ := if b then ζ else 1

private theorem mark_bound {i j l : Fin r} (c : Cut i j l) (q : Fin r → Shape)
    (e : Option (Fin r)) {ζ : ℝ} (hz : 0 < ζ) :
    (∏ h, size (q h) ^ marks i e h) ≤ size (q (c.p 0)) * size (q (c.p c.t)) *
      (label e.isSome (Z ζ (fstArc c.k (q ∘ c.p))) (Z ζ (sndArc c.k (q ∘ c.p))) *
        ENNReal.ofReal (extraScale ζ e.isSome)) := by
  have hs : size (q (c.p 0)) * size (q (c.p c.t)) = size (q 0) * size (q i) := by
    rcases c.seeds with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h']
    · rw [h,h',mul_comm]
  rw [hs]
  cases e with
  | none => simp [marks, mark_prod, label, extraScale]
  | some a =>
    simp only [marks, Option.elim_some, mark_prod, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Option.isSome_some, label, extraScale, ↓reduceIte, ← mul_assoc]
    rw [mul_assoc (size (q 0) * size (q i))]
    apply mul_le_mul_right
    obtain ⟨u,rfl⟩ := c.p.surjective a
    rw [add_mul, Z, Z, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top]
    rcases le_or_gt u c.k with h|h
    · exact (ENat.toENNReal_le.2 (Set.encard_le_encard (sub_fst (q ∘ c.p) h))).trans le_self_add
    · exact (ENat.toENNReal_le.2 (Set.encard_le_encard (sub_snd (q ∘ c.p) h))).trans le_add_self

private def scale (L : ℕ) (β : ℝ≥0) (b : Bool) :=
  ENNReal.ofReal (flowG L β * chiReal L β) * ENNReal.ofReal (extraScale (zetaReal L β) b)

private def rawTerm (L : ℕ) (β : ℝ≥0) (t k : Fin r) (b : Bool) (q : Fin r → Shape) :=
  if 0 ∈ fstArc k q then
    (∑' (_v : q 0) (_w : q t) (u : (j : Fin r) → q j) (z : (j : Fin r) → q (finRotate r j)),
      (∏ j, J L (u j) (z j)) * wt L (ENNReal.ofReal (flowG L β * chiReal L β))
        (zetaReal L β) b (fstArc k q) (sndArc k q)) / size (fstArc k q)
  else 0

private def raw (L : ℕ) (β : ℝ≥0) (t k : Fin r) (b : Bool) :=
  ∫⁻ ω, ∑' q : {q : Fin r → Shape // (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
    rawTerm L β t k b q.val ∂percolationMeasure L β

private theorem raw_scale (hs : 0 < flowG L β * chiReal L β)
    (t k : Fin r) (b : Bool) (q : Fin r → Shape) :
    rawTerm L β t k b q * scale L β b =
      cycleWeight L q * (size (q 0) * size (q t) *
        (label b (Z (zetaReal L β) (fstArc k q)) (Z (zetaReal L β) (sndArc k q)) *
          ENNReal.ofReal (extraScale (zetaReal L β) b))) *
        mergeRate L (fstArc k q) (sndArc k q) * root (fstArc k q) 0 := by
  unfold rawTerm root
  split
  · have he := ENNReal.div_mul_cancel (b := mergeRate L (fstArc k q) (sndArc k q))
      (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
    simp only [ENNReal.tsum_mul_right, sum_edges, ENNReal.tsum_set_const, scale, wt, Y, div_eq_mul_inv, size]
    rw [div_eq_mul_inv] at he
    conv_rhs => lhs; rhs; rw [← he]
    ring
  · simp

private theorem raw_bound (hs : 0 < flowG L β * chiReal L β) (hz : 0 < zetaReal L β)
    {i j l : Fin r} (c : Cut i j l) (e : Option (Fin r)) :
    chord L β i e j l ≤ raw L β c.t c.k e.isSome * scale L β e.isSome := by
  refine (arc_root L β i e j l c.p c.k).trans ?_
  unfold raw
  rw [← lintegral_mul_const' _ _ (by unfold scale; finiteness)]
  refine lintegral_mono fun ω => ?_
  dsimp only
  let S : Set (Fin r → Shape) := {q | (∀ h, q h ∈ clusters ω) ∧ Function.Injective q}
  change row _ _ ω ≤ (∑' q : S, rawTerm L β c.t c.k e.isSome q.val) * _
  rw [tsum_subtype S (rawTerm L β c.t c.k e.isSome), ← ENNReal.tsum_mul_right,
      ← (c.p.symm.arrowCongr (Equiv.refl Shape)).tsum_eq]
  refine tsum_le_tsum fun q => ?_
  change (if good ω q then atom L i e j l q * root (fstArc c.k (q ∘ c.p)) 0 else 0) ≤
    S.indicator (rawTerm L β c.t c.k e.isSome) (q ∘ c.p) * _
  split
  next h =>
    have hmem : q ∘ c.p ∈ S := ⟨fun a => h.1 (c.p a), h.2.1.comp c.p.injective⟩
    have hw : cycleWeight L (q ∘ c.p) = cycleWeight L q := by
      simp only [cycleWeight, Function.comp_apply, c.rot]
      exact Equiv.prod_comp c.p (fun a => mergeRate L (q a) (q (finRotate r a)))
    rw [Set.indicator_of_mem hmem, raw_scale hs, hw]
    exact mul_le_mul_left (mul_le_mul (mul_le_mul_right (mark_bound c q e hz) _)
      (end_bound c q) zero_le zero_le) _
  exact zero_le

private def norm (L : ℕ) (β : ℝ≥0) (r : ℕ) (b : Bool) :=
  cycleUnitU L β r * extraScale (zetaReal L β) b

private theorem chord_control (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β)
    (hd : 0 < flowLambda L β) (hG : 0 < flowG L β)
    {i j l : Fin r} (c : Cut i j l) (e : Option (Fin r)) (hm : moment L β r e.isSome < ⊤)
    (he : raw L β c.t c.k e.isSome / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * switched L β c.t c.k e.isSome) :
    chord L β i e j l < ⊤ ∧
    (chord L β i e j l).toReal / (flowG L β * chiReal L β * norm L β r e.isSome) ≤
      2 * (flowLambda L β)⁻¹ * (moment L β r e.isSome).toReal := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hχ := chiReal_pos hb'
  have hs := mul_pos hG hχ
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hx : 0 < extraScale (zetaReal L β) e.isSome := by unfold extraScale; split <;> positivity
  have hraw := congrArg (· * ENNReal.ofReal (cycleUnitU L β r)) he
  rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top] at hraw
  have h := raw_bound hs hz c e
  rw [hraw] at h
  have h' := h.trans (mul_le_mul_left (mul_le_mul_left
    (mul_le_mul_right (switched_le hb hn e.isSome c.lt) _) _) _)
  unfold scale at h'
  have hfin := h'.trans_lt (by finiteness)
  refine ⟨hfin, (div_le_iff₀ (mul_pos hs (mul_pos hu hx))).mpr ?_⟩
  have ht := ENNReal.toReal_mono (by finiteness) h'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_ofReal hu.le, ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal hs.le,
    ENNReal.toReal_ofNat] at ht
  exact ht.trans_eq (by ring)

private theorem stopped (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → 1 ≤ L ∧ 0 < β ∧ 0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧
          c * flowLambda L β ≤ flowG L β := by
  obtain ⟨c,hc,N,hN⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  refine ⟨c,hc,max N (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T H β hβ hs ht
  have h1 : 1 ≤ L := by omega
  obtain ⟨hd,hd'⟩ := Auxiliary242.lambda_le_one h1 (by omega) H hβ hs ht
  obtain ⟨x,hx,hx',he⟩ := Auxiliary269.exists_entry_time h1 hβ hs
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hx0 : 0 ≤ x := by linarith
  have hxc : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hx0]
    exact (ENNReal.ofReal_le_ofReal hx').trans_lt hβ'
  have he' : flowTime L x.toNNReal = entryS0 L := by rwa [Real.coe_toNNReal _ hx0]
  have hg := (hN L (by omega) T H x.toNNReal hxc he' β hβ hs ht).2.2
  refine ⟨h1, NNReal.coe_pos.mp (by linarith), hd, hd', ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hg
  simpa using Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num : (0.287 : ℝ) ≤ 1)

private theorem clock_pos (hL : 1 ≤ L) (hb : 0 < β) (hG : 0 < flowG L β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < clockScale L β := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hJ := entryJ_pos hL
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hb) hJ))
  unfold clockScale switchingFactor
  positivity

end
end Auxiliary367

open Auxiliary367 in
/-- Conditional on collapse, triple contact and joining-pair moments. -/
theorem cycle_generator_chord_bound_of_inputs
    (h_two_seeded_cycle_switching :
      ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0)
        (_ : 0 < β) (_ : (β : ℝ≥0∞) < criticalIntensity L)
        (r : ℕ) (_inst : NeZero r) (_ : 2 ≤ r) (i : Fin r) (_ : i ≠ 0)
        (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
          (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
        (_ : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)),
        ∀ k a : Fin r, a ≤ k → k < i →
        let Site := Fin 6 → ℤ
        let last := Fin.rev (0 : Fin r)
        let cycle :=
          (∫⁻ ω, ∑' q : {q : Fin r → Set Site //
              (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
            let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
            let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
            if 0 ∈ A then
              (∑' (v : q.val a) (w : q.val i)
                  (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
                let opened (e : Bond) :=
                  if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
                let x (j : Fin 2) : Site := if j = 0 then u k else z last
                let y (j : Fin 2) : Site := if j = 0 then z k else u last
                (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
                  g opened A H v w x y) / (A.encard : ℝ≥0∞)
            else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
        let contacts := fun
            (f : (Bond → Bool) → Set Site → Set Site →
              Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
              ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A H v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let nχ := flowG L β * chiReal L β /
          (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let count (ω : Bond → Bool) (p q m : Site) :=
          ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
        cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
          ENNReal.ofReal (nχ ^ (r - 2))⁻¹ *
            ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
            ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) *
            ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
            ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
            g ω A H v w x y))
    (h_triple_contact_pair_moments :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let d := flowLambda L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)) ∧
            pair (fun A B => Y A B ^ j) ≤ ENNReal.ofReal (Cj * d ^ (1 + 1/500 : ℝ)))
    (h_joining_pair_moments_and_power_tails :
      ∀ (q : ℝ) (_ : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let d := flowLambda L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := G * χ / a
            let single (F : ℝ≥0∞ → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) *
                    ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                      ENNReal.ofReal (interaction L (x.1 - u.1)) *
                        ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
                  ENNReal.ofReal (G * χ ^ 2)
            pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
            pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
            single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
            (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
              (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
                Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
                (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
              (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
                (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
              let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
                1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
              (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
                Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ κ₀ c : ℝ, 0 < κ₀ ∧ 0 < c ∧ κ₀ = (1 / 250 : ℝ) / 8 ∧ c = κ₀ / 16 ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let Z := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
        let ζ := zetaReal L β
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / aβ
        let twoContact := fun (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
            (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (rootBracket L β fun ω A =>
            ∑' B : {B : clusters ω // (B : Set (Fin 6 → ℤ)) ≠ A},
              (A.encard : ℝ≥0∞) *
              ∑' v : (B : Set (Fin 6 → ℤ)),
                ∑' x : A, ∑' y : (B : Set (Fin 6 → ℤ)),
                  ∑' x' : A, ∑' y' : (B : Set (Fin 6 → ℤ)),
                    ENNReal.ofReal (interaction L ((y : Fin 6 → ℤ) - x)) *
                    ENNReal.ofReal (interaction L ((y' : Fin 6 → ℤ) - x')) * F ω A B y y' v) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let poly := fun (ω : Bond → Bool) (y y' v : Fin 6 → ℤ) =>
          (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / nχ) ^ (r - 2)
        ∀ (i : Fin r), i ≠ 0 →
        ∀ extra : Option (Fin r),
        let a := extra.elim (markVector [0, i]) (fun l => markVector [0, i, l])
        let Fsum := fun (f : (Fin r → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
          rootBracket L β fun ω K =>
            ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
              (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
              cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ))) *
                (∏ l, ((A.val l).card : ℝ≥0∞) ^ a l) * f A.val
        let norm := cycleUnitU L β r * (if extra.isSome then ζ else 1)
        let Y := fun A H : Set (Fin 6 → ℤ) => mergeRate L A H / ENNReal.ofReal (G * χ)
        let pairY2 := (rootBracket L β fun ω A =>
          ∑' H : {H : clusters ω // (H : Set (Fin 6 → ℤ)) ≠ A},
          (A.encard : ℝ≥0∞) * ((H : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            mergeRate L A H * Y A H ^ 2) / ENNReal.ofReal (G * χ ^ 2)
        let moment := twoContact (fun ω A H y y' v =>
          ENNReal.ofReal (poly ω y y' v * (if extra.isSome then Z A + Z H else 1)) * Y A H)
        let α := κ₀ / (16 * (r : ℝ))
        ∀ (j l : Fin r), j ≠ l →
          let chord := Fsum (fun A => mergeRate L (A j) (A l))
          pairY2 < ⊤ ∧ moment < ⊤ ∧ chord < ⊤ ∧
          chord.toReal / (G * χ * norm) ≤ C * lam⁻¹ * moment.toReal ∧
          lam⁻¹ * moment.toReal ≤ C * lam ^ (-(r : ℝ) * α - 1) * pairY2.toReal + C * lam ∧
          chord.toReal / (G * χ * norm) ≤ C * lam ^ c := by
  refine ⟨kappa,kappa/16,by norm_num [kappa],by norm_num [kappa],rfl,rfl,?_⟩
  intro M
  have ha : 0 < alpha r := by unfold alpha kappa; positivity
  obtain ⟨m,hm⟩ := exists_nat_ge (3 / alpha r)
  have hm' : 3 ≤ alpha r * m := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hm
  obtain ⟨c,hc,N₀,h₀⟩ := stopped δ M c₀ K K' hc₀ hc₀1
  obtain ⟨P,hP,hp⟩ := h_triple_contact_pair_moments δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨D,hD,N₁,h₁⟩ := hp 4 (by decide)
  obtain ⟨C,hC,hq⟩ := h_joining_pair_moments_and_power_tails (((r+m)*2 : ℕ) : ℝ)
    (by positivity) δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨_,_,N₂,h₂⟩ := hq 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  refine ⟨1,one_pos,?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨bound r P C D c,bound_pos r hP hC hD hc,max N₀ (max N₁ N₂),?_⟩
  intro L hL T H β hβ hs ht
  obtain ⟨hL1,hb,hd,hd1,hg⟩ := h₀ L (by omega) T H.1 β hβ hs ht
  have hG := (mul_pos hc hd).trans_le hg
  have hn := clock_pos hL1 hb hG hβ
  obtain ⟨hp₂,hp₄⟩ := h₁ L (by omega) T H.1 β hβ hs ht
  obtain ⟨hz,_,hsingle,_⟩ := h₂ L (by omega) T H.1 β hβ hs ht
  simp only [ENNReal.rpow_natCast] at hz hsingle
  intro lam G χ Z ζ aβ nχ twoContact poly i hi extra a Fsum norm Y pairY2 moment α j l hj
  obtain ⟨cut⟩ := cut_exists hi hj
  have hi' : cut.t ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) cut.lt)
  have he : raw L β cut.t cut.k extra.isSome / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * switched L β cut.t cut.k extra.isSome := by
    have h := h_two_seeded_cycle_switching L hL1 β hb hβ r inferInstance hr cut.t hi'
      (fun _ A B _ _ _ _ => wt L (ENNReal.ofReal (G * χ)) ζ extra.isSome A B)
      (fun _ _ _ _ _ _ => measurable_const) cut.k 0 (Fin.zero_le _) cut.lt
    dsimp only at h
    have hn' := hn
    unfold clockScale switchingFactor at hn'
    simp only [ENNReal.ofReal_inv_of_pos (pow_pos hn' (r-2))] at h
    exact h
  obtain ⟨hf,hmf,hB,hmid,hend⟩ := controlled hr hβ hn extra.isSome hP hC hD hc hd hd1 hg hm'
    (by rw [pairSq_eq]; exact hp₂) hp₄ hz hsingle
  obtain ⟨hcf,hch⟩ := chord_control hβ hn hd hG cut extra hmf he
  exact ⟨hf,hmf,hcf,hch.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr hd.le)) ENNReal.toReal_nonneg),
    hmid,hch.trans hend⟩

end Z6
