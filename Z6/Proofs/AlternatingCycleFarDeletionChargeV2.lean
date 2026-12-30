module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.CappedClosingCycleParityBoundAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Foundations.TreeGraphBounds

/-!
# Far deletion on an alternating cycle

A lost label gives a path through a far set. Lost volume is charged by summing that test with one
additional label. The separated path intersection input bounds the two parts of each charge after
normalization.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2912

open TreeWitnesses (Site openGraph)
open Auxiliary457 (alt altEff Tup Env)
noncomputable section

private noncomputable def exposure_contact_weight (L : ℕ) (g : ContactGraph)
    (ℓ : Fin g.m → Site × Site)
    (A : Fin g.n → Finset Site) : ℝ≥0∞ :=
  ∏ i, if (ℓ i).1 ∈ A (g.ends i).1 ∧ (ℓ i).2 ∈ A (g.ends i).2 then
    ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1)) else 0

private theorem exposure_unit_test_labels (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (law : Auxiliary576.Law (Fin g.n)) (hLaw : ∀ A, MeasurableSet {ω | law ω A})
    (η : Auxiliary576.Sample (Fin g.n) → (Fin g.n → Finset Site) →
      Fin g.n → Bond → Bool) (a : Fin g.n → ℕ) :
    exposureSum L β g root law η a (fun _ _ _ _ => 1) =
      ∑' ℓ, Auxiliary576.atomSum L β law (fun A => exposure_contact_weight L g ℓ A *
        (if (0 : Site) ∈ A root then (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A root).card else 0)) := by
  let marks (A : Fin g.n → Finset Site) : ℝ≥0∞ :=
    if (0 : Site) ∈ A root then (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A root).card else 0
  have hContact (A : Fin g.n → Finset Site) :
      (∑' ℓ, exposure_contact_weight L g ℓ A) =
        ∏ e, mergeRate L (A (g.ends e).1)
          (A (g.ends e).2) := by
    have h := Auxiliary164.label_identity L g (fun _ => 0) (fun _ _ => false) A (fun _ => 1)
    simp only [labelledWeight, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one,
      mul_one, tsum_fintype, Fintype.sum_unique, pow_zero] at h
    exact h
  unfold exposureSum Auxiliary576.atomSum
  have h (A : Fin g.n → Finset Site) (ω : Auxiliary576.Sample (Fin g.n)) :
      (if law ω A ∧ (0 : Site) ∈ A root then
        labelledWeight L g a (fun _ _ _ _ => 1) (η ω A) A / (A root).card else 0) =
      {ω | law ω A}.indicator (fun _ => (∑' ℓ, exposure_contact_weight L g ℓ A) * marks A) ω := by
    rw [hContact]
    by_cases h' : law ω A
    · simp only [h', true_and, Set.indicator_of_mem (show ω ∈ {ω | law ω A} from h'),
        marks]
      split_ifs
      · rw [Auxiliary164.label_identity, mul_one, mul_div_assoc]
      · exact (mul_zero _).symm
    · simp [h']
  simp_rw [h]
  rw [lintegral_tsum (fun A => (measurable_const.indicator (hLaw A)).aemeasurable), tsum_comm]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (hLaw A), ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ℓ => ?_
  change (exposure_contact_weight L g ℓ A * marks A) * _ = _ * (exposure_contact_weight L g ℓ A * marks A)
  exact mul_comm _ _

private theorem alternating_mass_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (root : Fin (ContactGraph.cycle k).n)
    (a : Fin (ContactGraph.cycle k).n → ℕ) :
    let g := ContactGraph.cycle k
    exposureSum L β g root
      (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
        else ω (some i)) a (fun _ _ _ _ => 1) < ⊤ := by
  intro g
  let I := Fin g.n
  let evenPos (i : I) : Prop := g.odd i = false
  let remove (A : I → Finset Site) (i : I) :=
    if g.odd i then g.evenNeighbourUnion A i else ∅
  let full (_ : I → Finset Site) (_ : I) := (∅ : Finset Site)
  let avoid (B : Subtype evenPos → Finset Site) (i : {j // ¬ evenPos j}) :=
    g.evenNeighbourUnion (fun j => if hj : evenPos j then B ⟨j, hj⟩ else ∅) i.val
  let a' (i : I) := a i + if i = root then 1 else 0
  have hLaw : (fun (ω : Auxiliary576.Sample I) (A : I → Finset Site) =>
      (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
      ∀ i, g.odd i = true →
        (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))) =
      Auxiliary576.separateLaw remove := by
    funext ω A
    apply propext
    change _ ↔ ∀ i, (A i : Set Site) ∈ clustersOff (remove A i) (ω (some i))
    constructor
    · rintro ⟨he, ho⟩ i
      cases hi : g.odd i
      · simpa only [remove, hi, Bool.false_eq_true, ite_false, Auxiliary576.off_empty] using he i hi
      · simpa only [remove, hi, ite_true] using ho i hi
    · intro h
      constructor
      · intro i hi
        simpa only [remove, hi, Bool.false_eq_true, ite_false, Auxiliary576.off_empty] using h i
      · intro i hi
        simpa only [remove, hi, ite_true] using h i
  rw [hLaw]
  refine lt_of_le_of_lt ?_ (Auxiliary164.raw_finite hβ g root a'
    (Auxiliary164.conn_of_hg g (.inl ⟨k, rfl⟩)) (Auxiliary576.separateLaw full)
      (fun ω _ i => ω (some i)) ∅ ?_)
  · rw [exposure_unit_test_labels L β g root _ (Auxiliary576.meas_separate remove),
      exposure_unit_test_labels L β g root _ (Auxiliary576.meas_separate full)]
    refine tsum_le_tsum fun ℓ => ?_
    -- One extra root mark cancels the root divisor on the dominating law.
    let w (A : I → Finset Site) : ℝ≥0∞ :=
      exposure_contact_weight L g ℓ A *
        (if (0 : Site) ∈ A root then ∏ i, ((A i).card : ℝ≥0∞) ^ a i else 0)
    have hw : Monotone w := by
      intro A B hab
      apply mul_le_mul'
      · apply Finset.prod_le_prod
        intro i _
        split_ifs with ha hb hb
        · rfl
        · exact (hb ⟨hab _ ha.1, hab _ ha.2⟩).elim
        · exact zero_le
        · rfl
      · split_ifs with ha hb hb
        · exact Finset.prod_le_prod fun i _ => by
            gcongr
            exact hab i
        · exact (hb (hab root ha)).elim
        · exact zero_le
        · rfl
    have hroot (A : I → Finset Site) (hA : w A ≠ 0) (i : I) : (ℓ i).1 ∈ A i := by
      by_contra hi
      apply hA
      unfold w exposure_contact_weight
      let j : Fin g.m := i
      have hj : (ℓ j).1 ∉ A (g.ends j).1 := hi
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
    have hcompare : Auxiliary576.atomSum L β (Auxiliary576.separateLaw remove) w ≤
        Auxiliary576.atomSum L β (Auxiliary576.separateLaw full) w := by
      apply Auxiliary576.separate_le_full hβ evenPos (fun i => (ℓ i).1) avoid remove _ _ w hw hroot
      · intro A i
        simp [remove, evenPos, i.2]
      · intro A i
        have hi : g.odd i = true := Bool.eq_true_of_ne_false i.2
        simp only [remove, hi, ite_true, avoid, ContactGraph.evenNeighbourUnion]
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hj' : evenPos j := (Finset.mem_filter.mp hj).2.1
        rw [dite_eq_left hj']
    refine le_trans ?_ (le_trans hcompare ?_)
    · unfold Auxiliary576.atomSum
      refine tsum_le_tsum fun A => mul_le_mul_right (mul_le_mul_right ?_ _) _
      dsimp only [w]
      split_ifs with hA
      · rw [div_eq_mul_inv]
        refine mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr ?_)
        exact_mod_cast Finset.card_pos.mpr ⟨0, hA⟩
      · exact le_rfl
    · unfold Auxiliary576.atomSum
      refine tsum_le_tsum fun A => mul_le_mul_right (mul_le_mul_right (le_of_eq ?_) _) _
      dsimp only [w, a']
      split_ifs with hA
      · have hc : (0 : ℝ≥0∞) < (A root).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨0, hA⟩
        rw [show (∏ i : I, ((A i).card : ℝ≥0∞) ^ (a i + if i = root then 1 else 0)) =
            (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * (A root).card by
          simp only [pow_add, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_eq_single root]
          · simp
          · intro i _ hi
            simp [hi]
          · simp]
        rw [ENNReal.mul_div_cancel_right hc.ne' (ENNReal.natCast_ne_top _)]
      · rfl
  · intro ω A h
    exact ⟨fun i hi => (Finset.notMem_empty i hi).elim,
      fun i _ => by simpa only [Finset.biUnion_empty] using h i⟩

abbrev Config := Bond → Bool

private abbrev hit (η : Config) (V B : Finset Site) : Prop :=
  ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ B, ∃ p : (openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support

private def test (η : Config) (V B : Finset Site) : ℝ≥0∞ :=
  if hit η V B then 1 else 0

private theorem meas_test (V B : Finset Site) : Measurable fun η => test η V B := by
  apply Measurable.ite _ measurable_const measurable_const
  unfold hit
  simp only [Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter
      (MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter ?_))
  let G : SimpleGraph Site := ⊤
  have : Countable (G.Walk x y) := SimpleGraph.Walk.support_injective.countable
  have heq : {η : Config | ∃ p : (openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support} =
      ⋃ p : G.Walk x y, {η : Config | (p.IsPath ∧ z ∈ p.support) ∧
        ∀ e ∈ p.edges, e ∈ (openGraph η).edgeSet} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨p,hp,hz⟩
      let q := p.transfer G (fun _ he => SimpleGraph.edgeSet_mono
        (show openGraph η ≤ G from le_top) (p.edges_subset_edgeSet he))
      refine ⟨q, ⟨hp.transfer _, by simpa only [q, SimpleGraph.Walk.support_transfer]⟩, ?_⟩
      simpa only [q, SimpleGraph.Walk.edges_transfer] using (fun _ he => p.edges_subset_edgeSet he)
    · rintro ⟨p,⟨hp,hz⟩,he⟩
      exact ⟨p.transfer _ he, hp.transfer _, by simpa only [SimpleGraph.Walk.support_transfer]⟩
  rw [heq]
  refine MeasurableSet.iUnion fun p => ?_
  rw [Set.ofPred_and]
  refine (MeasurableSet.const _).inter ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun e => ?_
  by_cases he : e ∈ p.edges
  · simp only [he, true_implies]
    induction e using Sym2.inductionOn with
    | _ a b =>
      change MeasurableSet {ω : Config | TreeWitnesses.adj ω a b}
      unfold TreeWitnesses.adj
      rw [Set.ofPred_exists]
      refine MeasurableSet.iUnion fun hab => ?_
      let e : Bond := ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hab⟩
      change MeasurableSet ((fun ω : Config => ω e) ⁻¹' ({true} : Set Bool))
      exact (measurable_pi_apply e) (measurableSet_singleton true)
  · simp [he]

private theorem lost_hit {ι : Type} {A : ι → Finset Site} {s : Finset ι}
    {U D V : Finset Site} {η : Config} {x y : Site}
    (hD : ∀ z ∈ D, z ∉ U → ∃ i ∈ s, z ∈ A i)
    (hx : x ∈ V) (hy : y ∈ V) (hb : y ∈ clusterOff U η x) (hh : y ∉ clusterOff D η x) :
    1 ≤ ∑ i ∈ s, test η V (A i) := by
  have hr : (openGraph (closeAt U η)).Reachable x y :=
    (SimpleGraph.reachable_iff_reflTransGen x y).2 hb.2
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hd : ∃ z ∈ p.support, z ∈ D := by
    by_contra! ha
    have h := Auxiliary227.chain_witness (ω := closeAt U η) (a := x) (b := y)
      p.isChain_adj_support ha (by rw [← p.cons_tail_support]; rfl)
      (by rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support])
    exact hh ⟨ha x p.start_mem_support, h.2 η fun e he =>
      Bool.le_iff_imp.mp (Auxiliary13.closeAt_le U η e) (h.1 e he)⟩
  obtain ⟨z,hz,hzd⟩ := hd
  have hzu : z ∉ U := Auxiliary227.not_mem_of_mem_cluster_closeAt' hb.1
    ((SimpleGraph.reachable_iff_reflTransGen x z).1 (p.takeUntil z hz).reachable)
  obtain ⟨i,hi,hzi⟩ := hD z hzd hzu
  have hle : openGraph (closeAt U η) ≤ openGraph η :=
    fun _ _ h => Auxiliary227.adj_mono (Auxiliary13.closeAt_le _ _) h
  have hi' : hit η V (A i) :=
    ⟨x,hx,y,hy,z,hzi,p.transfer _ (fun _ he => SimpleGraph.edgeSet_mono hle
      (p.edges_subset_edgeSet he)), hp.transfer _, by simpa only [SimpleGraph.Walk.support_transfer]⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => test η V (A i))
    (fun _ _ => zero_le) hi)
  exact le_of_eq (ite_eq_left hi').symm

private theorem volume_charge {ι : Type} {A : ι → Finset Site} {s : Finset ι}
    {U D V W : Finset Site} {η : Config} {x : Site} {m : ℝ}
    (hD : ∀ z ∈ D, z ∉ U → ∃ i ∈ s, z ∈ A i)
    (hx : x ∈ V) (hW : clusterOff U η x ⊆ W)
    (hb : ENNReal.ofReal (2 * m) ≤ ((clusterOff U η x).encard : ℝ≥0∞))
    (hh : ((clusterOff D η x).encard : ℝ≥0∞) < ENNReal.ofReal m) :
    1 ≤ ∑ i ∈ s, ENNReal.ofReal m⁻¹ * ∑ w ∈ W, test η (insert w V) (A i) := by
  let B := clusterOff U η x
  let H := clusterOff D η x
  let lost := W.filter fun w => w ∈ B ∧ w ∉ H
  have hm := ENNReal.ofReal_pos.mp (zero_le.trans_lt hh)
  have hcard : ENNReal.ofReal m ≤ (lost.card : ℝ≥0∞) := by
    have hs : B ⊆ H ∪ (lost : Set Site) := fun w hw =>
      or_iff_not_imp_left.mpr fun hn => Finset.mem_filter.mpr ⟨hW hw, hw, hn⟩
    have hu := ENat.toENNReal_le.mpr
      ((Set.encard_le_encard hs).trans (Set.encard_union_le ..))
    rw [ENat.toENNReal_add, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hu
    rw [two_mul, ENNReal.ofReal_add hm.le hm.le] at hb
    exact le_of_not_gt fun ht => (ENNReal.add_lt_add hh ht).not_ge (hb.trans hu)
  rw [← Finset.mul_sum, Finset.sum_comm, ENNReal.ofReal_inv_of_pos hm]
  calc
    1 = (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal m :=
      (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      apply mul_le_mul_right _ _
      refine hcard.trans ?_
      calc
        _ = ∑ _w ∈ lost, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ w ∈ lost, ∑ i ∈ s, test η (insert w V) (A i) := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨_,hw',hn⟩ := Finset.mem_filter.mp hw
          exact lost_hit hD (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self ..) hw' hn
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

private theorem pointwise {ι : Type} {A : ι → Finset Site} {s : Finset ι}
    {U D V W : Finset Site} {η : Config} {x : Site} {m : ℝ}
    (hD : ∀ z ∈ D, z ∉ U → ∃ i ∈ s, z ∈ A i)
    (hx : x ∈ V) (hW : clusterOff U η x ⊆ W) :
    (if (V : Set Site) ⊆ clusterOff U η x ∧
        ENNReal.ofReal (2 * m) ≤ ((clusterOff U η x).encard : ℝ≥0∞) ∧
        (¬ (V : Set Site) ⊆ clusterOff D η x ∨
          ((clusterOff D η x).encard : ℝ≥0∞) < ENNReal.ofReal m) then 1 else 0) ≤
    ∑ i ∈ s, (test η V (A i) + ENNReal.ofReal m⁻¹ * ∑ w ∈ W, test η (insert w V) (A i)) := by
  rw [Finset.sum_add_distrib]
  split_ifs with h
  · rcases h with ⟨hv,hb,hl|hh⟩
    · obtain ⟨y,hy,hn⟩ := Set.not_subset.mp hl
      exact (lost_hit hD hx hy (hv hy) hn).trans le_self_add
    · exact (volume_charge hD hx hW hb hh).trans le_add_self
  · exact zero_le

variable {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {a : Fin g.n → ℕ} {r : Fin g.n}

private abbrev raw (L : ℕ) (β : ℝ≥0) (r : Fin g.n) (F : LabelledTest g a) :=
  exposureSum L β g r (alt g) (altEff g) a F

private def measurableTest (F : LabelledTest g a) : Prop :=
  ∀ A ℓ v, Measurable fun ω => F (altEff g ω A) A ℓ v

private theorem raw_add (L : ℕ) (β : ℝ≥0) (r : Fin g.n)
    (F G : LabelledTest g a) (hm : measurableTest F) :
    raw L β r (fun e A ℓ v => F e A ℓ v + G e A ℓ v) =
      raw L β r F + raw L β r G := by
  unfold raw exposureSum
  rw [← lintegral_add_left]
  · refine lintegral_congr fun ω => ?_
    rw [← tsum_add]
    refine tsum_congr fun A => ?_
    split_ifs
    · rw [ENNReal.div_add_div_same]
      simp only [labelledWeight, mul_add, tsum_add]
    · simp
  · refine Measurable.tsum fun A => ?_
    have ht : Measurable (fun ω => labelledWeight L g a F (altEff g ω A) A / (A r).card) :=
      (Measurable.tsum fun ℓ => Measurable.tsum fun v =>
        measurable_const.mul (hm A ℓ v)).div measurable_const
    have hs : MeasurableSet {ω | alt g ω A ∧ (0 : Site) ∈ A r} :=
      (Auxiliary457.meas_alt A).inter (MeasurableSet.const _)
    convert ht.indicator hs using 1
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> rfl

private theorem raw_sum {ι : Type} (L : ℕ) (β : ℝ≥0) (r : Fin g.n)
    (F : ι → LabelledTest g a) (hm : ∀ i, measurableTest (F i)) (s : Finset ι) :
    raw L β r (fun e A ℓ v => ∑ i ∈ s, F i e A ℓ v) = ∑ i ∈ s, raw L β r (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [raw, exposureSum, labelledWeight]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [raw_add L β r _ _ (hm i), ih]

private theorem raw_extra (L : ℕ) (β : ℝ≥0) (r j : Fin g.n) (a : Fin g.n → ℕ)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    raw (a := a) L β r (fun _ A _ _ => c * (A j).card) =
      c * raw (a := fun i => a i + if i = j then 1 else 0) L β r (fun _ _ _ _ => 1) := by
  unfold raw exposureSum
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  split_ifs
  · rw [Auxiliary164.label_identity, Auxiliary164.label_identity, ← mul_div_assoc]
    have he : (∏ i, ((A i).card : ℝ≥0∞) ^ (a i + if i = j then 1 else 0)) =
        (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * (A j).card := by
      simp only [pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [he]
    congr 1
    ac_rfl
  · simp

private theorem raw_finite {k : ℕ} (hg : g = ContactGraph.cycle k)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (r j : Fin g.n)
    (F : LabelledTest g a) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hF : ∀ η A ℓ v, F η A ℓ v ≤ 1 + c * (A j).card) :
    raw L β r F ≠ ⊤ := by
  subst g
  refine lt_top_iff_ne_top.mp (lt_of_le_of_lt
    (Auxiliary164.exposure_mono L β _ r _ _ a F (fun _ A _ _ => 1 + c * (A j).card) hF) ?_)
  change raw (a := a) L β r (fun _ A _ _ => 1 + c * (A j).card) < ⊤
  rw [raw_add L β r (a := a) (fun _ _ _ _ => 1) (fun _ A _ _ => c * (A j).card)
      (fun _ _ _ => measurable_const), raw_extra _ _ _ _ _ _ hc]
  exact ENNReal.add_lt_top.mpr ⟨alternating_mass_finite hb k r a,
    ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (alternating_mass_finite hb k r _)⟩

private theorem raw_le {j : Fin g.n} (hj : g.odd j = true)
    (e : Fin g.m) (he : (g.ends e).2 = j) (F G : LabelledTest g a)
    (h : ∀ η A ℓ v, cluster (η j) (ℓ e).2 ⊆ (A j : Set Site) → F η A ℓ v ≤ G η A ℓ v) :
    raw L β r F ≤ raw L β r G := by
  apply lintegral_mono
  intro ω
  refine tsum_le_tsum fun A => ?_
  split_ifs with hA
  · apply ENNReal.div_le_div_right
    refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => ?_
    by_cases hl : (ℓ e).2 ∈ A (g.ends e).2
    · apply mul_le_mul_right _ _
      apply h
      rw [he] at hl
      obtain ⟨x, _, hx⟩ := hA.1.2 j hj
      simp only [altEff, hj, ite_true]
      rw [hx, cluster_eq_of_mem (show (ℓ e).2 ∈ cluster _ x from hx ▸ hl)]
    · have hz : (∏ i, if (ℓ i).1 ∈ A (g.ends i).1 ∧ (ℓ i).2 ∈ A (g.ends i).2 then
          ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (by simp [hl])
      rw [hz, zero_mul, zero_mul, zero_mul]
  · exact le_rfl

private theorem bound {k : ℕ} (hg : g = ContactGraph.cycle k)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (r j : Fin g.n) (hj : g.odd j = true)
    (e : Fin g.m) (he : (g.ends e).2 = j) (a : Fin g.n → ℕ)
    (s : Finset (Fin g.n)) (U : Tup g → Finset Site)
    (hd : ∀ A z, z ∈ g.evenUnion A → z ∉ U A → ∃ i ∈ s, z ∈ A i)
    (V : (Fin g.m → Site × Site) → ((i : Fin g.n) → Fin (a i) → Site) → Finset Site)
    (hv : ∀ ℓ v, (ℓ e).2 ∈ V ℓ v) (m c R : ℝ) (hc : c = m⁻¹) :
    let F : Fin g.n → LabelledTest g a := fun i η A ℓ v => test (η j) (V ℓ v) (A i)
    let G : Fin g.n → LabelledTest g a := fun i η A ℓ v =>
      ENNReal.ofReal c * ∑ w ∈ A j, test (η j) (insert w (V ℓ v)) (A i)
    let Q : Fin g.n → LabelledTest g a := fun i η A ℓ v => F i η A ℓ v + G i η A ℓ v
    let H : LabelledTest g a := fun η A ℓ v =>
      let B := clusterOff (U A) (η j) (ℓ e).2
      let D := clusterOff (g.evenUnion A) (η j) (ℓ e).2
      if (V ℓ v : Set Site) ⊆ B ∧ ENNReal.ofReal (2 * m) ≤ (B.encard : ℝ≥0∞) ∧
          (¬ (V ℓ v : Set Site) ⊆ D ∨ (D.encard : ℝ≥0∞) < ENNReal.ofReal m)
      then 1 else 0
    (∀ i ∈ s, exposureIe L β g r a (F i) ≤ R ∧ exposureIe L β g r a (G i) ≤ R) →
    exposureIe L β g r a H ≤ ∑ i ∈ s, exposureIe L β g r a (Q i) ∧
      ∀ i ∈ s, exposureIe L β g r a (Q i) ≤ 2 * R := by
  subst c
  intro F G Q H h
  have hm (A : Tup g) : Measurable fun ω => altEff g ω A j := by
    simp only [altEff, hj, ite_true]
    exact (measurable_closeAt _).comp (measurable_pi_apply _)
  have hF (i) : measurableTest (F i) := fun A ℓ v => (meas_test _ _).comp (hm A)
  have hQ (i) : measurableTest (Q i) := by
    intro A ℓ v
    exact (hF i A ℓ v).add (measurable_const.mul
      (Finset.measurable_fun_sum _ fun _ _ => (meas_test _ _).comp (hm A)))
  have hf (i) : raw L β r (Q i) ≠ ⊤ := by
    apply raw_finite hg hb r j _ (ENNReal.ofReal m⁻¹) ENNReal.ofReal_ne_top
    intro η A ℓ v
    apply add_le_add
    · unfold F test
      split <;> simp
    · apply mul_le_mul_right _ _
      exact (Finset.sum_le_sum (s := A j) (g := fun _ => (1 : ℝ≥0∞))
        (fun _ _ => by unfold test; split <;> simp)).trans (by simp)
  constructor
  · have hraw : raw L β r H ≤ ∑ i ∈ s, raw L β r (Q i) := by
      rw [← raw_sum _ _ _ Q hQ]
      apply raw_le hj e he
      intro η A ℓ v ha
      exact pointwise (hd A) (hv ℓ v) (fun _ hy => ha (Auxiliary13.mem_cluster_of_closeAt hy.2))
    have hf' := fun i (_ : i ∈ s) => hf i
    have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf') hraw
    rw [ENNReal.toReal_sum hf'] at hreal
    have hdiv := div_le_div_of_nonneg_right hreal (Auxiliary164.exposureUnit_nonneg hb g a)
    rw [Finset.sum_div] at hdiv
    exact hdiv
  · intro i hi
    have heq : raw L β r (Q i) = raw L β r (F i) + raw L β r (G i) :=
      raw_add L β r _ _ (hF i)
    have hfin := hf i
    rw [heq, ENNReal.add_ne_top] at hfin
    change (raw L β r (Q i)).toReal / exposureUnit L β g a ≤ _
    rw [heq, ENNReal.toReal_add hfin.1 hfin.2, add_div, two_mul]
    exact add_le_add (h i hi).1 (h i hi).2

end
end Auxiliary2912

theorem alternating_cycle_far_deletion_charge_of_inputs_v2
    (h_alternating_cycle_separated_path_intersection : ∀ (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ : 0 < γ) (hγmax : γ ≤ 1 / 100) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        let arc := fun (i j : Fin g.n) => ((j.val + 2 * k) - i.val) % (2 * k)
        let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
        let hit := fun (η : Bond → Bool) (V B : Finset (Fin 6 → ℤ)) =>
          ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ B, onPath η x y z
        let labels := fun (i : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (p : Fin g.n) → Fin (a p) → Fin 6 → ℤ) =>
          insert (ℓ ((finRotate (2 * k)).symm i)).2
            (insert (ℓ i).1 (Finset.univ.image (v i)))
        ∀ (j l : Fin g.n), g.odd j = true → g.odd l = false →
          449 ≤ arc j l / 2 → 449 ≤ arc l j / 2 →
        (exposureIe L β g root a (fun η A ℓ v =>
          if hit (η j) (labels j ℓ v) (A l) then 1 else 0) ≤
          C * lam ^ (2 / 5 - 22 * γ)) ∧
        (exposureIe L β g root a (fun η A ℓ v =>
          ENNReal.ofReal (lam ^ (-γ) / zetaReal L β) *
            ∑ w ∈ A j, if hit (η j) (insert w (labels j ℓ v)) (A l) then 1 else 0) ≤
          C * lam ^ (2 / 5 - 22 * γ)))
    (k : ℕ) (hk : 2700 ≤ 2 * k) (γ : ℝ) (hγ : 0 < γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
        let cTrace : ℝ := 2e-6
        let γstar : ℝ := min cTrace (min (cPath / 2) (1 / 1000))
        γ ≤ γstar →
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        let arc := fun (i j : Fin g.n) => ((j.val + 2 * k) - i.val) % (2 * k)
        let near := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) (j : Fin g.n) =>
          (Finset.univ.filter fun i => g.odd i = false ∧ min (arc i j) (arc j i) ≤ 897).biUnion A
        let m := lam ^ γ * zetaReal L β
        let left := fun (j : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) =>
          (ℓ ((finRotate (2 * k)).symm j)).2
        let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
        let hit := fun (η : Bond → Bool) (V B : Finset (Fin 6 → ℤ)) =>
          ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ B, onPath η x y z
        let labels := fun (i : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (p : Fin g.n) → Fin (a p) → Fin 6 → ℤ) =>
          insert (ℓ ((finRotate (2 * k)).symm i)).2
            (insert (ℓ i).1 (Finset.univ.image (v i)))
        ∀ j : Fin g.n, g.odd j = true →
        let far := Finset.univ.filter (fun l : Fin g.n => g.odd l = false ∧ 897 < min (arc j l) (arc l j))
        let charge := fun (l : Fin g.n) =>
          exposureIe L β g root a (fun η A ℓ v =>
            (if hit (η j) (labels j ℓ v) (A l) then (1 : ℝ≥0∞) else 0) +
            ENNReal.ofReal (lam ^ (-γ) / zetaReal L β) *
              ∑ w ∈ A j, if hit (η j) (insert w (labels j ℓ v)) (A l) then 1 else 0)
        let loss := exposureIe L β g root a (fun η A ℓ v =>
          let B := clusterOff (near A j) (η j) (left j ℓ)
          let H := clusterOff (g.evenUnion A) (η j) (left j ℓ)
          if (↑(labels j ℓ v) : Set (Fin 6 → ℤ)) ⊆ B ∧
            ENNReal.ofReal (2 * m) ≤ (B.encard : ℝ≥0∞) ∧
            (¬ (↑(labels j ℓ v) : Set (Fin 6 → ℤ)) ⊆ H ∨
              (H.encard : ℝ≥0∞) < ENNReal.ofReal m)
          then 1 else 0)
        loss ≤ ∑ l ∈ far, charge l ∧
        ∀ l ∈ far, charge l ≤ C * lam ^ (2 / 5 - 22 * γ) := by
  by_cases hmax : γ ≤ 1 / 100
  · obtain ⟨τe₀, hτ, h⟩ := h_alternating_cycle_separated_path_intersection
      k (by omega) γ hγ hmax Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨τe₀, hτ, ?_⟩
    intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    obtain ⟨C, hC, L₀, h⟩ := h τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    refine ⟨2 * C, by positivity, L₀, ?_⟩
    intro L hL T ht β hb hs hT lam g root cPath cTrace γstar _ a ha ha₂ ha₄
      arc near m left onPath hit labels j hj far charge loss
    have hl : 0 ≤ lam := Auxiliary274.flowLambda_nonneg L _ (chiReal_pos (by simpa using hb))
    have hc : lam ^ (-γ) / zetaReal L β = m⁻¹ := by
      rw [Real.rpow_neg hl, div_eq_mul_inv]
      exact (mul_inv _ _).symm
    let e := (finRotate (2 * k)).symm j
    have he : (g.ends e).2 = j := (finRotate (2 * k)).apply_symm_apply j
    have hd (A : Fin g.n → Finset (Fin 6 → ℤ)) (z) (hz : z ∈ g.evenUnion A)
        (hn : z ∉ near A j) : ∃ i ∈ far, z ∈ A i := by
      obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp hz
      have ho := (Finset.mem_filter.mp hi).2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, ?_⟩, hzi⟩
      rw [min_comm]
      exact lt_of_not_ge fun hnear => hn (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hnear⟩, hzi⟩)
    have hbounds := Auxiliary2912.bound (L := L) (β := β) (g := g) (k := k) rfl hb root j hj
      e he a far (fun A => near A j) hd (labels j)
      (fun _ _ => Finset.mem_insert_self ..) m (lam ^ (-γ) / zetaReal L β)
      (C * lam ^ (2 / 5 - 22 * γ)) hc (by
        dsimp only
        intro i hi
        obtain ⟨ho, hfar⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hfar
        have h₁' : 449 ≤ arc j i / 2 := by omega
        have h₂' : 449 ≤ arc i j / 2 := by omega
        have hi' := h L hL T ht β hb hs hT a ha ha₂ ha₄ j i hj ho h₁' h₂'
        simpa only [Auxiliary2912.test, Auxiliary2912.hit, labels] using hi')
    simpa only [Auxiliary2912.test, Auxiliary2912.hit, hit, onPath, charge, loss, left, e, mul_assoc] using hbounds
  · refine ⟨1, zero_lt_one, ?_⟩
    intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    refine ⟨1, zero_lt_one, 0, ?_⟩
    intro L _ T _ β _ _ _ lam g root cPath cTrace γstar hstar
    exact (hmax (hstar.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (by norm_num : (1 : ℝ) / 1000 ≤ 1 / 100))))).elim

end Z6
