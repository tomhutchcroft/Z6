module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import Z6.Proofs.PathContactPivotalSubsetBijection
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.FinitePositiveRankHierarchyAux

/-! # Switching two contacts inside a genuine cycle -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary662
noncomputable section

open Auxiliary556 (Shape Ω Tuple valid before)
open Auxiliary170 (edgeWeight EdgeLabels)
variable {L k : ℕ} {β : ℝ≥0}
private theorem bij : Auxiliary556.Bijection :=
  path_contact_pivotal_subset_bijection_of_inputs (fun _ _ _ => pivotal_path_order)

private abbrev I (k : ℕ) := Fin (2*k)
private abbrev J (k : ℕ) := I (k+1)
-- An old index labels the outgoing edge. The old edge p now leaves the last
-- piece of the split cluster. The other two outgoing edges are internal.
private def slot (p : I k) : I k ⊕ Fin 2 ≃ J k where
  toFun := Sum.elim (fun i => ⟨if i.val < p.val then i.val else i.val+2, by split <;> omega⟩)
    (fun j => ⟨p.val+j.val, by omega⟩)
  invFun j := if h : j.val < p.val then .inl ⟨j.val, by omega⟩
    else if h' : j.val < p.val+2 then .inr ⟨j.val-p.val, by omega⟩
    else .inl ⟨j.val-2, by omega⟩
  left_inv i := by
    cases i with
    | inl i =>
      by_cases h : i.val < p.val
      · simp only [Sum.elim_inl, ite_eq_left h, dite_eq_left h, Fin.eta]
      · simp only [Sum.elim_inl, ite_eq_right h, dite_eq_right (show ¬ i.val+2 < p.val by omega),
          dite_eq_right (show ¬ i.val+2 < p.val+2 by omega), Nat.add_sub_cancel, Fin.eta]
    | inr j =>
      simp [show ¬ p.val+j.val < p.val by omega, show p.val+j.val < p.val+2 by omega]
  right_inv i := by
    dsimp only
    split_ifs <;> apply Fin.ext <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> omega

private abbrev old (p i : I k) := slot p (.inl i)
private def seg (p : I k) (j : Fin 3) : J k := ⟨p.val+j.val, by omega⟩
private lemma seg_last (p : I k) : seg p 2 = old p p := by
  simp [old, slot, seg]
private lemma rot_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rw [finRotate_apply, Fin.val_add_one]; split_ifs <;> simp_all [Fin.ext_iff]; omega

private lemma next (p i : I k) (hp : 0 < p.val) :
    finRotate _ (old p i) = if finRotate _ i = p then seg p 0 else old p (finRotate _ i) := by
  apply Fin.ext
  rw [rot_val]
  simp only [old, slot, Equiv.coe_fn_mk, Sum.elim_inl, seg, Fin.ext_iff, rot_val]
  split_ifs <;> (try dsimp only) <;> omega

private lemma step (p : I k) (j : Fin 2) :
    finRotate _ (slot p (.inr j)) = seg p j.succ := by
  apply Fin.ext
  rw [rot_val, ite_eq_left (show (slot p (.inr j)).val + 1 < 2*(k+1) by
    change p.val+j.val+1 < 2*(k+1); omega)]
  exact Nat.add_assoc _ _ _

private def join (p : I k) (A : Tuple (2*k)) (B : Tuple 3) (i : J k) : Shape :=
  Sum.elim (fun t => if t = p then B 2 else A t) (fun j : Fin 2 => B j.castSucc) ((slot p).symm i)

private lemma join_old (p i : I k) (A : Tuple (2*k)) (B : Tuple 3) :
    join p A B (old p i) = if i = p then B 2 else A i := by simp [join, old]

private lemma join_seg (p : I k) (A : Tuple (2*k)) (B : Tuple 3) (j : Fin 3) :
    join p A B (seg p j) = B j := by
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [show Fin.last 2 = (2 : Fin 3) by rfl, seg_last, join_old, ite_eq_left rfl]
  · change join p A B (slot p (.inr t)) = _
    simp [join]

private lemma cover (p : I k) (i : J k) :
    (∃ j, j ≠ p ∧ i = old p j) ∨ ∃ j, i = seg p j := by
  obtain ⟨j | j, rfl⟩ := (slot p).surjective i
  · by_cases h : j = p
    · subst j; exact .inr ⟨2, (seg_last _).symm⟩
    · exact .inl ⟨j,h,rfl⟩
  · exact .inr ⟨j.castSucc,rfl⟩

private lemma separate {p i : I k} (hi : i ≠ p) (j : Fin 3) : old p i ≠ seg p j := by
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [show Fin.last 2 = (2 : Fin 3) by rfl, seg_last]
    exact fun h => hi (Sum.inl.inj ((slot p).injective h))
  · exact fun h => Sum.inl_ne_inr ((slot p).injective (show old p i = slot p (.inr t) from h))

-- The expanded tuple determines the three pieces and their union uniquely.
-- This lets us group the nonnegative sum by the union before switching.
private lemma reindex (p : I k) (f : Tuple (2*(k+1)) → ℝ≥0∞) :
    ∑' D, f D = ∑' A, ∑' B, if pathUnion B = A p then f (join p A B) else 0 := by
  let S : Set (Tuple (2*k) × Tuple 3) := {u | pathUnion u.2 = u.1 p}
  let g : S → Tuple (2*(k+1)) := fun u => join p u.val.1 u.val.2
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨A,B⟩,h⟩ ⟨⟨A',B'⟩,h'⟩ he
      change join p A B = join p A' B' at he
      have hB : B = B' := funext fun j => by simpa only [join_seg] using congrFun he (seg p j)
      refine Subtype.ext (Prod.ext (funext fun i => ?_) hB)
      change A i = A' i
      by_cases hi : i = p
      · subst i; exact Eq.trans (Eq.symm (show pathUnion B = A p from h)) ((congrArg pathUnion hB).trans h')
      · simpa [join_old,hi] using congrFun he (old p i)
    · intro D
      let B := D ∘ seg p
      let A := fun i => if i = p then pathUnion B else D (old p i)
      refine ⟨⟨(A,B), show pathUnion B = A p by simp [A]⟩, funext fun i => ?_⟩
      change join p A B i = D i
      rcases cover p i with ⟨j,hj,rfl⟩ | ⟨j,rfl⟩
      · simp [join_old,hj,A]
      · exact join_seg p A B j
  rw [← (Equiv.ofBijective g hg).tsum_eq, ← tsum_prod]
  exact (tsum_subtype S (fun u => f (join p u.1 u.2))).trans
    (tsum_congr fun u => ite_congr rfl (fun _ => rfl) (fun _ => rfl))

-- This part of the tuple event can be tested after closing all bonds incident
-- to A p. Both the single cluster and the three pieces have this same exterior.
private def outside (p : I k) (A : Tuple (2*k)) : Set Ω :=
  {ω | (∀ i, i ≠ p → ∀ j, j ≠ p → A i = A j → i = j) ∧
    (∀ i, i ≠ p → ∀ x ∈ A i, x ∉ A p) ∧ ∀ i, i ≠ p → (A i : Set Site) ∈ clusters ω}

private lemma measurable_outside (p : I k) (A : Tuple (2*k)) : MeasurableSet (outside p A) := by
  simp only [outside, Set.ofPred_and]
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  change MeasurableSet {ω | ∃ x : Site, cluster ω x = (A i : Set Site)}
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq _ _

private lemma invariant {p : I k} {A : Tuple (2*k)} {ω : Ω}
    (hF : ∀ x ∈ A p, ∀ y ∈ cluster ω x, y ∈ A p) :
    closeAt (A p) ω ∈ outside p A ↔ ω ∈ outside p A := by
  refine and_congr_right fun _ => and_congr_right fun hd =>
    forall_congr' fun i => forall_congr' fun hi => ?_
  have H (x : Site) (hx : x ∈ A i) : cluster (closeAt (A p) ω) x = cluster ω x := by
    apply Auxiliary530.cluster_closeAt_eq_of_disjoint
    intro y hy hy'
    exact hd i hi _ hx (hF y hy' x (by rw [cluster_eq_of_mem hy]; exact mem_cluster_self _ _))
  constructor <;> rintro ⟨x,hx⟩ <;> refine ⟨x,?_⟩
  · exact (H x (by change x ∈ (A i : Set Site); rw [← hx]; exact mem_cluster_self _ _)).symm.trans hx
  · exact (H x (by change x ∈ (A i : Set Site); rw [← hx]; exact mem_cluster_self _ _)).trans hx

private lemma orig {p : I k} {A : Tuple (2*k)} {ω : Ω} {b : Site} (hb : b ∈ A p) :
    ω ∈ valid A ↔ cluster ω b = (A p : Set Site) ∧ closeAt (A p) ω ∈ outside p A := by
  by_cases he : cluster ω b = (A p : Set Site)
  · rw [invariant (fun x hx y hy => by
      change y ∈ (A p : Set Site)
      rwa [← he, ← cluster_eq_of_mem (show x ∈ cluster ω b by rw [he]; exact hx)])]
    constructor
    · exact fun h => ⟨he, fun _ _ _ _ h' => h.1 h',
        fun _ hi _ hx hx' => hi (Auxiliary556.same h hx hx'), fun i _ => h.2 i⟩
    rintro ⟨_,hin,hd,hm⟩
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · by_cases hi : i = p
      · subst i; by_contra hn
        exact hd j (Ne.symm hn) b (h ▸ hb) hb
      by_cases hj : j = p
      · subst j; exact (hd i hi b (h.symm ▸ hb) hb).elim
      exact hin _ hi _ hj h
    · by_cases hi : i = p
      · subst i; exact ⟨b,he⟩
      exact hm _ hi
  · exact iff_of_false (fun h => he (Auxiliary556.component (h.2 p) hb).symm) (fun h => he h.1)

private lemma expanded {p : I k} {A : Tuple (2*k)} {B : Tuple 3} {ω : Ω}
    (hu : pathUnion B = A p) :
    ω ∈ valid (join p A B) ↔ ω ∈ valid B ∧ closeAt (A p) ω ∈ outside p A := by
  have hi (i) (h : i ≠ p) : join p A B (old p i) = A i := by rw [join_old, ite_eq_right h]
  have he (h : ω ∈ valid B) : closeAt (A p) ω ∈ outside p A ↔ ω ∈ outside p A := by
    apply invariant
    rw [← hu]
    intro x hx y hy
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact Auxiliary556.included B j (show y ∈ (B j : Set Site) by rw [Auxiliary556.component (h.2 j) hj]; exact hy)
  constructor
  · intro h
    have hv : ω ∈ valid B := by
      refine ⟨fun i j eq => ?_, fun i => by rw [← join_seg p A B i]; exact h.2 _⟩
      rw [← join_seg p A B i, ← join_seg p A B j] at eq
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (h.1 eq)))
    refine ⟨hv,(he hv).mpr ⟨fun i a j b e => ?_,fun i a x hx hx' => ?_,fun i a => ?_⟩⟩
    · rw [← hi i a, ← hi j b] at e
      exact Sum.inl.inj ((slot p).injective (h.1 e))
    · rw [← hu] at hx'
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx'
      rw [← hi i a] at hx
      rw [← join_seg p A B j] at hj
      exact separate a j (Auxiliary556.same h hx hj)
    · rw [← hi i a]; exact h.2 _
  rintro ⟨hv,ho⟩
  obtain ⟨hin,hd,hm⟩ := (he hv).mp ho
  have hn (i) (a : i ≠ p) (j) : A i ≠ B j := by
    obtain ⟨x,hx⟩ := hv.2 j
    intro eq
    have hx' : x ∈ B j := show x ∈ (B j : Set Site) by rw [← hx]; exact mem_cluster_self _ _
    exact hd i a x (eq.symm ▸ hx') (hu ▸ Auxiliary556.included B j hx')
  refine ⟨fun i j eq => ?_,fun i => ?_⟩
  · rcases cover p i with ⟨u,a,rfl⟩ | ⟨u,rfl⟩ <;>
      rcases cover p j with ⟨v,b,rfl⟩ | ⟨v,rfl⟩
    · rw [hi u a, hi v b] at eq; rw [hin _ a _ b eq]
    · rw [hi u a, join_seg] at eq; exact (hn _ a _ eq).elim
    · rw [hi v b, join_seg] at eq; exact (hn _ b _ eq.symm).elim
    · rw [join_seg, join_seg] at eq; rw [hv.1 eq]
  · rcases cover p i with ⟨j,a,rfl⟩ | ⟨j,rfl⟩
    · rw [hi j a]; exact hm _ a
    · rw [join_seg]; exact hv.2 _

variable [NeZero k]
private abbrev Labels (k : ℕ) := I k → EdgeLabels
private abbrev left (p : I k) (ℓ : Labels k) := (ℓ ((finRotate _).symm p)).2
private abbrev right (p : I k) (ℓ : Labels k) := (ℓ p).1
private def edges (L : ℕ) (A : Tuple (2*k)) (ℓ : Labels k) :=
  ∏ i, edgeWeight L (A i) (A (finRotate _ i)) (ℓ i)
private def marks (a : I k → ℕ) (A : Tuple (2*k)) : ℝ≥0∞ :=
  if (0 : Site) ∈ A 0 then (∏ i, ((A i).card : ℝ≥0∞)^a i) / (A 0).card else 0
private def value (L : ℕ) (β : ℝ≥0) (A : Tuple (2*k)) (b c : Site) (f : ℕ → ℝ≥0∞) :=
  ∫⁻ ω, (valid A).indicator (fun ω => f (pivotalDist ω b c)) ω ∂percolationMeasure L β
/-- Genuine exposure at one coordinate, before normalization. -/
@[expose] def raw (L : ℕ) (β : ℝ≥0) (a : Fin (2*k) → ℕ) (p : Fin (2*k)) (f : ℕ → ℝ≥0∞) :=
  exposureSum L β (ContactGraph.cycle k) (0 : Fin (2*k))
    (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) a (fun η _ ℓ _ => f (pivotalDist (η p)
      (ℓ ((finRotate _).symm p)).2 (ℓ p).1))

omit [NeZero k] in
private lemma val_meas (A : Tuple (2*k)) (b c : Site) (f : ℕ → ℝ≥0∞) :
    Measurable ((valid A).indicator (fun ω => f (pivotalDist ω b c))) :=
  ((measurable_of_countable f).comp (Auxiliary107.pivotalDist_measurable _ _)).indicator (Auxiliary556.valid_meas _)

-- Sum out the mark labels and the unused independent configurations. Keep
-- the contact labels, since the test reads the two endpoints at p.
private lemma formula (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (p : I k) (f : ℕ → ℝ≥0∞) :
    raw L β a p f = ∑' A, ∑' ℓ, edges L A ℓ * marks a A *
      value L β A (left p ℓ) (right p ℓ) f := by
  let H (A : Tuple (2*k)) (ℓ : Labels k) (ω : Ω) := edges L A ℓ * marks a A *
    (valid A).indicator (fun η => f (pivotalDist η (left p ℓ) (right p ℓ))) ω
  have hm A ℓ : Measurable (H A ℓ) := measurable_const.mul (val_meas _ _ _ _)
  have hp := measurePreserving_eval (fun _ : Option (I k) => percolationMeasure L β) none
  calc
    _ = ∫⁻ ω, ∑' A, ∑' ℓ, H A ℓ ω ∂percolationMeasure L β := by
      rw [← hp.lintegral_comp (Measurable.tsum fun A => Measurable.tsum (hm A))]
      refine lintegral_congr fun ω => tsum_congr fun A => ?_
      by_cases h : ω none ∈ valid A ∧ (0 : Site) ∈ A (0 : I k)
      · rw [ite_eq_left ⟨⟨h.1.2,h.1.1⟩,h.2⟩]
        unfold labelledWeight
        simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        erw [Auxiliary170.count_vertices a A]
        rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun ℓ => ?_
        simp only [H, Function.eval, marks, ite_eq_left h.2, div_eq_mul_inv]
        erw [Set.indicator_of_mem h.1]
        change edges L A ℓ * _ * _ * _ = _
        ac_rfl
      · rw [ite_eq_right (fun t => h ⟨⟨t.1.2,t.1.1⟩,t.2⟩)]
        by_cases hv : ω none ∈ valid A
        · simp [H, marks, show (0 : Site) ∉ A (0 : I k) from fun t => h ⟨hv,t⟩]
        · symm
          refine tsum_eq_zero_iff.mpr fun ℓ => ?_
          dsimp only [H, Function.eval]
          erw [Set.indicator_of_notMem hv, mul_zero]
    _ = _ := by
      rw [lintegral_tsum (fun A => (Measurable.tsum (hm A)).aemeasurable)]
      exact tsum_congr fun A => (lintegral_tsum (fun ℓ => (hm A ℓ).aemeasurable)).trans
        (tsum_congr fun ℓ => lintegral_const_mul _ (val_meas _ _ _ _))

private def prob (L : ℕ) (β : ℝ≥0) (A : Tuple (2*k)) :=
  ∫⁻ ω, (valid A).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L β

private lemma plain (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (p : I k) :
    raw L β a p (fun _ => 1) = ∑' A, (∏ i, mergeRate L (A i) (A (finRotate _ i))) *
      marks a A * prob L β A := by
  rw [formula]
  refine tsum_congr fun A => ?_
  change (∑' ℓ, edges L A ℓ * marks a A * prob L β A) = _
  simp only [ENNReal.tsum_mul_right, edges, Auxiliary170.prod_tsum_weights, Auxiliary170.sum_edge]

private def extend (p : I k) (a : I k → ℕ) (i : J k) := Sum.elim a (fun _ => 0) ((slot p).symm i)

private lemma same_marks {p : I k} (hp : 0 < p.val) {a : I k → ℕ} (ha : a p = 0)
    (A : Tuple (2*k)) (B : Tuple 3) : marks (extend p a) (join p A B) = marks a A := by
  have hz : old p 0 = 0 := by
    apply Fin.ext
    change (if 0 < p.val then 0 else 0+2) = 0
    rw [ite_eq_left hp]
  have h0 : join p A B 0 = A 0 := by
    rw [← hz, join_old, ite_eq_right (show (0 : I k) ≠ p by intro h; subst p; simp at hp)]
  unfold marks
  rw [h0, ← (slot p).prod_comp, Fintype.prod_sum_type]
  simp only [extend, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, pow_zero,
    Finset.prod_const_one, mul_one]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  change ((join p A B (old p i)).card : ℝ≥0∞) ^ a i = _
  rw [join_old]
  split_ifs with h
  · subst i; simp [ha]
  · rfl

private def outer (L : ℕ) (p : I k) (D : Tuple (2*(k+1))) (ℓ : Labels k) :=
  ∏ i, edgeWeight L (D (old p i)) (D (finRotate _ (old p i))) (ℓ i)

omit [NeZero k] in
private lemma outer_eq {p : I k} (hp : 0 < p.val) {A : Tuple (2*k)} {B : Tuple 3}
    (hu : pathUnion B = A p) (L : ℕ) (ℓ : Labels k) :
    outer L p (join p A B) ℓ =
      if left p ℓ ∈ B 0 ∧ right p ℓ ∈ B 2 then edges L A ℓ else 0 := by
  unfold outer edges
  simp only [edgeWeight, Fintype.prod_ite_zero]
  rw [← ite_and]
  have aux (P Q : Prop) (a : Decidable P) (d : Decidable Q) (z : ℝ≥0∞) (h : P ↔ Q) :
      @ite _ P a z 0 = @ite _ Q d z 0 := by cases propext h; rw [Subsingleton.elim a d]
  refine aux _ _ _ _ _ ?_
  have hdst i : join p A B (finRotate _ (old p i)) =
      if finRotate _ i = p then B 0 else A (finRotate _ i) := by
    rw [next _ _ hp]
    split_ifs with h
    · exact join_seg _ _ _ _
    · rw [join_old, ite_eq_right h]
  simp only [join_old, hdst]
  have sub (j) : B j ⊆ A p := hu ▸ Auxiliary556.included B j
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,fun i => ⟨?_,?_⟩⟩
    · simpa only [left, Equiv.apply_symm_apply, ite_true] using (h ((finRotate _).symm p)).2
    · simpa [right] using (h p).1
    · by_cases hi : i = p
      · subst i; exact sub 2 (by simpa using (h p).1)
      · simpa [hi] using (h i).1
    · by_cases hi : finRotate _ i = p
      · rw [hi]; exact sub 0 (by simpa only [ite_eq_left hi] using (h i).2)
      · simpa only [ite_eq_right hi] using (h i).2
  rintro ⟨⟨hb,hc⟩,h⟩ i
  constructor
  · split_ifs with hi
    · subst i; exact hc
    exact (h i).1
  · split_ifs with hi
    · rwa [← (finRotate _).symm_apply_apply i, hi]
    exact (h i).2

omit [NeZero k] in
private lemma edge_split (L : ℕ) (p : I k) (A : Tuple (2*k)) (B : Tuple 3) :
    let D := join p A B
    (∏ i, mergeRate L (D i) (D (finRotate _ i))) = (∑' ℓ, outer L p D ℓ) * pathWeight L B := by
  intro D
  rw [← (slot p).prod_comp, Fintype.prod_sum_type]
  unfold outer
  rw [Auxiliary170.prod_tsum_weights]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => (Auxiliary170.sum_edge _ _ _).symm
  · have hw : pathWeight L B = ∏ j : Fin 2, mergeRate L (B j.castSucc) (B j.succ) := by
      unfold pathWeight
      rw [Fin.rev_zero, show (Finset.univ.erase (Fin.last 2)) = {0,1} by decide]
      simp [Fin.prod_univ_two]
    rw [hw]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [step]
    change mergeRate L (join p A B (seg p j.castSucc)) (join p A B (seg p j.succ)) = _
    rw [join_seg, join_seg]

-- Its exterior test checks all remaining cycle vertices in the shared configuration.
private def pairs (n : ℕ) : ℝ≥0∞ := n.choose 2
omit [NeZero k] in
private lemma switch_at (hs : Auxiliary556.Switch L β) {p : I k} (hp : 0 < p.val)
    (A : Tuple (2*k)) (ℓ : Labels k) :
    (∑' B : Tuple 3, if pathUnion B = A p then outer L p (join p A B) ℓ *
        pathWeight L B * prob L β (join p A B) else 0) =
    ENNReal.ofReal (switchingFactor L β ^ 2) * (edges L A ℓ *
      value L β A (left p ℓ) (right p ℓ) pairs) := by
  by_cases h : edges L A ℓ = 0
  · rw [h,zero_mul,mul_zero]
    refine tsum_eq_zero_iff.mpr fun B => ?_
    split_ifs with hu
    · simp [outer_eq hp hu,h]
    · rfl
  have fit (i) : (ℓ i).1 ∈ A i ∧ (ℓ i).2 ∈ A (finRotate _ i) := by
    by_contra he
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right he))
  have hb : left p ℓ ∈ A p := by
    simpa only [left,Equiv.apply_symm_apply] using (fit ((finRotate _).symm p)).2
  let g := (outside p A).indicator (fun _ => (1 : ℝ≥0∞))
  have eq := Auxiliary556.fixed hs bij (A p) (left p ℓ) (right p ℓ) (fit p).1 2 g
    (measurable_const.indicator (measurable_outside _ _))
  rw [mul_left_comm, show value L β A (left p ℓ) (right p ℓ) pairs =
      (∫⁻ η, if cluster η (left p ℓ) = (A p : Set Site) then
        ((pivotalDist η (left p ℓ) (right p ℓ)).choose 2 : ℝ≥0∞) * g (closeAt (A p) η)
        else 0 ∂percolationMeasure L β) from by
    exact lintegral_congr fun η => by
      simp only [g, Set.indicator, orig hb, pairs]
      split_ifs <;> simp_all only [and_self, and_false, false_and,
        mul_one, mul_zero, not_true_eq_false], ← eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  by_cases hu : pathUnion B = A p
  · rw [ite_eq_left hu, outer_eq hp hu, mul_assoc]
    by_cases hf : left p ℓ ∈ B 0 ∧ right p ℓ ∈ B 2
    · rw [ite_eq_left hf]
      congr 2
      exact lintegral_congr fun ω => by
        simp only [g,Set.indicator,Function.comp_apply,expanded hu,
          before,Set.mem_ofPred_eq,hu,hf.1,show right p ℓ ∈ B (Fin.last 2) from hf.2,and_true]
        split_ifs <;> simp_all only [true_and, and_false, false_and, not_true_eq_false]
    · have hn : before (A p) (left p ℓ) (right p ℓ) B = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp fun ⟨_,h'⟩ => hf h'.2.2
      simp [hn,hf]
  · have hn : before (A p) (left p ℓ) (right p ℓ) B = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun ⟨_,h'⟩ => hu h'.2.1
    simp [hu,hn]

private lemma switch (hs : Auxiliary556.Switch L β) {p : I k} (hp : 0 < p.val)
    {a : I k → ℕ} (ha : a p = 0) :
    raw L β (extend p a) 0 (fun _ => 1) =
      ENNReal.ofReal (switchingFactor L β ^ 2) * raw L β a p pairs := by
  rw [plain, reindex p, formula, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  rw [← ENNReal.tsum_mul_left]
  have eq (ℓ : Labels k) :
      ENNReal.ofReal (switchingFactor L β ^ 2) *
        (edges L A ℓ * marks a A * value L β A (left p ℓ) (right p ℓ) pairs) =
      (∑' B : Tuple 3, if pathUnion B = A p then outer L p (join p A B) ℓ *
        pathWeight L B * prob L β (join p A B) else 0) * marks a A := by
    rw [switch_at hs hp]; ac_rfl
  simp_rw [eq, ← ENNReal.tsum_mul_right]
  rw [tsum_comm (ι := Labels k)]
  refine tsum_congr fun B => ?_
  by_cases hu : pathUnion B = A p
  · simp only [ite_eq_left hu, edge_split L p A B, same_marks hp ha, ENNReal.tsum_mul_right]
    ac_rfl
  · simp [hu]

private lemma linear (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (p : I k)
    (f g : ℕ → ℝ≥0∞) (x y : ℝ≥0∞) :
    raw L β a p (fun i => x * f i + y * g i) =
      x * raw L β a p f + y * raw L β a p g := by
  simp only [formula, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun A => tsum_congr fun ℓ => ?_
  have eq (b c : Site) : value L β A b c (fun i => x * f i + y * g i) =
      x * value L β A b c f + y * value L β A b c g := by
    simp only [value, Set.indicator_add, Set.indicator_const_mul]
    rw [lintegral_add_left ((val_meas A b c f).const_mul x),
      lintegral_const_mul _ (val_meas A b c f), lintegral_const_mul _ (val_meas A b c g)]
  rw [eq, mul_add, mul_left_comm _ x, mul_left_comm _ y]

private lemma mono (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (p : I k)
    {f g : ℕ → ℝ≥0∞} (h : ∀ i, f i ≤ g i) :
    raw L β a p f ≤ raw L β a p g := by
  rw [formula,formula]
  refine tsum_le_tsum fun A => tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  exact lintegral_mono fun _ => Set.indicator_le_indicator (h _)

private lemma pair_count (m : ℕ) : (m : ℝ)^2 = 2*(m.choose 2 : ℝ) + m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private def oneTest (n : ℝ) (m : ℕ) := ENNReal.ofReal (scaledClock n m)
private def twoTest (n : ℝ) (m : ℕ) := ENNReal.ofReal (scaledClock n m ^ 2)

private lemma two_eq {n : ℝ} (hn : 0 < n) :
    twoTest n = fun m => ENNReal.ofReal (2*n⁻¹^2)*pairs m + ENNReal.ofReal n⁻¹*oneTest n m := by
  funext m
  unfold twoTest pairs oneTest scaledClock
  rw [show (m / n : ℝ)^2 = 2*n⁻¹^2*(m.choose 2 : ℝ) + n⁻¹*(m / n) by
        rw [div_pow,pair_count]; ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (inv_nonneg.mpr hn.le), ENNReal.ofReal_natCast]

-- For x = m/n, complete the square in x² - (1 + 1/n)x. This bounds the
-- first moment using only the factorial moment and the total mass.
private lemma one_le {n D : ℝ} (hn : 0 < n) (hD : n⁻¹ ≤ D) (m : ℕ) :
    oneTest n m ≤ ENNReal.ofReal (2*n⁻¹^2)*pairs m + ENNReal.ofReal ((1+D)^2)*1 := by
  unfold oneTest scaledClock pairs
  rw [mul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : (m / n : ℝ)^2 = 2*n⁻¹^2*(m.choose 2 : ℝ) + n⁻¹*(m / n) := by
    rw [div_pow,pair_count]; ring
  nlinarith [sq_nonneg (m / n - (1+D)), sq_nonneg (m / n : ℝ), sq_nonneg (1+D),
    mul_le_mul_of_nonneg_right hD (show 0 ≤ (m / n : ℝ) by positivity)]

private lemma real_linear {u v : ℝ≥0∞} (hu : u < ⊤) (hv : v < ⊤)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal x*u + ENNReal.ofReal y*v < ⊤ ∧
    (ENNReal.ofReal x*u + ENNReal.ofReal y*v).toReal = x*u.toReal + y*v.toReal := by
  have h := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := x)) hu
  have h' := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := y)) hv
  exact ⟨ENNReal.add_lt_top.mpr ⟨h,h'⟩,by
    rw [ENNReal.toReal_add h.ne h'.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy]⟩

private lemma moments {n D U : ℝ} (hn : 0 < n) (hD : n⁻¹ ≤ D) (hU : 0 < U)
    (a : I k → ℕ) (p : I k) (h₀ : raw L β a p (fun _ => 1) < ⊤) (h₂ : raw L β a p pairs < ⊤) :
    let M := fun f => (raw L β a p f).toReal / U
    raw L β a p (oneTest n) < ⊤ ∧ raw L β a p (twoTest n) < ⊤ ∧
    M (oneTest n) ≤ 2*n⁻¹^2*M pairs + (1+D)^2*M (fun _ => 1) ∧
    M (twoTest n) = 2*n⁻¹^2*M pairs + n⁻¹*M (oneTest n) := by
  intro M
  have h := mono L β a p (one_le hn hD)
  rw [linear L β a p pairs (fun _ => 1)] at h
  have h' := real_linear h₂ h₀ (show 0 ≤ 2*n⁻¹^2 by positivity) (sq_nonneg (1+D))
  have h₁ := h.trans_lt h'.1
  have h'' := real_linear h₂ h₁ (show 0 ≤ 2*n⁻¹^2 by positivity) (inv_nonneg.mpr hn.le)
  dsimp only [M]
  rw [two_eq hn, linear]
  refine ⟨h₁,h''.1,?_,?_⟩
  · have t := ENNReal.toReal_mono h'.1.ne h
    rw [h'.2] at t
    exact (div_le_div_of_nonneg_right t hU.le).trans_eq (by ring)
  · rw [h''.2]; ring

omit [NeZero k] in
private lemma units (L : ℕ) (β : ℝ≥0) (a : I k → ℕ) (a' : J k → ℕ)
    (he : (∑ i, a' i) = ∑ i, a i) :
    exposureUnit L β (ContactGraph.cycle (k+1)) a' =
      (flowG L β * chiReal L β)^2 * exposureUnit L β (ContactGraph.cycle k) a := by
  unfold exposureUnit
  erw [he]
  simp only [ContactGraph.cycle, ite_true, cycleUnitU, show 2*(k+1) = 2*k+2 by omega, pow_add]
  ac_rfl

private lemma normalize {n s U P : ℝ} (hn : 0 < n) (hs : 0 < s) (hU : 0 < U) :
    2*n⁻¹^2*(P/U) = 2*(s^2*P/((n*s)^2*U)) := by field_simp

/-- Two selected pivotals contribute the full companion mass. The same factorial moment
controls the linear test by a pointwise quadratic inequality. -/
theorem companion (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hn : 0 < clockScale L β) {D : ℝ} (hD : (clockScale L β)⁻¹ ≤ D)
    (a : Fin (2*k) → ℕ) (ha : ∀ i, a i ≤ 2) (p : Fin (2*k)) (hp : 0 < p.val) (hz : a p = 0) :
    ∃ a' : Fin (2*(k+1)) → ℕ, (∀ i, a' i ≤ 2) ∧ (∑ i, a' i) = (∑ i, a i) ∧
      (∀ w : ℕ → ℝ, w 0 = 1 → (∏ i, w (a' i)) = ∏ i, w (a i)) ∧
      (raw L β a p (fun _ => 1) < ⊤ →
      raw L β a' 0 (fun _ => 1) < ⊤ →
      let M := fun f => (raw L β a p f).toReal / exposureUnit L β (ContactGraph.cycle k) a
      let X := exposureG L β (ContactGraph.cycle (k+1)) (0 : Fin (2*(k+1))) a' (fun _ _ _ _ => 1)
      let n := clockScale L β
      let f := fun m => ENNReal.ofReal (scaledClock n m)
      let g := fun m => ENNReal.ofReal (scaledClock n m ^ 2)
      raw L β a p f < ⊤ ∧ raw L β a p g < ⊤ ∧
      M f ≤ 2*X + (1+D)^2*M (fun _ => 1) ∧ M g = 2*X + n⁻¹*M f) := by
  have he : (∑ i, extend p a i) = ∑ i, a i := by
    rw [← (slot p).sum_comp, Fintype.sum_sum_type]
    simp [extend]
  refine ⟨extend p a, ?_, he, ?_, ?_⟩
  · intro i
    obtain ⟨i|i,rfl⟩ := (slot p).surjective i
    · simpa [extend] using ha i
    · simp [extend]
  · intro w hw
    rw [← (slot p).prod_comp, Fintype.prod_sum_type]
    simp [extend,hw]
  intro h₀ h₂ M X n f g
  have hs : 0 < switchingFactor L β := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast hb) (entryJ_pos hL))))
  have ht : flowG L β * chiReal L β = n * switchingFactor L β :=
    (div_mul_cancel₀ _ hs.ne').symm
  have hU : 0 < exposureUnit L β (ContactGraph.cycle k) a := by
    have hc := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
    have hz' := Auxiliary214.zetaReal_pos' hβ
    have hg := ht.symm ▸ mul_pos hn hs
    simp only [exposureUnit,ContactGraph.cycle,ite_true,cycleUnitU]
    exact mul_pos (mul_pos (mul_pos hc (pow_pos hg _)) hl) (zpow_pos hz' _)
  have sw := switch (L := L) (β := β) (Auxiliary652.switching_rate_identity hL hb) hp hz
  rw [sw] at h₂
  have hf : raw L β a p pairs < ⊤ := lt_top_iff_ne_top.mpr fun ht' =>
    h₂.ne (ENNReal.mul_eq_top.mpr (.inl ⟨(ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs)).ne',ht'⟩))
  have hX : 2*n⁻¹^2*M pairs = 2*X := by
    change _ = 2*((raw L β (extend p a) 0 (fun _ => 1)).toReal /
      exposureUnit L β (ContactGraph.cycle (k+1)) (extend p a))
    rw [sw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), units L β a _ he, ht]
    exact normalize hn hs hU
  obtain ⟨h1,h2,h3,h4⟩ := moments hn hD hU a p h₀ hf
  rw [← hX]
  exact ⟨h1,h2,h3,h4⟩

open ProbabilityTheory

private lemma exponential :
    (∫ z : ℝ, z^2 ∂expMeasure 1) = 2 := by
  rw [Auxiliary158.density_int zero_lt_one]
  have h := Real.Gamma_eq_integral (s := 3) (by norm_num)
  rw [show (3 : ℝ)-1 = (2 : ℕ) by norm_num] at h
  simp only [Real.rpow_natCast] at h
  norm_num [Real.Gamma_ofNat_eq_factorial, Nat.factorial] at h
  simpa using h.symm

abbrev Space := EuclideanSpace ℝ (Fin 6)

/-- The second moment of each coordinate of the pushforward is twice the integral
with two more copies of the continuum profile. -/
theorem mixture {d : ℕ} (i : Fin d) (ρ : Space → ℝ) (hi : Integrable ρ omegaMeasure)
    (hn : ∀ w, 0 ≤ ρ w) (hc : Integrable (fun w => ρ w * profilePsi w^2) omegaMeasure) :
    let π := ((omegaMeasure.withDensity fun w => ENNReal.ofReal (ρ w)).prod
      (Measure.pi fun _ : Fin d => expMeasure 1)).map
        (fun p : Space × (Fin d → ℝ) => fun j => (profilePsi p.1 * p.2 j).toNNReal)
    Integrable (fun v => (v i : ℝ)^2) π ∧
      (∫ v, (v i : ℝ)^2 ∂π) = 2 * ∫ w, ρ w * profilePsi w^2 ∂omegaMeasure := by
  let μ := omegaMeasure.withDensity fun w => ENNReal.ofReal (ρ w)
  let ν := Measure.pi fun _ : Fin d => expMeasure 1
  let F (p : Space × (Fin d → ℝ)) := fun j => (profilePsi p.1 * p.2 j).toNNReal
  let f (v : Fin d → ℝ≥0) := (v i : ℝ)^2
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.2
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have he := measurePreserving_eval (fun _ : Fin d => expMeasure 1) i
  have heq : (∫ v : Fin d → ℝ, (v i)^2 ∂ν) = 2 := by
    have eq := integral_map (μ := ν) he.measurable.aemeasurable (f := fun x : ℝ => x^2) (by fun_prop)
    rw [he.map_eq, exponential] at eq
    exact eq.symm
  have hv : Integrable (fun v : Fin d → ℝ => (v i)^2) ν := by
    by_contra h
    rw [integral_undef h] at heq
    norm_num at heq
  have ht : ∀ᵐ w ∂omegaMeasure, ENNReal.ofReal (ρ w) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hw : Integrable (fun w => profilePsi w^2) μ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal ht]
    simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] using hc
  have hF : Measurable F := by unfold F profilePsi; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have ha : f ∘ F =ᵐ[μ.prod ν] fun p => profilePsi p.1^2 * (p.2 i)^2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (he.quasiMeasurePreserving.ae (Auxiliary158.hold_pos 1))] with p hp
    change 0 < p.2 i at hp
    have hψ : 0 < profilePsi p.1 := by unfold profilePsi; positivity
    simp only [Function.comp_apply, f, F, Real.coe_toNNReal _ (mul_pos hψ hp).le, mul_pow]
  change Integrable f ((μ.prod ν).map F) ∧ (∫ v, f v ∂(μ.prod ν).map F) = _
  rw [integrable_map_measure hf.aestronglyMeasurable hF.aemeasurable,
    integral_map hF.aemeasurable hf.aestronglyMeasurable]
  refine ⟨(hw.mul_prod hv).congr ha.symm, (integral_congr_ae ha).trans ?_⟩
  rw [integral_prod_mul (fun w => profilePsi w^2) (fun v : Fin d → ℝ => (v i)^2), heq,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal ht, mul_comm]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

end
end Auxiliary662
end Z6
