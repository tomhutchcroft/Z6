module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-! # The shared boundary of the even positions -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private theorem mergeRate_finset_as_ofReal (L : ℕ) (S B : Finset (Fin 6 → ℤ)) :
    mergeRate L S B = ENNReal.ofReal (∑ x ∈ B, attachWeight L S x) := by
  rw [Auxiliary49.mergeRate_finite_left]
  change (∑' x : B, ENNReal.ofReal (attachWeight L S x)) = _
  rw [Finset.tsum_subtype B (fun x => ENNReal.ofReal (attachWeight L S x))]
  exact (ENNReal.ofReal_sum_of_nonneg fun x _ => attachWeight_nonneg L S x).symm

private theorem mergeRate_finset_toReal (L : ℕ) (S B : Finset (Fin 6 → ℤ)) :
    (mergeRate L S B).toReal = ∑ x ∈ B, attachWeight L S x := by
  rw [mergeRate_finset_as_ofReal, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => attachWeight_nonneg L S x

private theorem sum_eq_sum_indicator {α : Type*} [DecidableEq α]
    {B U : Finset α} (w : α → ℝ) (hBU : B ⊆ U) :
    ∑ x ∈ B, w x = ∑ x ∈ U, if x ∈ B then w x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨hBU hx, hx⟩⟩ |>.symm

private theorem sum_const_on_filter {ι : Type*} (s : Finset ι)
    (p : ι → Prop) [DecidablePred p] (w : ℝ) :
    (∑ i ∈ s, if p i then w else 0) = w * ((s.filter p).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem attachWeight_biUnion_le {ι : Type*} (L : ℕ) (s : Finset ι)
    (A : ι → Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    attachWeight L (s.biUnion A) x ≤ ∑ i ∈ s, attachWeight L (A i) x := by
  classical
  unfold attachWeight
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    calc
      _ ≤ (∑ a ∈ A i, interaction L (x - a)) +
          ∑ a ∈ s.biUnion A, interaction L (x - a) := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
          Bridge.interaction_nonneg L (x - a))
      _ ≤ _ := add_le_add_right ih _

/-- The least selected position pairs with every other selected position. -/
private theorem excess_le_pair_sum {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] {w : ℝ} (hw : 0 ≤ w) :
    w * (((s.filter p).card - 1 : ℕ) : ℝ) ≤
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), if p i ∧ p j then w else 0 := by
  have hrow (i : ι) :
      0 ≤ ∑ j ∈ s.filter (fun j => i < j), if p i ∧ p j then w else 0 :=
    Finset.sum_nonneg fun _ _ => ite_nonneg hw le_rfl
  by_cases h : (s.filter p).Nonempty
  · let i := (s.filter p).min' h
    have hi : i ∈ s.filter p := Finset.min'_mem _ _
    obtain ⟨his, hip⟩ := Finset.mem_filter.mp hi
    have hfilter : ((s.filter fun j => i < j).filter p) = (s.filter p).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
      constructor
      · rintro ⟨hjs, hij, hjp⟩
        exact ⟨hij.ne', hjs, hjp⟩
      · rintro ⟨hji, hjs, hjp⟩
        have hij : i ≤ j := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hjs, hjp⟩)
        exact ⟨hjs, lt_of_le_of_ne hij hji.symm, hjp⟩
    calc
      _ = ∑ j ∈ s.filter (fun j => i < j), if p i ∧ p j then w else 0 := by
        simp only [hip, true_and]
        rw [sum_const_on_filter, hfilter, Finset.card_erase_of_mem hi]
      _ ≤ _ := Finset.single_le_sum (fun j _ => hrow j) his
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [Finset.card_empty, Nat.zero_sub, Nat.cast_zero, mul_zero]
    exact Finset.sum_nonneg fun i _ => hrow i

/-- The multiplicity counts even positions containing the site. -/
theorem even_overlap_boundary_formula (L : ℕ) (g : ContactGraph)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    let even := g.parityClass false
    let count := fun x => (even.filter fun i => x ∈ A i).card
    let excess := fun x => attachWeight L (g.oddUnion A) x * ((count x - 1 : ℕ) : ℝ)
    Summable excess ∧ sharedBoundary L g A = ∑' x, excess x ∧ 0 ≤ sharedBoundary L g A ∧
      sharedBoundary L g A ≤ ∑ j ∈ g.parityClass true, ∑ i ∈ even,
        ∑ i' ∈ even.filter (fun i' => i < i'), (mergeRate L (A j) (A i ∩ A i')).toReal := by
  classical
  intro even count excess
  let U := g.evenUnion A
  let w := attachWeight L (g.oddUnion A)
  have hsub (i : Fin g.n) (hi : i ∈ even) : A i ⊆ U :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  have hzero (x : Fin 6 → ℤ) (hx : x ∉ U) : excess x = 0 := by
    have hc : count x = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hie, hxi⟩ := Finset.mem_filter.mp hi
      exact hx (hsub i hie hxi)
    change w x * ((count x - 1 : ℕ) : ℝ) = 0
    simp [hc]
  have hs : HasSum excess (∑ x ∈ U, excess x) := hasSum_sum_of_ne_finset_zero hzero
  have hrate (B : Finset (Fin 6 → ℤ)) :
      mergeRate L B (g.oddUnion A) = ENNReal.ofReal (∑ x ∈ B, w x) := by
    rw [Auxiliary45.mergeRate_symm L B (g.oddUnion A), mergeRate_finset_as_ofReal]
  have hrateReal (B : Finset (Fin 6 → ℤ)) :
      (mergeRate L B (g.oddUnion A)).toReal = ∑ x ∈ B, w x := by
    rw [Auxiliary45.mergeRate_symm L B (g.oddUnion A), mergeRate_finset_toReal]
  have hboundary : sharedBoundary L g A = (∑ i ∈ even, ∑ x ∈ A i, w x) - ∑ x ∈ U, w x := by
    change (∑ i ∈ even, mergeRate L (A i) (g.oddUnion A)).toReal -
        (mergeRate L U (g.oddUnion A)).toReal = _
    rw [ENNReal.toReal_sum (fun i _ => by rw [hrate]; exact ENNReal.ofReal_ne_top)]
    simp only [hrateReal]
  have hform : sharedBoundary L g A = ∑ x ∈ U, excess x := by
    rw [hboundary, Finset.sum_congr rfl (fun i hi => sum_eq_sum_indicator w (hsub i hi)),
      Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hcount : 1 ≤ count x := by
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
    change (∑ i ∈ even, if x ∈ A i then w x else 0) - w x =
      w x * ((count x - 1 : ℕ) : ℝ)
    rw [sum_const_on_filter, Nat.cast_sub hcount, Nat.cast_one]
    exact (mul_sub_one (w x) (count x : ℝ)).symm
  refine ⟨hs.summable, hform.trans hs.tsum_eq.symm, ?_, ?_⟩
  · rw [hform]
    exact Finset.sum_nonneg fun x _ => mul_nonneg
      (attachWeight_nonneg L (g.oddUnion A) x) (Nat.cast_nonneg _)
  · rw [hform]
    calc
      _ ≤ ∑ x ∈ U, ∑ j ∈ g.parityClass true,
          attachWeight L (A j) x * ((count x - 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (attachWeight_biUnion_le L (g.parityClass true) A x) (Nat.cast_nonneg _)
      _ = ∑ j ∈ g.parityClass true, ∑ x ∈ U,
          attachWeight L (A j) x * ((count x - 1 : ℕ) : ℝ) := Finset.sum_comm
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          _ ≤ ∑ x ∈ U, ∑ i ∈ even, ∑ i' ∈ even.filter (fun i' => i < i'),
              if x ∈ A i ∩ A i' then attachWeight L (A j) x else 0 := by
            refine Finset.sum_le_sum fun x _ => ?_
            simpa only [Finset.mem_inter] using
              excess_le_pair_sum even (fun i => x ∈ A i) (attachWeight_nonneg L (A j) x)
          _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [← Finset.coe_inter, mergeRate_finset_toReal]
            exact (sum_eq_sum_indicator _ (Finset.inter_subset_left.trans (hsub i hi))).symm

end Z6
