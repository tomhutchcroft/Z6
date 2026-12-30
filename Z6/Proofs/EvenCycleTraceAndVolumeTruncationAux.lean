module

public import Mathlib
public import Z6.Defs.Sec6
import Z6.Foundations.SquareDiagram
import TauCeti.Analysis.Fourier.Monomial
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-! # Real-space expansion of the alternating cycle -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary170

abbrev Site := Fin 6 → ℤ

theorem prod_tsum_weights {n : ℕ} {X : Fin n → Type*} (w : (i : Fin n) → X i → ℝ≥0∞) :
    (∑' u : (i : Fin n) → X i, ∏ i, w i (u i)) = ∏ i, ∑' x, w i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv X).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    exact ENNReal.tsum_mul_right

@[expose] def even {m : ℕ} (j : Fin m) : Fin (2*m) := ⟨2*j.val, by omega⟩
@[expose] def odd {m : ℕ} (j : Fin m) : Fin (2*m) := ⟨2*j.val+1, by omega⟩
@[expose] def half {m : ℕ} (i : Fin (2*m)) : Fin m := ⟨i.val/2, by omega⟩

private def parityEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) where
  toFun := Sum.elim even odd
  invFun i := if i.val % 2 = 1 then .inr (half i) else .inl (half i)
  left_inv j := by
    cases j <;> simp [even, odd, half]
    exact Fin.ext (by dsimp; omega)
  right_inv i := by
    dsimp only
    split_ifs with h <;> apply Fin.ext <;> simp [even, odd, half] <;> omega

theorem prod_pairs {m : ℕ} {R : Type*} [CommMonoid R] (f : Fin (2*m) → R) :
    ∏ i, f i = ∏ j, f (even j) * f (odd j) := by
  rw [← (parityEquiv m).prod_comp, Fintype.prod_sum_type, Finset.prod_mul_distrib]
  rfl

private theorem rotate_even {m : ℕ} (j : Fin m) : finRotate (2*m) (even j) = odd j := by
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add_one_of_lt' (i := even j) (by dsimp [even]; omega)]
  rfl

private theorem rotate_odd {m : ℕ} [NeZero m] (j : Fin m) :
    finRotate (2*m) (odd j) = even (j+1) := by
  apply Fin.ext
  rw [finRotate_apply]
  change (2*j.val+1 + 1 % (2*m)) % (2*m) = 2*((j.val + 1 % m) % m)
  rw [Nat.add_mod_mod, Nat.add_mod_mod, show 2*j.val+1+1 = 2*(j.val+1) by omega,
    Nat.mul_mod_mul_left]

private theorem odd_neighbours {m : ℕ} [NeZero m] (A : Fin (2*m) → Finset Site) (j : Fin m) :
    (ContactGraph.cycle m).evenNeighbourUnion A (odd j) = A (even j) ∪ A (even (j+1)) := by
  classical
  ext x
  simp only [ContactGraph.evenNeighbourUnion, Finset.mem_biUnion, Finset.mem_filter,
    ContactGraph.cycle, Prod.mk.injEq, Finset.mem_union]
  constructor
  · rintro ⟨i, ⟨_, _, e, h | h⟩, hx⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (rotate_odd j ▸ hx)
    · obtain ⟨rfl, hi⟩ := h
      exact Or.inl ((finRotate _).injective (hi.trans (rotate_even j).symm) ▸ hx)
  · rintro (hx | hx)
    · exact ⟨even j, ⟨Finset.mem_univ _, by simp [even], even j, Or.inr ⟨rfl, rotate_even j⟩⟩, hx⟩
    · exact ⟨even (j+1), ⟨Finset.mem_univ _, by simp [even], odd j, Or.inl ⟨rfl, rotate_odd j⟩⟩, hx⟩

private theorem lintegral_independent {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω : Option ι → Ω, ∏ i, f i (ω (some i)) ∂Measure.pi fun _ => μ) =
      ∏ i, ∫⁻ ω, f i ω ∂μ := by
  classical
  let F : Option ι → Ω → ℝ≥0∞ := Option.elim' (fun _ => 1) f
  have hF (i : Option ι) : Measurable (F i) := by cases i <;> simp [F, hf]
  have h := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (ω : Option ι → Ω) => F i (ω i))
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ => μ) (fun i => (hF i).aemeasurable))
    (fun i => (hF i).comp (measurable_pi_apply i))
  simpa only [(measurePreserving_eval (fun _ => μ) _).lintegral_comp (hF _), Fintype.prod_option, F,
    Option.elim'_none, Option.elim'_some, one_mul, lintegral_const, measure_univ, mul_one] using h

abbrev Config := Bond → Bool
abbrev EdgeLabels := Site × Site

@[expose] noncomputable def edgeWeight (L : ℕ) (A C : Finset Site) (u : EdgeLabels) : ℝ≥0∞ :=
  if u.1 ∈ A ∧ u.2 ∈ C then ENNReal.ofReal (interaction L (u.2 - u.1)) else 0

private theorem count_vertices {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset Site) :
    (∑' v : (i : Fin n) → Fin (a i) → Site,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) =
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i := by
  rw [prod_tsum_weights (fun i (v : Fin (a i) → Site) => ∏ s, if v s ∈ A i then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_tsum_weights (fun (_ : Fin (a i)) (x : Site) => if x ∈ A i then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_sum (s := A i) (fun x hx => ite_eq_right hx)]
  simp

private theorem label_integrand (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (A : Fin g.n → Finset Site) (F : (Fin g.m → EdgeLabels) → ℝ≥0∞)
    (η : Fin g.n → Config) :
    labelledWeight L g a (fun _ _ ℓ _ => F ℓ) η A =
      ∑' ℓ, (∏ e, edgeWeight L (A (g.ends e).1) (A (g.ends e).2) (ℓ e)) *
        (∏ i, ((A i).card : ℝ≥0∞)^a i) * F ℓ := by
  unfold labelledWeight
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, count_vertices, edgeWeight]

private theorem expose_coordinates {n e : ℕ} (μ : Measure Config) [IsProbabilityMeasure μ]
    (root : Fin n) (Q : (Fin n → Finset Site) → Fin n → Config → Prop)
    [∀ A i, DecidablePred (Q A i)]
    (F : (Fin n → Finset Site) → (Fin e → EdgeLabels) → Fin n → Config → ℝ≥0∞)
    (E : (Fin n → Finset Site) → (Fin e → EdgeLabels) → ℝ≥0∞)
    (hm : ∀ A ℓ i, Measurable fun ω => if Q A i ω then F A ℓ i ω else 0) :
    (∫⁻ ω : Option (Fin n) → Config, ∑' A : Fin n → Finset Site,
      if (∀ i, Q A i (ω (some i))) ∧ 0 ∈ A root then
        (∑' ℓ, E A ℓ * ∏ i, F A ℓ i (ω (some i))) / ((A root).card : ℝ≥0∞)
      else 0 ∂Measure.pi fun _ => μ) =
      ∑' A : Fin n → Finset Site, if 0 ∈ A root then
        (∑' ℓ, E A ℓ * ∏ i, ∫⁻ ω, if Q A i ω then F A ℓ i ω else 0 ∂μ) /
          ((A root).card : ℝ≥0∞) else 0 := by
  classical
  let T A ℓ i (ω : Config) := if Q A i ω then F A ℓ i ω else 0
  let V (A : Fin n → Finset Site) (ω : Option (Fin n) → Config) :=
    if 0 ∈ A root then
      (∑' ℓ, E A ℓ * ∏ i, T A ℓ i (ω (some i))) / ((A root).card : ℝ≥0∞) else 0
  have mprod A ℓ : Measurable (fun ω : Option (Fin n) → Config => ∏ i, T A ℓ i (ω (some i))) :=
    Finset.measurable_prod _ fun i _ => (hm A ℓ i).comp (measurable_pi_apply _)
  have mV A : Measurable (V A) := by
    by_cases h : 0 ∈ A root <;> simp only [V, h, ite_true, ite_false]
    · exact (Measurable.tsum fun ℓ => (mprod A ℓ).const_mul _).div_const _
    · exact measurable_const
  calc
    _ = ∫⁻ ω, ∑' A, V A ω ∂Measure.pi fun _ => μ := by
      refine lintegral_congr fun ω => tsum_congr fun A => ?_
      by_cases h : ∀ i, Q A i (ω (some i)) <;> simp [V, T, Fintype.prod_ite_zero, h]
    _ = _ := by
      rw [lintegral_tsum (fun A => (mV A).aemeasurable)]
      refine tsum_congr fun A => ?_
      by_cases h : 0 ∈ A root <;> simp only [V, h, ite_false, ite_true, lintegral_zero]
      simp only [div_eq_mul_inv, lintegral_mul_const _ (Measurable.tsum fun ℓ => (mprod A ℓ).const_mul _),
        lintegral_tsum (fun ℓ => ((mprod A ℓ).const_mul _).aemeasurable), lintegral_const_mul _ (mprod A _),
        T, lintegral_independent μ _ (hm A _)]

abbrev Tuple (m : ℕ) := Fin (2*m) → Finset Site
abbrev Labels (m : ℕ) := Fin (2*m) → EdgeLabels

@[expose] def rowLaw {m : ℕ} (A : Tuple m) (i : Fin (2*m)) (ω : Config) : Prop :=
  if (ContactGraph.cycle m).odd i then (A i : Set Site) ∈
    clustersOff ((ContactGraph.cycle m).evenNeighbourUnion A i) ω
  else (A i : Set Site) ∈ clusters ω

@[expose] noncomputable def rowTest {m : ℕ}
    (f : Fin (2*m) → Finset Site → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0)
    (η : Fin (2*m) → Config) (A : Tuple m) (ℓ : Labels m) (i : Fin (2*m)) : ℝ≥0∞ :=
  f i (A i) * (if (ContactGraph.cycle m).odd i then
    (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2*m)).symm i)).2 (ℓ i).1) : ℝ≥0∞) else 1)

@[expose] noncomputable def effective {m : ℕ} (A : Tuple m) (i : Fin (2*m)) (ω : Config) :=
  if (ContactGraph.cycle m).odd i then closeAt ((ContactGraph.cycle m).evenNeighbourUnion A i) ω else ω

@[expose] noncomputable def raw {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*m) → ℕ) (f : Fin (2*m) → Finset Site → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) :=
  exposureSum L β (ContactGraph.cycle m) (even 0)
    (fun ω A => ∀ i, rowLaw A i (ω (some i)))
    (fun ω A i => effective A i (ω (some i))) a
    (fun η A ℓ _ => ∏ i, rowTest f test η A ℓ i)

private theorem clustersOff_empty (ω : Config) : clustersOff ∅ ω = clusters ω := by
  have h : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  ext C
  simp [clustersOff, clusters, h, eq_comm]

@[expose] noncomputable def offTest (U E : Finset Site) (t : ℕ → ℝ≥0) (x y : Site)
    (ω : Config) : ℝ≥0∞ :=
  if (E : Set Site) ∈ clustersOff U ω then (t (pivotalDist (closeAt U ω) x y) : ℝ≥0∞) else 0

theorem measurable_offTest (U E : Finset Site) (t : ℕ → ℝ≥0) (x y : Site) :
    Measurable (offTest U E t x y) := by
  change Measurable ({ω : Config | (E : Set Site) ∈ clustersOff U ω}.indicator
    (fun ω => (t (pivotalDist (closeAt U ω) x y) : ℝ≥0∞)))
  exact ((measurable_of_countable (f := fun n => (t n : ℝ≥0∞))).comp
    ((Auxiliary107.pivotalDist_measurable x y).comp (measurable_closeAt U))).indicator
    (Auxiliary45.measurableSet_mem_clustersOff U E)

@[expose] noncomputable def J (L : ℕ) (β : ℝ≥0) (A E C : Finset Site)
    (t : ℕ → ℝ≥0) (l r : EdgeLabels) : ℝ≥0∞ :=
  edgeWeight L A E l * edgeWeight L E C r *
    ∫⁻ ω, offTest (A ∪ C) E t l.2 r.1 ω ∂percolationMeasure L β

private def twoRows (m : ℕ) (α : Type*) : (Fin (2*m) → α) ≃ ((Fin m → α) × (Fin m → α)) :=
  ((parityEquiv m).symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem tsum_twoRows {m : ℕ} {α : Type*} (F : (Fin m → α) → (Fin m → α) → ℝ≥0∞) :
    (∑' u : Fin (2*m) → α, F (fun j => u (even j)) (fun j => u (odd j))) =
      ∑' v, ∑' w, F v w :=
  ((twoRows m α).tsum_eq (fun p => F p.1 p.2)).trans tsum_prod

private theorem row_split {α : Type*} {m : ℕ} (F : Fin m → α → α → ℝ≥0∞) :
    (∑' u : Fin (2*m) → α, ∏ j, F j (u (even j)) (u (odd j))) =
      ∏ j, ∑' x, ∑' y, F j x y := by
  rw [tsum_twoRows (fun v w => ∏ j, F j (v j) (w j))]
  have h (v : Fin m → α) := prod_tsum_weights (fun j x => F j (v j) x)
  simp_rw [h]
  exact prod_tsum_weights (fun j x => ∑' y, F j x y)

@[expose] noncomputable def atomWeight {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (t : Fin m → ℕ → ℝ≥0) (A : Tuple m) :=
  (if 0 ∈ A (even 0) then (∏ j, Auxiliary93.shapeProb L β ∅ (A (even j)) *
    ∑' l, ∑' r, J L β (A (even j)) (A (odd j)) (A (even (j+1))) (t j) l r) / (A (even 0)).card else 0)

/-- The shape-tuple law is independent of the volume marks. -/
private theorem raw_split {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*m) → ℕ) (f : Fin (2*m) → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :
    let w := fun i (D : Finset Site) => (D.card : ℝ≥0∞)^a i * f i D
    raw L β a f t = ∑' A : Tuple m, if 0 ∈ A (even 0) then
      (∏ j, (Auxiliary93.shapeProb L β ∅ (A (even j)) * w (even j) (A (even j)) * w (odd j) (A (odd j))) *
        ∑' l, ∑' r, J L β (A (even j)) (A (odd j)) (A (even (j+1))) (t j) l r) / (A (even 0)).card else 0 := by
  classical
  dsimp only
  let g := ContactGraph.cycle m
  let E := fun (A : Tuple m) (ℓ : Labels m) =>
    (∏ i, edgeWeight L (A i) (A (finRotate (2*m) i)) (ℓ i)) *
      ∏ i, ((A i).card : ℝ≥0∞)^a i
  let F := fun (A : Tuple m) (ℓ : Labels m) (i : Fin (2*m)) (ω : Config) =>
    rowTest f t (fun k => effective A k ω) A ℓ i
  have hm A ℓ i : Measurable (fun ω => if rowLaw A i ω then F A ℓ i ω else 0) := by
    dsimp only [F, rowLaw, rowTest, effective]
    split_ifs
    · apply Measurable.ite (Auxiliary45.measurableSet_mem_clustersOff _ _)
      · exact measurable_const.mul ((measurable_of_countable (f := fun n => (t (half i) n : ℝ≥0∞))).comp
          ((Auxiliary107.pivotalDist_measurable _ _).comp (measurable_closeAt _)))
      · exact measurable_const
    · apply Measurable.ite _ measurable_const measurable_const
      simpa only [clustersOff_empty] using Auxiliary45.measurableSet_mem_clustersOff ∅ (A i)
  have hraw : raw L β a f t = ∑' A : Tuple m, if 0 ∈ A (even 0) then
      (∑' ℓ, E A ℓ * ∏ i, ∫⁻ ω, if rowLaw A i ω then F A ℓ i ω else 0 ∂percolationMeasure L β) /
        ((A (even 0)).card : ℝ≥0∞) else 0 := by
    refine Eq.trans ?_ (expose_coordinates (e := 2*m) (percolationMeasure L β) (even 0) rowLaw F E hm)
    unfold raw exposureSum
    refine lintegral_congr fun ω => tsum_congr fun A => ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    congr 1
    exact label_integrand L g a A
        (fun ℓ => ∏ i, F A ℓ i (ω (some i))) (fun i => effective A i (ω (some i)))
  rw [hraw]
  let w := fun i (A : Finset Site) => (A.card : ℝ≥0∞)^a i * f i A
  let B := fun (A : Tuple m) j => A (even j)
  let O := fun (A : Tuple m) j => A (odd j)
  have pair (A : Tuple m) (ℓ : Labels m) :
      E A ℓ * (∏ i, ∫⁻ ω, if rowLaw A i ω then F A ℓ i ω else 0 ∂percolationMeasure L β) =
        ∏ j, (Auxiliary93.shapeProb L β ∅ (B A j) * w (even j) (B A j) * w (odd j) (O A j)) *
          J L β (B A j) (O A j) (B A (j+1)) (t j) (ℓ (even j)) (ℓ (odd j)) := by
    have he j : (∫⁻ ω, if rowLaw A (even j) ω then F A ℓ (even j) ω else 0 ∂percolationMeasure L β) =
        Auxiliary93.shapeProb L β ∅ (B A j) * f (even j) (B A j) := by
      have hpar : (ContactGraph.cycle m).odd (even j) = false := by simp [ContactGraph.cycle, even]
      simp only [F, rowTest, rowLaw, hpar, Bool.false_eq_true, ite_false, mul_one]
      change (∫⁻ ω, {ω : Config | (B A j : Set Site) ∈ clusters ω}.indicator
        (fun _ => f (even j) (B A j)) ω ∂_) = _
      rw [lintegral_indicator_const]
      · simp only [Auxiliary93.shapeProb, clustersOff_empty, mul_comm]
      · simpa only [clustersOff_empty] using Auxiliary45.measurableSet_mem_clustersOff ∅ (B A j)
    have ho j : (∫⁻ ω, if rowLaw A (odd j) ω then F A ℓ (odd j) ω else 0 ∂percolationMeasure L β) =
        f (odd j) (O A j) * ∫⁻ ω, offTest (B A j ∪ B A (j+1)) (O A j) (t j)
          (ℓ (even j)).2 (ℓ (odd j)).1 ω ∂percolationMeasure L β := by
      have hp : (ContactGraph.cycle m).odd (odd j) = true := by simp [ContactGraph.cycle, odd]
      have hh : half (odd j) = j := by apply Fin.ext; dsimp [odd, half]; omega
      rw [← lintegral_const_mul _ (measurable_offTest ..)]
      refine lintegral_congr fun ω => ?_
      have hpred := (finRotate _).symm_apply_eq.mpr (rotate_even j).symm
      simp only [F, rowTest, effective, rowLaw, hp, ite_true, odd_neighbours, hh, hpred,
        offTest, B, O, mul_ite, mul_zero]
    simp only [E, prod_pairs, ← Finset.prod_mul_distrib, rotate_even, rotate_odd, he, ho]
    exact Finset.prod_congr rfl fun j _ => by dsimp [J, B, O, w]; ac_rfl
  simp_rw [pair]
  have hrow (A : Tuple m) := row_split (fun j l r =>
    (Auxiliary93.shapeProb L β ∅ (B A j) * w (even j) (B A j) * w (odd j) (O A j)) *
      J L β (B A j) (O A j) (B A (j+1)) (t j) l r)
  simp only [hrow, ENNReal.tsum_mul_left, w, B, O]

theorem raw_atomic {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*m) → ℕ) (f : Fin (2*m) → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :
    raw L β a f t = ∑' A : Tuple m, atomWeight L β t A * ∏ i, ((A i).card : ℝ≥0∞)^a i * f i (A i) := by
  rw [raw_split]
  refine tsum_congr fun A => ?_
  unfold atomWeight
  split_ifs
  · simp only [prod_pairs (fun i => ((A i).card : ℝ≥0∞)^a i * f i (A i)), Finset.prod_mul_distrib,
      div_eq_mul_inv]
    ac_rfl
  · simp

theorem raw_formula {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*m) → ℕ) (f : Fin (2*m) → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :
    raw L β a f t = ∑' B : Fin m → Finset Site, if 0 ∈ B 0 then
      (∏ j, (Auxiliary93.shapeProb L β ∅ (B j) * ((B j).card : ℝ≥0∞)^a (even j) * f (even j) (B j)) *
        (∑' E : Finset Site, ((E.card : ℝ≥0∞)^a (odd j) * f (odd j) E) *
          ∑' l, ∑' r, J L β (B j) E (B (j+1)) (t j) l r)) / ((B 0).card : ℝ≥0∞) else 0 := by
  rw [raw_split]
  let w := fun i (D : Finset Site) => (D.card : ℝ≥0∞)^a i * f i D
  rw [tsum_twoRows (fun B O => if 0 ∈ B 0 then
    (∏ j, (Auxiliary93.shapeProb L β ∅ (B j) * w (even j) (B j) * w (odd j) (O j)) *
      (∑' l, ∑' r, J L β (B j) (O j) (B (j+1)) (t j) l r)) / ((B 0).card : ℝ≥0∞) else 0)]
  refine tsum_congr fun B => ?_
  split_ifs
  · simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, mul_assoc]
    rw [prod_tsum_weights (fun j z => Auxiliary93.shapeProb L β ∅ (B j) *
      (w (even j) (B j) * (w (odd j) z * ∑' l, ∑' r, J L β (B j) z (B (j+1)) (t j) l r)))]
    simp only [ENNReal.tsum_mul_left, w, mul_assoc]
  · simp

theorem sum_labels (L : ℕ) (A E C : Finset Site) (v : Site → Site → ℝ≥0∞) :
    (∑' l : EdgeLabels, ∑' r : EdgeLabels,
      edgeWeight L A E l * edgeWeight L E C r * v l.2 r.1) =
      ∑ x ∈ E, ∑ y ∈ E, ENNReal.ofReal (attachWeight L A x) *
        ENNReal.ofReal (attachWeight L C y) * v x y := by
  classical
  rw [tsum_eq_sum (s := A ×ˢ E) (fun l hl => by simp [edgeWeight,
    show ¬ (l.1 ∈ A ∧ l.2 ∈ E) by simpa using hl])]
  have hi l : (∑' r : EdgeLabels, edgeWeight L A E l * edgeWeight L E C r * v l.2 r.1) =
      ∑ r ∈ E ×ˢ C, edgeWeight L A E l * edgeWeight L E C r * v l.2 r.1 :=
    tsum_eq_sum (fun r hr => by simp [edgeWeight, show ¬ (r.1 ∈ E ∧ r.2 ∈ C) by simpa using hr])
  simp_rw [hi, Finset.sum_product]
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun a ha => ?_
  simp only [edgeWeight, ha, hc, hx, hy, and_self, ite_true]
  rw [← Bridge.interaction_neg L (c-y), neg_sub]

@[expose] noncomputable def Kpos (L : ℕ) (β : ℝ≥0) (n : ℕ) (t : ℕ → ℝ≥0)
    (A C : Finset Site) :=
  ∑' E : Finset Site, ENNReal.ofReal (normalizedVolume L β E ^ n) *
    ∑' l, ∑' r, J L β A E C t l r

private theorem sum_edge (L : ℕ) (A C : Finset Site) :
    (∑' l : EdgeLabels, edgeWeight L A C l) = mergeRate L A C := by
  rw [tsum_eq_sum (s := A ×ˢ C) (fun l hl => by simp [edgeWeight, show ¬ (l.1 ∈ A ∧ l.2 ∈ C) by simpa using hl]),
    Finset.sum_product]
  rw [mergeRate, Finset.tsum_subtype' A (fun a => ∑' b : (C : Set Site), ENNReal.ofReal (interaction L (b-a)))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.tsum_subtype' C (fun b => ENNReal.ofReal (interaction L (b-a)))]
  exact Finset.sum_congr rfl fun c hc => by simp [edgeWeight, ha, hc]

theorem Kpos_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Finset Site) : Kpos L β n t A C < ⊤ := by
  let U := A ∪ C
  have ho (E : Finset Site) (x y : Site) :
      (∫⁻ ω, offTest U E t x y ω ∂percolationMeasure L β) ≤ Auxiliary93.shapeProb L β U E := by
    rw [Auxiliary93.shapeProb, ← lintegral_indicator_one (Auxiliary45.measurableSet_mem_clustersOff U E)]
    refine lintegral_mono fun ω => ?_
    simp only [offTest, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs
    · exact_mod_cast ht _
    · rfl
  have hζ := one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hvol (E : Finset Site) : ENNReal.ofReal (normalizedVolume L β E ^ n) ≤ (E.card : ℝ≥0∞)^n := by
    unfold normalizedVolume
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rw [ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hζ))]
    apply pow_le_pow_left'
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal
      (div_le_self (Nat.cast_nonneg E.card) hζ)
  have hm : (∑' E : Finset Site, Auxiliary93.rootedMass L β E * (E.card : ℝ≥0∞)^n) < ⊤ := by
    have h := Auxiliary93.root_mass_lintegral hb (fun E => (E.encard : ℝ≥0∞)^n)
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← pow_succ'] at h
    rw [← h]
    exact volumeMoment_lt_top hb (n+1)
  have hsum := Auxiliary93.edge_row_finite hL β U (fun E => (E.card : ℝ≥0∞)^n)
    (fun E z => by rw [Finset.card_image_of_injective _ (add_left_injective _)]) hm
  apply lt_of_le_of_lt (tsum_le_tsum fun E => ?_) hsum
  have hAC : mergeRate L A E ≤ mergeRate L U E := by
    rw [Auxiliary45.mergeRate_symm, Auxiliary45.mergeRate_symm L (U : Set Site)]
    exact Auxiliary2966.mergeRate_mono L E (by exact_mod_cast Finset.subset_union_left)
  have hCE := Auxiliary243.mergeRate_le_card hL E (C : Set Site)
  calc
    ENNReal.ofReal (normalizedVolume L β E ^ n) * (∑' l, ∑' r, J L β A E C t l r) ≤
        (E.card : ℝ≥0∞)^n * (∑' l, ∑' r, edgeWeight L A E l * edgeWeight L E C r * Auxiliary93.shapeProb L β U E) :=
      mul_le_mul' (hvol E) (tsum_le_tsum fun l => tsum_le_tsum fun r => mul_le_mul_right (ho E _ _) _)
    _ = (E.card : ℝ≥0∞)^n * (mergeRate L A E * mergeRate L E C * Auxiliary93.shapeProb L β U E) := by
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, sum_edge]
    _ ≤ _ := by
      unfold Auxiliary93.edge
      grw [hAC, hCE]
      exact le_of_eq (by ac_rfl)

private theorem finite_cluster_tsum {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (U : Finset Site) (ω : Config) (F : Set Site → R) (hf : ∀ E, ¬ E.Finite → F E = 0) :
    (∑' E : clustersOff U ω, F E) =
      ∑' E : Finset Site, if (E : Set Site) ∈ clustersOff U ω then F E else 0 := by
  classical
  rw [tsum_subtype (clustersOff U ω) F,
    ← tsum_subtype_eq_of_support_subset (s := {E : Set Site | E.Finite})
      (f := (clustersOff U ω).indicator F) (by
        intro E hE
        by_contra h
        exact hE (by simp [Set.indicator_apply, hf E h]))]
  exact (Auxiliary45.finsetFiniteEquiv.tsum_eq _).symm

theorem Kpos_kernel {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Finset Site) :
    markedContactKernel L β (fun η E x y =>
      finLift (fun D => (normalizedVolume L β D : ℂ)^n) E * (t (pivotalDist η x y) : ℂ)) A C =
        ((Kpos L β n t A C).toReal : ℂ) := by
  let V (E : Finset Site) := ENNReal.ofReal (normalizedVolume L β E ^ n)
  let w (x y : Site) := ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L C y)
  let T (E : Finset Site) (ω : Config) :=
    V E * ∑ x ∈ E, ∑ y ∈ E, w x y * offTest (A ∪ C) E t x y ω
  have hT E : Measurable (T E) := measurable_const.mul (Finset.measurable_sum _ fun x _ =>
    Finset.measurable_sum _ fun y _ => (measurable_offTest _ _ _ _ _).const_mul _)
  have hpos : Kpos L β n t A C = ∫⁻ ω, ∑' E, T E ω ∂percolationMeasure L β := by
    rw [lintegral_tsum (fun E => (hT E).aemeasurable)]
    refine tsum_congr fun E => ?_
    unfold J
    rw [sum_labels L A E C (fun x y => ∫⁻ ω, offTest (A ∪ C) E t x y ω ∂percolationMeasure L β)]
    simp only [T, w, V, lintegral_const_mul _ (Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun y _ => (measurable_offTest _ _ _ _ _).const_mul _)]
    congr 1
    rw [lintegral_finsetSum _ (fun x _ => (Finset.measurable_sum _ fun y _ =>
      (measurable_offTest _ _ _ _ _).const_mul _))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_finsetSum _ (fun y _ => (measurable_offTest _ _ _ x y).const_mul _)]
    exact Finset.sum_congr rfl fun y _ => (lintegral_const_mul _ (measurable_offTest _ _ _ x y)).symm
  have hfinite := Kpos_finite hL hb n t ht A C
  rw [hpos] at hfinite ⊢
  have hmeas : Measurable (fun ω => ∑' E, T E ω) := Measurable.tsum hT
  rw [← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinite.ne), ← integral_complex_ofReal]
  unfold markedContactKernel
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  let Vc := fun E : Set Site => finLift (fun D => (normalizedVolume L β D : ℂ)^n) E
  let F := fun E : Set Site => ∑' (x : E) (y : E), (attachWeight L A x : ℂ) *
    (attachWeight L C y : ℂ) * (Vc E * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))
  change (∑' E : clustersOff (A ∪ C) ω, F E) = _
  rw [finite_cluster_tsum (A ∪ C) ω F (fun E hE => by simp [F, Vc, finLift, hE])]
  have hw (x y : Site) : w x y ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hxy E x y : w x y * offTest (A ∪ C) E t x y ω ≠ ⊤ :=
    ENNReal.mul_ne_top (hw _ _) (by unfold offTest; split_ifs <;> simp)
  have hx E x := ENNReal.sum_ne_top.mpr (fun y (_ : y ∈ E) => hxy E x y)
  have hne (E : Finset Site) : T E ω ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr (fun x _ => hx E x))
  change _ = ((∑' E, T E ω).toReal : ℂ)
  rw [ENNReal.tsum_toReal_eq hne, Complex.ofReal_tsum]
  refine tsum_congr fun E => ?_
  by_cases he : (E : Set Site) ∈ clustersOff (A ∪ C) ω
  · let q (x y : Site) := (attachWeight L A x : ℂ) * (attachWeight L C y : ℂ) *
        ((normalizedVolume L β E : ℂ)^n * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))
    simp only [he, ite_true, F, Vc, finLift_coe]
    change (∑' (x : (E : Set Site)) (y : (E : Set Site)), q x y) = _
    rw [Finset.tsum_subtype' E (fun x => ∑' y : (E : Set Site), q x y)]
    dsimp only [T]
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun x _ => hx E x)]
    simp_rw [ENNReal.toReal_sum (fun y _ => hxy E _ y)]
    have hz : 0 ≤ normalizedVolume L β E :=
      div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simp only [V, ENNReal.toReal_ofReal (pow_nonneg hz _), Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.tsum_subtype' E (q x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [offTest, he, ite_true, w, q, ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg ..), ENNReal.coe_toReal, Complex.ofReal_mul]
    ring
  · simp [T, offTest, he]

private theorem pivotal_shift (z : Site) (ω : Config) (x y : Site) :
    pivotalDist (shiftConfig z ω) (x+z) (y+z) = pivotalDist ω x y := by
  classical
  have hup (e : Bond) :
      Function.update (shiftConfig z ω) (bondTranslate z e) false =
        shiftConfig z (Function.update ω e false) := by
    funext e'
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e'
    by_cases h : a = e <;> simp [h, shiftConfig_apply_bondTranslate]
  have heq : pivotalBonds (shiftConfig z ω) (x+z) (y+z) =
      (bondTranslate z) '' pivotalBonds ω x y := by
    ext e
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e
    simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, pivotalBonds, Set.mem_ofPred_eq,
      shiftConfig_apply_bondTranslate, hup, add_mem_cluster_shiftConfig_iff]
  rw [pivotalDist, heq, Set.ncard_image_of_injective _ (bondTranslate z).injective, pivotalDist]

private theorem offTest_shift (U E : Finset Site) (t : ℕ → ℝ≥0) (x y z : Site) (ω : Config) :
    offTest (U.image (·+z)) (E.image (·+z)) t (x+z) (y+z) (shiftConfig z ω) =
      offTest U E t x y ω := by
  obtain rfl | ⟨u, hu⟩ := E.eq_empty_or_nonempty
  · have he (D : Finset Site) (v : Config) : (∅ : Set Site) ∉ clustersOff D v := by
      rintro ⟨u, _, hu⟩
      exact Set.notMem_empty u (hu ▸ mem_cluster_self (closeAt D v) u)
    simp only [Finset.image_empty, offTest, Finset.coe_empty, he, ite_false]
  · unfold offTest
    rw [Auxiliary93.mem_shape_event hu, Auxiliary93.mem_shape_event (Finset.mem_image_of_mem (·+z) hu),
      Auxiliary276.clusterOff_shiftConfig, Finset.coe_image, (add_left_injective z).image_injective.eq_iff,
      Auxiliary276.closeAt_shiftConfig, pivotal_shift]

theorem Kpos_shift (L : ℕ) (β : ℝ≥0) (n : ℕ) (t : ℕ → ℝ≥0) (A C : Finset Site) (z : Site) :
    Kpos L β n t (A.image (·+z)) (C.image (·+z)) = Kpos L β n t A C := by
  classical
  unfold Kpos
  rw [← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun E => ?_
  rw [Auxiliary93.translate_apply]
  simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    Finset.card_image_of_injective _ (add_left_injective z)]
  congr 1
  let e := (Equiv.addRight z).prodCongr (Equiv.addRight z)
  rw [← e.tsum_eq]
  refine tsum_congr fun l => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun r => ?_
  have hedge (A C : Finset Site) (l : EdgeLabels) :
      edgeWeight L (A.image (·+z)) (C.image (·+z)) (e l) = edgeWeight L A C l := by
    simp [edgeWeight, e]
  unfold J
  rw [hedge, hedge, ← Finset.image_union]
  congr 1
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp (measurable_offTest ..)]
  exact lintegral_congr (fun ω => offTest_shift ..)

theorem image_eq_vadd (B : Finset Site) (s : Site) : B.image (·+s) = s +ᵥ B := by
  rw [Finset.vadd_finset_def]
  exact congrArg (fun f => B.image f) (funext (fun x => (add_comm x s : x + s = s +ᵥ x)))

private def inc {m : ℕ} [NeZero m] (v : Fin m → Site) (i : Fin m) := v (i+1) - v i
private theorem sum_inc {m : ℕ} [NeZero m] (v : Fin m → Site) : ∑ j, inc v j = 0 := by
  simp only [inc, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin m)) v)

private def based {n : ℕ} (s : Fin n → Site) : Fin (n+1) → Site := Fin.cons 0 s

theorem cast_next {n : ℕ} (i : Fin n) : i.castSucc + 1 = i.succ := by
  exact Fin.ext (Fin.val_add_one_of_lt' (i := i.castSucc) (by simp))

private def incEquiv (n : ℕ) : (Fin n → Site) ≃ {d : Fin (n+1) → Site // ∑ j, d j = 0} where
  toFun s := ⟨inc (based s), sum_inc _⟩
  invFun d := Fin.tail (Fin.partialSum (fun j : Fin n => d.1 j.castSucc))
  left_inv s := by
    have h (j : Fin (n+1)) :
        Fin.partialSum (fun i : Fin n => inc (based s) i.castSucc) j = based s j := by
      induction j using Fin.induction with
      | zero => simp [based]
      | succ i hi => rw [Fin.partialSum_succ, hi, inc, cast_next]; abel
    exact funext fun i => h i.succ
  right_inv d := by
    let v := Fin.partialSum (fun j : Fin n => d.1 j.castSucc)
    have hbase : based (Fin.tail v) = v := by
      have hzero : v 0 = 0 := Fin.partialSum_zero _
      simpa only [hzero, based] using Fin.cons_self_tail v
    apply Subtype.ext
    change inc (based (Fin.tail v)) = d.val
    rw [hbase]
    have hinit (j : Fin n) : inc v j.castSucc = d.val j.castSucc := by
      simp only [inc, cast_next, v, Fin.partialSum_succ, add_sub_cancel_left]
    funext j
    cases j using Fin.lastCases with
    | cast j => exact hinit j
    | last =>
      have h := sum_inc v
      rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun j _ => hinit j)] at h
      have hd := d.property
      rw [Fin.sum_univ_castSucc] at hd
      exact add_left_cancel (h.trans hd.symm)

abbrev Shape := {A : Finset Site // A.Nonempty}

private def shiftedShape (u : Site) : Shape ≃ Shape where
  toFun A := ⟨u +ᵥ A.val, A.property.vadd_finset⟩
  invFun A := ⟨(-u) +ᵥ A.val, A.property.vadd_finset⟩
  left_inv A := Subtype.ext (by simp)
  right_inv A := Subtype.ext (by simp)

@[expose] noncomputable def rootWeight (A : Shape) (v : Site) : ℝ≥0∞ :=
  if v ∈ A.val then (A.val.card : ℝ≥0∞)⁻¹ else 0

private theorem sum_rootWeight (A : Shape) : ∑' u, rootWeight A u = 1 := by
  unfold rootWeight
  simp [tsum_eq_sum (s := A.val) (fun u hu => ite_eq_right hu)]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast A.property.card_ne_zero) (by finiteness)

private theorem rootWeight_shift (A : Shape) (u : Site) :
    rootWeight (shiftedShape (-u) A) 0 = rootWeight A u := by
  have h : (0 : Site) ∈ (-u) +ᵥ A.val ↔ u ∈ A.val := by
    simp [← image_eq_vadd, ← sub_eq_add_neg, sub_eq_zero]
  simp only [rootWeight, shiftedShape, Equiv.coe_fn_mk, h, Finset.card_vadd_finset]

/-- Anchor the first shape and sum over translations of all remaining shapes. -/
theorem reroot_word {m : ℕ} [NeZero m] (H : Fin m → Finset Site → Finset Site → ℝ≥0∞)
    (hshift : ∀ j A B (s : Site), H j (s +ᵥ A) (s +ᵥ B) = H j A B) :
    (∑' B : Fin m → Shape, rootWeight (B 0) 0 * ∏ j, H j (B j).val (B (j+1)).val) =
      ∑' A : Fin m → Shape, ∑' d : Fin m → Site, if ∑ j, d j = 0 then
        ∏ j, rootWeight (A j) 0 * H j (A j).val (d j +ᵥ (A (j+1)).val) else 0 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  let W := fun (A : Fin (n+1) → Shape) (d : Fin (n+1) → Site) =>
    ∏ j, rootWeight (A j) 0 * H j (A j).val (d j +ᵥ (A (j+1)).val)
  have hclosed (A : Fin (n+1) → Shape) :
      (∑' d, if ∑ j, d j = 0 then W A d else 0) = ∑' s : Fin n → Site, W A (inc (based s)) := by
    calc
      _ = ∑' d : {d : Fin (n+1) → Site // ∑ j, d j = 0}, W A d.val :=
        by
          erw [tsum_subtype {d : Fin (n+1) → Site | ∑ j, d j = 0} (W A)]
          exact tsum_congr fun d => by by_cases h : ∑ j, d j = 0 <;> simp [h]
      _ = _ := ((incEquiv n).tsum_eq (fun d => W A d.val)).symm
  change _ = ∑' A, ∑' d, if ∑ j, d j = 0 then W A d else 0
  simp_rw [hclosed]
  rw [tsum_comm]
  have hs (s : Fin n → Site) :
      (∑' A, W A (inc (based s))) = ∑' B : Fin (n+1) → Shape,
        (∏ j, rootWeight (B j) (based s j)) * ∏ j, H j (B j).val (B (j+1)).val := by
    let v := based s
    let e := Equiv.piCongrRight (fun j => shiftedShape (-v j))
    rw [← e.tsum_eq]
    simp only [← Finset.prod_mul_distrib]
    refine tsum_congr fun B => Finset.prod_congr rfl fun j _ => ?_
    change rootWeight (shiftedShape (-v j) (B j)) 0 * H j ((-v j) +ᵥ (B j).val)
      ((v (j+1) - v j) +ᵥ ((-v (j+1)) +ᵥ (B (j+1)).val)) = _
    rw [rootWeight_shift, ← add_vadd, show v (j+1) - v j + -v (j+1) = -v j by abel, hshift]
  simp_rw [hs]
  rw [tsum_comm]
  refine tsum_congr fun B => ?_
  rw [ENNReal.tsum_mul_right]
  congr 1
  simp only [Fin.prod_univ_succ, based, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left,
    prod_tsum_weights (fun j u => rootWeight (B j.succ) u), sum_rootWeight, Finset.prod_const_one,
    mul_one]

@[expose] noncomputable def volumeMark (L : ℕ) (β : ℝ≥0) (n : ℕ) (A : Finset Site) :=
  ENNReal.ofReal (normalizedVolume L β A ^ n)

@[expose] def degrees {m : ℕ} (a b : Fin m → ℕ) (i : Fin (2*m)) :=
  if (ContactGraph.cycle m).odd i then b (half i) else a (half i)

theorem degrees_even {m : ℕ} (a b : Fin m → ℕ) (j : Fin m) : degrees a b (even j) = a j := by
  simp [degrees, ContactGraph.cycle, even, half]

theorem degrees_odd {m : ℕ} (a b : Fin m → ℕ) (j : Fin m) : degrees a b (odd j) = b j := by
  have hh : half (odd j) = j := by apply Fin.ext; dsimp [odd, half]; omega
  rw [degrees, hh, ite_eq_left (by simp [ContactGraph.cycle, odd])]

private theorem tsum_shape {m : ℕ} (F : (Fin m → Finset Site) → ℝ≥0∞)
    (h : ∀ B j, B j = ∅ → F B = 0) :
    ∑' B, F B = ∑' A : Fin m → Shape, F (fun j => (A j).val) := by
  rw [← (@Equiv.subtypePiEquivPi (Fin m) (fun _ => Finset Site) (fun _ A => A.Nonempty)).tsum_eq]
  exact (tsum_subtype_eq_of_support_subset (f := F) (s := {B | ∀ j, (B j).Nonempty})
    (fun B hB j => by_contra fun hn => hB (h B j (Finset.not_nonempty_iff_eq_empty.mp hn)))).symm

theorem raw_volume_formula {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ)
    (t : Fin m → ℕ → ℝ≥0) :
    raw L β (fun _ => 0) (fun i => volumeMark L β (degrees a b i)) t =
      ∑' A : Fin m → Shape, ∑' d : Fin m → Site, if ∑ j, d j = 0 then
        ∏ j, rootWeight (A j) 0 * (Auxiliary93.shapeProb L β ∅ (A j).val * volumeMark L β (a j) (A j).val *
          Kpos L β (b j) (t j) (A j).val (d j +ᵥ (A (j+1)).val)) else 0 := by
  classical
  let H := fun j (A C : Finset Site) =>
    Auxiliary93.shapeProb L β ∅ A * volumeMark L β (a j) A * Kpos L β (b j) (t j) A C
  have hshift j A C (s : Site) : H j (s +ᵥ A) (s +ᵥ C) = H j A C := by
    have hp := Auxiliary93.shapeProb_shift L β ∅ A s
    simp only [Finset.image_empty] at hp
    simp only [H, ← image_eq_vadd, hp, Kpos_shift, volumeMark, normalizedVolume,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ (add_left_injective s)]
  rw [← reroot_word H hshift, raw_formula]
  simp only [pow_zero, mul_one, one_mul, degrees_even, degrees_odd]
  let F := fun B : Fin m → Finset Site => if 0 ∈ B 0 then
    (∏ j, H j (B j) (B (j+1))) / ((B 0).card : ℝ≥0∞) else 0
  change (∑' B, F B) = _
  rw [tsum_shape F]
  · refine tsum_congr fun A => ?_
    simp only [F, rootWeight, div_eq_mul_inv]
    split_ifs <;> simp [mul_comm]
  · intro B j hj
    simp [F, Finset.prod_eq_zero (f := fun k => H k (B k) (B (k+1))) (Finset.mem_univ j) (by simp [H, hj])]

theorem raw_normalized {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ)
    (t : Fin m → ℕ → ℝ≥0) :
    raw L β (fun _ => 0) (fun i => volumeMark L β (a i)) t =
      raw L β a (fun _ _ => 1) t * ENNReal.ofReal ((zetaReal L β)⁻¹ ^ ∑ i, a i) := by
  let k := ENNReal.ofReal (zetaReal L β)⁻¹
  have hz : 0 ≤ (zetaReal L β)⁻¹ := inv_nonneg.mpr (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hv n (A : Finset Site) : volumeMark L β n A = (A.card : ℝ≥0∞)^n * k^n := by
    simp only [volumeMark, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, div_eq_mul_inv, mul_pow, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      ENNReal.ofReal_pow hz, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, k]
  rw [raw_atomic, raw_atomic, ENNReal.ofReal_pow hz, ← Finset.prod_pow_eq_pow_sum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  simp only [pow_zero, one_mul, mul_one, hv, Finset.prod_mul_distrib, mul_assoc, k]

theorem ordinary_raw {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ)
    (t : Fin m → ℕ → ℝ≥0) :
    alternatingCycleMeasure L β m a (fun i n => t (half i) n) =
      (raw L β a (fun _ _ => 1) t).toReal / exposureUnit L β (ContactGraph.cycle m) a := by
  classical
  have hl (ω : Option (Fin (2*m)) → Config) (A : Tuple m) :
      ((∀ i, (ContactGraph.cycle m).odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, (ContactGraph.cycle m).odd i = true → (A i : Set Site) ∈ clustersOff ((ContactGraph.cycle m).evenNeighbourUnion A i) (ω (some i))) =
      (∀ i, rowLaw A i (ω (some i))) := by
    apply propext
    grind [rowLaw]
  unfold alternatingCycleMeasure exposureIe raw
  erw [funext (fun ω => funext (hl ω))]
  congr 3
  funext η A ℓ v
  exact Finset.prod_congr rfl fun i _ => by simp [rowTest, ContactGraph.cycle]

private theorem prod_phase {ι : Type*} (s : Finset ι) (d : ι → Site)
    (θ : UnitAddTorus (Fin 6)) :
    ∏ j ∈ s, mFourier (d j) θ = mFourier (∑ j ∈ s, d j) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | insert i s hi ih => simp [hi, ih, mFourier_add]

private theorem hasSum_prod_coeff {X : Type*} {m : ℕ} (f : Fin m → X → ℂ)
    (hf : ∀ j, Summable (f j)) :
    HasSum (fun u : Fin m → X => ∏ j, f j (u j)) (∏ j, ∑' x, f j x) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).hasSum_iff]
    simp only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have htail := ih (fun j => f j.succ) (fun j => hf j.succ)
    let g := fun u : Fin n → X => ∏ j, f j.succ (u j)
    have hs : Summable (fun p : X × (Fin n → X) => f 0 p.1 * g p.2) :=
      summable_mul_of_summable_norm (f := f 0) (g := g) (hf 0).norm htail.summable.norm
    exact HasSum.mul (f := f 0) (g := g) (hf 0).hasSum htail hs

/-- Absolute convergence at zero permits termwise Haar integration of the Fourier word. -/
theorem closed_fourier {I : Type*} [Countable I] {m : ℕ} (c : I → Fin m → Site → ℝ≥0)
    (hs : ∀ i j, Summable (c i j)) (h0 : Summable fun i => ∏ j, ∑' z, c i j z) :
    let S := ∑' p : I × (Fin m → Site), if ∑ j, p.2 j = 0 then ∏ j, (c p.1 j (p.2 j) : ℝ≥0∞) else 0
    S < ⊤ ∧ (S.toReal : ℂ) = ∫ θ, ∑' i, ∏ j, ∑' z, (c i j z : ℂ) * mFourier z θ := by
  classical
  intro S
  let v (p : I × (Fin m → Site)) := ∏ j, c p.1 j (p.2 j)
  have htotal : (∑' p, (v p : ℝ≥0∞)) ≠ ⊤ := by
    rw [tsum_prod']
    apply ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr h0) (tsum_le_tsum fun i => le_of_eq ?_)
    simp only [v, ENNReal.ofNNReal_finsetProd, prod_tsum_weights (fun j z => (c i j z : ℝ≥0∞))]
    exact Finset.prod_congr rfl fun j _ => ENNReal.tsum_coe_eq (hs i j).hasSum
  have hv := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp htotal)
  let F (p : I × (Fin m → Site)) (θ : UnitAddTorus (Fin 6)) := (v p : ℂ) * mFourier (∑ j, p.2 j) θ
  have hnorm p θ : ‖F p θ‖ = (v p : ℝ) := by simp [F]
  have hF θ : Summable fun p => F p θ := Summable.of_norm (by simpa only [hnorm] using hv)
  have hword θ : (∑' p, F p θ) = ∑' i, ∏ j, ∑' z, (c i j z : ℂ) * mFourier z θ := by
    rw [(hF θ).tsum_prod' (fun i => (hF θ).prod_factor i)]
    refine tsum_congr fun i => ?_
    simp only [F, v, NNReal.coe_prod, Complex.ofReal_prod, ← prod_phase, ← Finset.prod_mul_distrib]
    exact (hasSum_prod_coeff (fun j z => (c i j z : ℂ) * mFourier z θ)
      (fun j => Summable.of_norm (by simpa [norm_mul] using NNReal.summable_coe.mpr (hs i j)))).tsum_eq
  have hcut : S < ⊤ := lt_of_le_of_lt (tsum_le_tsum fun p => show
    (if ∑ j, p.2 j = 0 then ∏ j, (c p.1 j (p.2 j) : ℝ≥0∞) else 0) ≤ (v p : ℝ≥0∞) by
      simp only [v, ENNReal.ofNNReal_finsetProd]; split_ifs <;> simp) htotal.lt_top
  refine ⟨hcut, ?_⟩
  have hint p : Integrable (F p) :=
    (continuous_const.mul (mFourier _).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [← hword]
  rw [← integral_tsum_of_summable_integral_norm hint (by simpa only [hnorm, integral_const, probReal_univ,
    one_smul] using hv)]
  dsimp only [S]
  rw [ENNReal.tsum_toReal_eq (fun p => ((le_tsum _ p).trans_lt hcut).ne), Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [show ∫ θ, F p θ = _ from integral_const_mul _ _, Auxiliary22.integral_mFourier]
  split_ifs <;> simp [v, ENNReal.toReal_prod]

theorem cycle_majorant {X : Type*} {m : ℕ} [NeZero m]
    {w : X → ℝ≥0∞} (hw : ∑' x, w x = 1)
    (r : Fin m → X → ℝ≥0∞) (hr : ∀ j, (∑' x, w x * (r j x)^2) < ⊤) :
    (∑' u : Fin m → X, ∏ j, w (u j) * r j (u j)) < ⊤ := by
  have hrow (j : Fin m) : (∑' x, w x * r j x) ≠ ⊤ := by
    intro heq
    have h := Auxiliary93.weighted_schwarz w (r j)
    rw [heq, hw, one_mul] at h
    simpa using h.trans_lt (hr j)
  rw [prod_tsum_weights (fun j x => w x * r j x)]
  exact ENNReal.prod_lt_top fun j _ => (hrow j).lt_top

theorem norm_volume {L : ℕ} {β : ℝ≥0} {A : Finset Site} (n : ℕ) :
    ‖((normalizedVolume L β A : ℂ) ^ n)‖ₑ = ENNReal.ofReal (normalizedVolume L β A ^ n) := by
  have hZ : 0 ≤ normalizedVolume L β A :=
    div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hZ]

end Z6.Auxiliary170

end
