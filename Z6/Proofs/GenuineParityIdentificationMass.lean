module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Proofs.TripleContactPairMoments

/-!
# Genuine parity identification mass

Conditional on the graph truncation bounds.  Each identification of the closed walk of the even
cycle is a quotient graph with fewer vertices than contacts, all of whose contacts lie on a cycle.
The identified genuine measure is the genuine measure of the quotient graph, in non-loop units,
divided by the loop factor `λ`; the last assertion of the truncation bounds then gives the power.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary167

private theorem count_labels {ι X : Type*} [Fintype ι] (a : ι → ℕ) (A : ι → Finset X) :
    (∑' t : (i : ι) → Fin (a i) → X, ∏ i, ∏ j, if t i j ∈ A i then (1 : ℝ≥0∞) else 0) =
    ∏ i, (↑(A i).card : ℝ≥0∞) ^ a i := by
  let V := Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (a i) => A i
  rw [tsum_eq_sum (s := V)]
  · have he (t) (ht : t ∈ V) :
        (∏ i, ∏ j, if t i j ∈ A i then (1 : ℝ≥0∞) else 0) = 1 := by
      simp only [V, Fintype.mem_piFinset] at ht
      simp [ht]
    rw [Finset.sum_congr rfl he]
    simp [V]
  · intro t ht
    simp only [V, Fintype.mem_piFinset, not_forall] at ht
    obtain ⟨i, j, hj⟩ := ht
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))

/-- The contact factor of the labelled weight. -/
private noncomputable def edgeW (L : ℕ) (g : ContactGraph)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ),
    ∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
      ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0

private theorem lw_eq (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (f : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    labelledWeight L g a (fun _ B _ _ => f B) η A =
      edgeW L g A * (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f A := by
  unfold labelledWeight edgeW
  beta_reduce
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  congr 2
  convert count_labels a A

private theorem measurableSet_occ {n : ℕ} (A : Fin n → Finset (Fin 6 → ℤ)) :
    MeasurableSet {ω : Bond → Bool | ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters ω} := by
  have hclusters (B : Set (Fin 6 → ℤ)) :
      MeasurableSet {ω : Bond → Bool | B ∈ clusters ω} := by
    change MeasurableSet {ω : Bond → Bool | ∃ x, cluster ω x = B}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B
  have : {ω : Bond → Bool | ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters ω} =
      ⋂ i, {ω : Bond → Bool | (A i : Set (Fin 6 → ℤ)) ∈ clusters ω} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun i => hclusters _

/-- The summand of the genuine measure after the shared configuration is integrated out. -/
private noncomputable def Tm (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ)
    (r : Fin g.n) (R : (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (f : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  if R A ∧ (0 : Fin 6 → ℤ) ∈ A r then
    percolationMeasure L β {ω : Bond → Bool | ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters ω} *
      (edgeW L g A * (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f A / (A r).card) else 0

private theorem exposure_formula (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (a : Fin g.n → ℕ) (R : (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (f : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ R A)
      (fun ω _ _ => ω none) a (fun _ A _ _ => f A) =
    ∑' A : Fin g.n → Finset (Fin 6 → ℤ), Tm L β g a r R f A := by
  let w (A : Fin g.n → Finset (Fin 6 → ℤ)) :=
    edgeW L g A * (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f A / (A r).card
  let E := fun A : Fin g.n → Finset (Fin 6 → ℤ) =>
    (fun ω : Option (Fin g.n) → Bond → Bool => ω none) ⁻¹'
      {ω : Bond → Bool | ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters ω}
  have hm (A) : MeasurableSet (E A) := (measurableSet_occ A).preimage (measurable_pi_apply none)
  let u := fun A => if R A ∧ (0 : Fin 6 → ℤ) ∈ A r then w A else 0
  have he (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      (if ((∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ R A) ∧
          (0 : Fin 6 → ℤ) ∈ A r
      then labelledWeight L g a (fun _ B _ _ => f B) (fun _ => ω none) A / (A r).card else 0) =
      (E A).indicator (fun _ => u A) ω := by
    simp only [lw_eq, Set.indicator_apply, E, Set.mem_preimage,
      Set.mem_ofPred_eq, u, w, and_assoc, ite_and]
  unfold exposureSum
  simp_rw [he]
  rw [lintegral_tsum fun A => (measurable_const.indicator (hm A)).aemeasurable]
  refine tsum_congr fun A => ?_
  unfold Tm
  rw [lintegral_indicator_const (hm A)]
  unfold E
  rw [(measurePreserving_eval (fun _ : Option (Fin g.n) => percolationMeasure L β) none).measure_preimage
      (measurableSet_occ A).nullMeasurableSet]
  unfold u
  split_ifs <;> simp [w, mul_comm]

/-- The quotient graph of `g` along a map `q` of positions. -/
@[expose] def quotGraph (g : ContactGraph) {v : ℕ} (q : Fin g.n → Fin v) : ContactGraph :=
  ⟨v, g.m, fun e => (q (g.ends e).1, q (g.ends e).2), fun _ => false, false⟩

/-- The marks of the quotient graph: the sum of the marks over each block. -/
@[expose] def marks (g : ContactGraph) {v : ℕ} (q : Fin g.n → Fin v) (a : Fin g.n → ℕ) : Fin v → ℕ :=
  fun b => ∑ i ∈ Finset.univ.filter (fun i => q i = b), a i

private theorem sum_marks (g : ContactGraph) {v : ℕ} (q : Fin g.n → Fin v) (a : Fin g.n → ℕ) :
    ∑ b, marks g q a b = ∑ i, a i :=
  Finset.sum_fiberwise Finset.univ q a

private theorem prod_cutoff {g : ContactGraph} {v : ℕ} (q : Fin g.n → Fin v)
    (hq : Function.Surjective q) (h : Fin v → ℝ≥0∞) (h01 : ∀ b, h b = 0 ∨ h b = 1) :
    ∏ i, h (q i) = ∏ b, h b := by
  rw [← Finset.prod_fiberwise Finset.univ q (fun i => h (q i))]
  refine Finset.prod_congr rfl fun b _ => ?_
  have hne : (Finset.univ.filter fun i => q i = b).Nonempty := by
    obtain ⟨i, hi⟩ := hq b
    exact ⟨i, by simp [hi]⟩
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.prod_const]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 hne).ne'
  rw [hk, pow_succ]
  rcases h01 b with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem term_eq (L : ℕ) (β : ℝ≥0) (g : ContactGraph) {v : ℕ} (q : Fin g.n → Fin v)
    (hq : Function.Surjective q) (i₀ : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ)
    (A' : Fin v → Finset (Fin 6 → ℤ)) :
    Tm L β g a i₀ (fun A => ∀ i j, A i = A j ↔ q i = q j)
        (fun A => cutoffWeight L β g γ A * 1) (A' ∘ q) =
      Tm L β (quotGraph g q) (marks g q a) (q i₀) (fun A => Function.Injective A)
        (fun A => cutoffWeight L β (quotGraph g q) γ A * 1) A' := by
  have hcond : (∀ i j, (A' ∘ q) i = (A' ∘ q) j ↔ q i = q j) ↔ Function.Injective A' := by
    constructor
    · intro h x y hxy
      obtain ⟨i, rfl⟩ := hq x
      obtain ⟨j, rfl⟩ := hq y
      exact (h i j).1 hxy
    · intro h i j
      exact ⟨fun e => h e, fun e => by rw [Function.comp_apply, Function.comp_apply, e]⟩
  have hset : {ω : Bond → Bool | ∀ i, (((A' ∘ q) i : Finset _) : Set (Fin 6 → ℤ)) ∈ clusters ω} =
      {ω : Bond → Bool | ∀ b, ((A' b : Finset _) : Set (Fin 6 → ℤ)) ∈ clusters ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun h b => by obtain ⟨i, rfl⟩ := hq b; exact h i, fun h i => h _⟩
  have hedge : edgeW L g (A' ∘ q) = edgeW L (quotGraph g q) A' := rfl
  have hprod : (∏ i, (((A' ∘ q) i).card : ℝ≥0∞) ^ a i) =
      ∏ b, ((A' b).card : ℝ≥0∞) ^ marks g q a b := by
    rw [← Finset.prod_fiberwise Finset.univ q (fun i => (((A' ∘ q) i).card : ℝ≥0∞) ^ a i)]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [marks, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i hi => by rw [Function.comp_apply, (Finset.mem_filter.1 hi).2]
  have hcut : cutoffWeight L β g γ (A' ∘ q) = cutoffWeight L β (quotGraph g q) γ A' := by
    unfold cutoffWeight
    exact prod_cutoff q hq (fun b => if flowLambda L β ^ γ ≤ normalizedVolume L β (A' b) then 1 else 0)
      (fun b => by split_ifs <;> simp)
  unfold Tm
  beta_reduce
  rw [hset, hedge, hprod, hcut]
  simp only [hcond]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem identified_eq (L : ℕ) (β : ℝ≥0) (g : ContactGraph) {v : ℕ} (q : Fin g.n → Fin v)
    (hq : Function.Surjective q) (i₀ : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ) :
    exposureSum L β g i₀
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        ∀ i j, A i = A j ↔ q i = q j)
      (fun ω _ _ => ω none) a (withCutoff L β g a γ fun _ _ _ _ => 1) =
    exposureSum L β (quotGraph g q) (q i₀)
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) (marks g q a)
      (withCutoff L β (quotGraph g q) (marks g q a) γ fun _ _ _ _ => 1) := by
  have h1 := exposure_formula L β g i₀ a (fun A => ∀ i j, A i = A j ↔ q i = q j)
    (fun A => cutoffWeight L β g γ A * 1)
  have h2 := exposure_formula L β (quotGraph g q) (q i₀) (marks g q a)
    (fun A => Function.Injective A) (fun A => cutoffWeight L β (quotGraph g q) γ A * 1)
  change exposureSum L β g i₀ _ _ a (fun _ A _ _ => cutoffWeight L β g γ A * 1) =
    exposureSum L β (quotGraph g q) (q i₀) _ _ (marks g q a)
      (fun _ A _ _ => cutoffWeight L β (quotGraph g q) γ A * 1)
  rw [h1, h2]
  let F : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
    Tm L β g a i₀ (fun A => ∀ i j, A i = A j ↔ q i = q j) (fun A => cutoffWeight L β g γ A * 1) A
  have hinj : Function.Injective (fun A' : Fin v → Finset (Fin 6 → ℤ) => A' ∘ q) := by
    intro x y h
    funext b
    obtain ⟨i, rfl⟩ := hq b
    exact congrFun h i
  have hsupp : Function.support F ⊆
      Set.range (fun A' : Fin v → Finset (Fin 6 → ℤ) => A' ∘ q) := by
    intro A hA
    have hc : (∀ i j, A i = A j ↔ q i = q j) ∧ (0 : Fin 6 → ℤ) ∈ A i₀ := by
      by_contra hn
      exact hA (by simp [F, Tm, hn])
    refine ⟨fun b => A (Classical.choose (hq b)), funext fun i => ?_⟩
    exact (hc.1 _ _).2 (Classical.choose_spec (hq (q i)))
  exact ((Function.Injective.tsum_eq hinj (f := F) hsupp).symm).trans
    (tsum_congr fun A' => term_eq L β g q hq i₀ a γ A')

section Rel

variable {g : ContactGraph} (πe : Finpartition (g.parityClass false))
  (πo : Finpartition (g.parityClass true))

/-- Two positions are identified: equal, or in one block of either partition. -/
def Rel (i j : Fin g.n) : Prop :=
  i = j ∨ (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ πo.parts, i ∈ p ∧ j ∈ p

theorem odd_of_even_part {p : Finset (Fin g.n)} (hp : p ∈ πe.parts) {i : Fin g.n} (hi : i ∈ p) :
    g.odd i = false := by
  have := πe.le hp hi
  simpa [ContactGraph.parityClass] using this

theorem odd_of_odd_part {p : Finset (Fin g.n)} (hp : p ∈ πo.parts) {i : Fin g.n} (hi : i ∈ p) :
    g.odd i = true := by
  have := πo.le hp hi
  simpa [ContactGraph.parityClass] using this

theorem rel_odd {i j : Fin g.n} (h : Rel πe πo i j) : g.odd i = g.odd j := by
  rcases h with rfl | ⟨p, hp, hi, hj⟩ | ⟨p, hp, hi, hj⟩
  · rfl
  · rw [odd_of_even_part πe hp hi, odd_of_even_part πe hp hj]
  · rw [odd_of_odd_part πo hp hi, odd_of_odd_part πo hp hj]

theorem rel_equiv : Equivalence (Rel πe πo) where
  refl _ := Or.inl rfl
  symm := by
    rintro i j (rfl | ⟨p, hp, hi, hj⟩ | ⟨p, hp, hi, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨p, hp, hj, hi⟩)
    · exact Or.inr (Or.inr ⟨p, hp, hj, hi⟩)
  trans := by
    rintro i j k (rfl | ⟨p, hp, hi, hj⟩ | ⟨p, hp, hi, hj⟩) hjk
    · exact hjk
    · rcases hjk with rfl | ⟨p', hp', hj', hk'⟩ | ⟨p', hp', hj', hk'⟩
      · exact Or.inr (Or.inl ⟨p, hp, hi, hj⟩)
      · obtain ⟨b, -, hb⟩ := πe.existsUnique_mem (πe.le hp hj)
        have hpp : p = p' := (hb p ⟨hp, hj⟩).trans (hb p' ⟨hp', hj'⟩).symm
        subst hpp
        exact Or.inr (Or.inl ⟨p, hp, hi, hk'⟩)
      · exfalso
        have h1 := odd_of_even_part πe hp hj
        have h2 := odd_of_odd_part πo hp' hj'
        rw [h1] at h2
        exact Bool.false_ne_true h2
    · rcases hjk with rfl | ⟨p', hp', hj', hk'⟩ | ⟨p', hp', hj', hk'⟩
      · exact Or.inr (Or.inr ⟨p, hp, hi, hj⟩)
      · exfalso
        have h1 := odd_of_odd_part πo hp hj
        have h2 := odd_of_even_part πe hp' hj'
        rw [h1] at h2
        exact Bool.noConfusion h2
      · obtain ⟨b, -, hb⟩ := πo.existsUnique_mem (πo.le hp hj)
        have hpp : p = p' := (hb p ⟨hp, hj⟩).trans (hb p' ⟨hp', hj'⟩).symm
        subst hpp
        exact Or.inr (Or.inr ⟨p, hp, hi, hk'⟩)

/-- The setoid of identified positions. -/
def relSetoid : Setoid (Fin g.n) := ⟨Rel πe πo, rel_equiv πe πo⟩

/-- The block of each position, numbered by `Fin`. -/
noncomputable def qmap : Fin g.n → Fin (Nat.card (Quotient (relSetoid πe πo))) :=
  fun i => (Finite.equivFin (Quotient (relSetoid πe πo))) (Quotient.mk _ i)

theorem qmap_eq_iff (i j : Fin g.n) : qmap πe πo i = qmap πe πo j ↔ Rel πe πo i j := by
  unfold qmap
  rw [(Finite.equivFin (Quotient (relSetoid πe πo))).apply_eq_iff_eq]
  exact Quotient.eq (r := relSetoid πe πo)

theorem qmap_surj : Function.Surjective (qmap πe πo) := fun b => by
  obtain ⟨x, hx⟩ := (Finite.equivFin (Quotient (relSetoid πe πo))).surjective b
  obtain ⟨i, rfl⟩ := Quotient.exists_rep x
  exact ⟨i, hx⟩

theorem card_lt (hid : partitionIdentifies πe ∨ partitionIdentifies πo) :
    Nat.card (Quotient (relSetoid πe πo)) < g.n := by
  have hni : ¬ Function.Injective (qmap πe πo) := by
    intro hinj
    have key : ∃ i j : Fin g.n, i ≠ j ∧ Rel πe πo i j := by
      rcases hid with ⟨p, hp, hc⟩ | ⟨p, hp, hc⟩
      · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hc
        exact ⟨i, j, hij, Or.inr (Or.inl ⟨p, hp, hi, hj⟩)⟩
      · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hc
        exact ⟨i, j, hij, Or.inr (Or.inr ⟨p, hp, hi, hj⟩)⟩
    obtain ⟨i, j, hij, hr⟩ := key
    exact hij (hinj ((qmap_eq_iff πe πo i j).2 hr))
  simpa using Fintype.card_lt_of_surjective_not_injective (qmap πe πo) (qmap_surj πe πo) hni

end Rel

theorem identifiedG_eq (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (hcyc : g.cyclic = true)
    (πe : Finpartition (g.parityClass false)) (πo : Finpartition (g.parityClass true))
    {v : ℕ} (q : Fin g.n → Fin v) (hq : Function.Surjective q)
    (hrel : ∀ i j, q i = q j ↔ Rel πe πo i j) (i₀ : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ) :
    identifiedG L β g i₀ a γ πe πo =
      exposureG L β (quotGraph g q) (q i₀) (marks g q a)
        (withCutoff L β (quotGraph g q) (marks g q a) γ fun _ _ _ _ => 1) / flowLambda L β := by
  have hr : ∀ i j : Fin g.n, (i = j ∨ (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ∨
      ∃ p ∈ πo.parts, i ∈ p ∧ j ∈ p) ↔ q i = q j := fun i j => (hrel i j).symm
  unfold identifiedG exposureG
  simp only [hr]
  rw [identified_eq L β g q hq i₀ a γ, div_div]
  congr 1
  unfold exposureUnit
  have h2 : (quotGraph g q).cyclic = false := rfl
  have h3 : (quotGraph g q).m = g.m := rfl
  simp only [hcyc, h2, h3, cycleUnitU, cycleUnitT, ite_true, Bool.false_eq_true,
    ite_false]
  rw [← sum_marks g q a, mul_right_comm]
  rfl

theorem rot_val (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (finRotate N i).val = if i.val + 1 < N then i.val + 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [coe_finRotate]
  have hi := i.isLt
  by_cases h : i = Fin.last k
  · have : i.val = k := by simp [h]
    simp [h]
  · have : i.val ≠ k := fun e => h (Fin.ext (by simpa using e))
    have h' : i.val + 1 < k + 1 := by omega
    simp [h, h']

/-- The relation of adjacency of the quotient cycle, with the contact `jv` removed. -/
def Adj {v : ℕ} (N : ℕ) (u w : Fin N → Fin v) (jv : ℕ) (x y : Fin v) : Prop :=
  ∃ k : Fin N, k.val ≠ jv ∧ ((u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x))

theorem adj_symm {v N : ℕ} (u w : Fin N → Fin v) (jv : ℕ) (x y : Fin v)
    (h : Adj N u w jv x y) : Adj N u w jv y x := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, h.symm⟩

theorem rtg_symm {α : Type*} {r : α → α → Prop} (h : ∀ x y, r x y → r y x) {x y : α}
    (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (h _ _ hbc)).trans ih

theorem seg {m v : ℕ} (hm : 0 < 2 * m) (u w q : Fin (2 * m) → Fin v)
    (hu : ∀ k, u k = q k) (hw : ∀ k, w k = q (finRotate (2 * m) k)) (jv : ℕ) :
    ∀ (d a : ℕ) (h : a + d < 2 * m), (∀ k, a ≤ k → k < a + d → k ≠ jv) →
      Relation.ReflTransGen (Adj (2 * m) u w jv) (q ⟨a, by omega⟩) (q ⟨a + d, h⟩) := by
  intro d
  induction d with
  | zero => intro a h _; exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro a h hne
    have h' : a + d < 2 * m := by omega
    refine Relation.ReflTransGen.tail (ih a h' fun k h1 h2 => hne k h1 (by omega)) ?_
    refine ⟨⟨a + d, h'⟩, hne (a + d) (by omega) (by omega), Or.inl ⟨hu _, ?_⟩⟩
    rw [hw]
    congr 1
    apply Fin.ext
    rw [rot_val _ hm]
    simp only []
    split_ifs <;> omega

theorem seg' {m v : ℕ} (hm : 0 < 2 * m) (u w q : Fin (2 * m) → Fin v)
    (hu : ∀ k, u k = q k) (hw : ∀ k, w k = q (finRotate (2 * m) k)) (jv : ℕ)
    (a b : Fin (2 * m)) (hab : a.val ≤ b.val) (hne : ∀ k, a.val ≤ k → k < b.val → k ≠ jv) :
    Relation.ReflTransGen (Adj (2 * m) u w jv) (q a) (q b) := by
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
  have hd' : a.val + d < 2 * m := by have := b.isLt; omega
  have hb : b = ⟨a.val + d, hd'⟩ := Fin.ext hd
  have := seg hm u w q hu hw jv d a.val hd' (fun k h1 h2 => hne k h1 (by omega))
  rw [hb]
  exact this

theorem on_cycle {m v : ℕ} (hm : 0 < 2 * m) (u w q : Fin (2 * m) → Fin v)
    (hu : ∀ k, u k = q k) (hw : ∀ k, w k = q (finRotate (2 * m) k)) (j : Fin (2 * m)) :
    Relation.ReflTransGen (Adj (2 * m) u w j.val) (u j) (w j) := by
  apply rtg_symm (adj_symm u w j.val)
  have hj := j.isLt
  by_cases hc : j.val + 1 < 2 * m
  · have e1 : w j = q ⟨j.val + 1, hc⟩ := by
      rw [hw]
      congr 1
      apply Fin.ext
      rw [rot_val _ hm]
      simp [hc]
    have e2 : u j = q j := hu j
    rw [e1, e2]
    have p1 := seg' hm u w q hu hw j.val ⟨j.val + 1, hc⟩ ⟨2 * m - 1, by omega⟩
      (by simp; omega) (fun k h1 h2 => by simp at h1; omega)
    have p2 : Adj (2 * m) u w j.val (q ⟨2 * m - 1, by omega⟩) (q ⟨0, hm⟩) := by
      refine ⟨⟨2 * m - 1, by omega⟩, by simp; omega, Or.inl ⟨hu _, ?_⟩⟩
      rw [hw]
      congr 1
      apply Fin.ext
      rw [rot_val _ hm]
      simp
      omega
    have p3 := seg' hm u w q hu hw j.val ⟨0, hm⟩ j (by simp) (fun k h1 h2 => by omega)
    exact (p1.tail p2).trans p3
  · have hj1 : j.val + 1 = 2 * m := by omega
    have e1 : w j = q ⟨0, hm⟩ := by
      rw [hw]
      congr 1
      apply Fin.ext
      rw [rot_val _ hm]
      simp [hc]
    rw [e1, hu j]
    have := seg' hm u w q hu hw j.val ⟨0, hm⟩ j (by simp) (fun k h1 h2 => by omega)
    exact this

theorem connected_cycle {m v : ℕ} (hm : 0 < 2 * m) (u w q : Fin (2 * m) → Fin v)
    (hu : ∀ k, u k = q k) (hw : ∀ k, w k = q (finRotate (2 * m) k))
    (hq : Function.Surjective q) (x y : Fin v) :
    Relation.ReflTransGen (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) x y := by
  have h0 (b : Fin v) : Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) (q ⟨0, hm⟩) b := by
    obtain ⟨i, rfl⟩ := hq b
    have hle : Adj (2 * m) u w (2 * m) ≤
        (fun a b : Fin v => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) :=
      fun a b ⟨k, _, h⟩ => ⟨k, h⟩
    exact Relation.ReflTransGen.mono hle _ _
      (seg' hm u w q hu hw (2 * m) ⟨0, hm⟩ i (by simp) (fun k _ h2 => by
        have := i.isLt; omega))
  have hs : ∀ a b : Fin v, (∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) →
      ∃ k, (u k = b ∧ w k = a) ∨ (u k = a ∧ w k = b) := by
    rintro a b ⟨k, h⟩
    exact ⟨k, h.symm⟩
  exact (rtg_symm hs (h0 x)).trans (h0 y)

end Auxiliary167

end Z6
