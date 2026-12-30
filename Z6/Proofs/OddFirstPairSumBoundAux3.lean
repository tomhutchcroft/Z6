module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.Brackets

/-! # Tools for the odd-first pair sum bound, part three -/

public section

open MeasureTheory Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2232

/-- The labelled weight of a shape test factorizes into the contact rates, the volume marks and the
test. -/
theorem prb_lw_eq (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (f : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    labelledWeight L g a (fun _ B _ _ => f B) η A =
      (∏ e, mergeRate L (A (g.ends e).1 : Set (Fin 6 → ℤ)) (A (g.ends e).2)) *
        (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f A := by
  unfold labelledWeight
  beta_reduce
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  congr 2
  · have hW : ∀ e, mergeRate L (A (g.ends e).1 : Set (Fin 6 → ℤ)) (A (g.ends e).2) =
        ∑ x ∈ A (g.ends e).1 ×ˢ A (g.ends e).2, ENNReal.ofReal (interaction L (x.2 - x.1)) := by
      intro e
      rw [mergeRate, Finset.tsum_subtype' (A (g.ends e).1)
        (fun a => ∑' b : (A (g.ends e).2 : Set (Fin 6 → ℤ)),
          ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a)))]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Finset.tsum_subtype' (A (g.ends e).2) (fun b => ENNReal.ofReal (interaction L (b - x)))
    simp_rw [hW]
    rw [Finset.prod_univ_sum,
      tsum_eq_sum (s := Fintype.piFinset fun e => A (g.ends e).1 ×ˢ A (g.ends e).2)]
    · refine Finset.sum_congr rfl fun x hx => Finset.prod_congr rfl fun e _ => ?_
      have := Fintype.mem_piFinset.mp hx e
      rw [Finset.mem_product] at this
      exact ite_eq_left this
    · intro x hx
      obtain ⟨e, he⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hx)
      refine Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right fun h => he ?_)
      exact Finset.mem_product.2 h
  · convert Auxiliary2113.count_labels a A

/-- The degrees of a loopless contact graph sum to twice the number of contacts. -/
theorem prb_sum_degree {v s : ℕ} (u w : Fin s → Fin v) (hl : ∀ j, u j ≠ w j) :
    ∑ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 2 * s := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ j : Fin s, (∑ i : Fin v, if u j = i ∨ w j = i then 1 else 0) = 2 := by
    intro j
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun i => u j = i ∨ w j = i) = {u j, w j} := by
      ext i; simp [eq_comm]
    rw [this, Finset.card_pair (hl j)]
  simp [h, mul_comm]

/-- A connected loopless contact graph with degrees at most two and a position of degree one is
a path: it has one more position than contacts. -/
theorem prb_card_eq {v s : ℕ} (u w : Fin s → Fin v) (hl : ∀ j, u j ≠ w j)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (hd : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hleaf : ∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) : v = s + 1 := by
  obtain ⟨i₀, hi₀⟩ := hleaf
  have hsum := prb_sum_degree u w hl
  have h1 : 2 * s + 1 ≤ 2 * v := by
    have : ∑ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card + 1 ≤ ∑ _i : Fin v, 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ (fun _ => 2) (Finset.mem_univ i₀), hi₀]
      have := Finset.sum_le_sum (s := Finset.univ.erase i₀) fun i _ => hd i
      omega
    simpa [hsum, mul_comm] using this
  let G : SimpleGraph (Fin v) := SimpleGraph.fromRel fun a b => ∃ k, u k = a ∧ w k = b
  have hconn : G.Connected := by
    have : Nonempty (Fin v) := ⟨i₀⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    induction hc a b with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := hbc
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1 h2; exact ⟨(hl k), Or.inl ⟨k, rfl, rfl⟩⟩
      · subst h1 h2; exact ⟨(hl k).symm, Or.inr ⟨k, rfl, rfl⟩⟩
  have h2 := hconn.card_vert_le_card_edgeSet_add_one
  have h3 : Nat.card G.edgeSet ≤ s := by
    have hsub : G.edgeSet ⊆ Set.range fun k => s(u k, w k) := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨_, ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩⟩ := he
        · exact ⟨k, by simp [hk1, hk2]⟩
        · exact ⟨k, by simp [hk1, hk2, Sym2.eq_swap]⟩
    calc Nat.card G.edgeSet ≤ Nat.card (Set.range fun k => s(u k, w k)) :=
          Nat.card_mono (Set.finite_range _) hsub
      _ ≤ Nat.card (Fin s) := Finite.card_range_le _
      _ = s := Nat.card_fin s
  rw [Nat.card_fin] at h2
  omega

/-- In a connected graph with at least two positions every position meets a contact. -/
theorem prb_degree_pos {v s : ℕ} (u w : Fin s → Fin v)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (j j' : Fin v) (hjj : j ≠ j') :
    1 ≤ (Finset.univ.filter fun k => u k = j ∨ w k = j).card := by
  rcases (hc j j').cases_head with h | ⟨c, ⟨k, hk⟩, _⟩
  · exact absurd h hjj
  · refine Finset.card_pos.2 ⟨k, ?_⟩
    rcases hk with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp_all

/-- A product of integer powers of a positive real. -/
theorem prb_prod_zpow {ι : Type*} (t : Finset ι) (ζ : ℝ) (hζ : ζ ≠ 0) (e : ι → ℤ) :
    ∏ j ∈ t, ζ ^ e j = ζ ^ (∑ j ∈ t, e j) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hζ]

/-- The odd-first exposure sum of a shape test as a weighted sum over cluster tuples: the odd
positions occur as distinct clusters of the shared configuration, each even position as a
cluster off the odd union in its own configuration. -/
theorem prb_exposure_eq (L : ℕ) (β : ℝ≥0) {v s : ℕ} (u w : Fin s → Fin v)
    (odd : Fin v → Bool) (root : Fin v) (a : Fin v → ℕ)
    (F : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    exposureSum L β graph root
        (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
          ∀ j ∈ graph.parityClass false,
            (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
        (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
        (fun _ A _ _ => F A) =
      ∑' A : Fin v → Finset (Fin 6 → ℤ), (if (0 : Fin 6 → ℤ) ∈ A root then
        (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) * F A /
          ((A root).card : ℝ≥0∞) else 0) *
        (percolationMeasure L β (Auxiliary1205.occurs (graph.parityClass true) A) *
          ∏ j, percolationMeasure L β (if odd j then Set.univ else
            {ω | (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) ω})) := by
  intro graph
  let T : (Fin v → Finset (Fin 6 → ℤ)) → (o : Option (Fin v)) → Set (Bond → Bool) :=
    fun A o => Option.elim o (Auxiliary1205.occurs (graph.parityClass true) A) fun j =>
      if odd j then Set.univ else
        {ω | (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) ω}
  have hT : ∀ A o, MeasurableSet (T A o) := by
    intro A o
    cases o with
    | none => exact Auxiliary1205.meas_occurs _ _
    | some j =>
      simp only [T, Option.elim]
      split
      · exact MeasurableSet.univ
      · exact Auxiliary45.measurableSet_mem_clustersOff _ _
  have hset : ∀ A (ω : Option (Fin v) → Bond → Bool),
      ((∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
        ∀ j ∈ graph.parityClass false,
          (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j))) ↔
        ω ∈ Set.pi Set.univ (T A) := by
    intro A ω
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2, h3⟩ o
      cases o with
      | none => exact ⟨h1, h2⟩
      | some j =>
        simp only [T, Option.elim]
        split
        · trivial
        · next hj =>
          exact h3 j (by simpa [ContactGraph.parityClass, graph] using hj)
    · intro h
      refine ⟨(h none).1, (h none).2, fun j hj => ?_⟩
      have hj' : odd j = false := by simpa [ContactGraph.parityClass, graph] using hj
      have := h (some j)
      simpa [T, Option.elim, hj'] using this
  unfold exposureSum
  refine (lintegral_congr fun ω => tsum_congr fun A => (?_ : _ =
      (Set.pi Set.univ (T A)).indicator (fun _ => if (0 : Fin 6 → ℤ) ∈ A root then
        (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) * F A /
          ((A root).card : ℝ≥0∞) else 0) ω)).trans ?_
  · rw [prb_lw_eq]
    by_cases hω : ω ∈ Set.pi Set.univ (T A)
    · rw [Set.indicator_of_mem hω]
      have := (hset A ω).2 hω
      split_ifs <;> first | rfl | simp_all
    · rw [Set.indicator_of_notMem hω]
      have := fun h => hω ((hset A ω).1 h)
      split_ifs <;> first | rfl | simp_all
  rw [lintegral_tsum fun A => (measurable_const.indicator
    (MeasurableSet.univ_pi (hT A))).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (MeasurableSet.univ_pi (hT A)), Measure.pi_pi,
    Fintype.prod_option]
  rfl

/-- The normalized volume of a finite shape. -/
theorem prb_nv (L : ℕ) (β : ℝ≥0) (B : Finset (Fin 6 → ℤ)) :
    normalizedVolume L β (B : Set (Fin 6 → ℤ)) = (B.card : ℝ) / zetaReal L β := by
  simp [normalizedVolume, Set.encard_coe_eq_coe_finsetCard]

/-- The cutoff indicator is increasing in the shape. -/
theorem prb_cut_mono {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (B B' : Finset (Fin 6 → ℤ)) (hBB : B ⊆ B') :
    (if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0) ≤
      if flowLambda L β ^ γ ≤ normalizedVolume L β B' then 1 else 0 := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hle : normalizedVolume L β B ≤ normalizedVolume L β B' := by
    rw [prb_nv, prb_nv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hBB) hζ.le
  by_cases h1 : flowLambda L β ^ γ ≤ normalizedVolume L β B
  · rw [ite_eq_left h1, ite_eq_left (h1.trans hle)]
  · rw [ite_eq_right h1]; exact zero_le

/-- The cutoff indicator is translation invariant. -/
theorem prb_cut_inv (L : ℕ) (β : ℝ≥0) (γ : ℝ) (z : Fin 6 → ℤ)
    (B : Finset (Fin 6 → ℤ)) :
    (if flowLambda L β ^ γ ≤ normalizedVolume L β (B.image (· + z)) then (1 : ℝ≥0∞) else 0) =
      if flowLambda L β ^ γ ≤ normalizedVolume L β B then 1 else 0 := by
  rw [prb_nv, prb_nv, Finset.card_image_of_injective _ (add_left_injective z)]

/-- The contact rate of two shifted finite shapes. -/
theorem prb_rate_shift (L : ℕ) (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    mergeRate L ((A.image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) (B.image (· + z)) =
      mergeRate L (A : Set (Fin 6 → ℤ)) B := by
  rw [Finset.coe_image, Finset.coe_image, Auxiliary45.mergeRate_shift]

/-- A product over all positions split off a pair. -/
theorem prb_prod_pair {v : ℕ} (p q : Fin v) (hpq : p ≠ q) (f : Fin v → ℝ≥0∞) :
    ∏ k, f k = f p * f q * ∏ k ∈ (insert p (insert q ∅) : Finset (Fin v))ᶜ, f k := by
  rw [← Finset.prod_mul_prod_compl (insert p (insert q ∅))]
  congr 1
  rw [Finset.prod_insert (by simp [hpq]), Finset.prod_insert (by simp), Finset.prod_empty,
    mul_one]

end Auxiliary2232
end Z6
