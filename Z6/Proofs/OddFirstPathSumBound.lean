module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
import Z6.Assembly.OddTupleSingleClusterExposureExchange
import Z6.External.BK
import Z6.Assembly.SequentialClusterExposureCoupling
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Foundations.Brackets
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux2
import all Z6.Evolution.ExteriorDeletionLossNonneg
import Z6.Proofs.OddFirstPathSumBoundAux2

/-! # The odd-first path sum bound -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Aux5Split

/-- The degrees of a loopless contact graph sum to twice the number of contacts. -/
private theorem psb_sum_degree {v s : ℕ} (u w : Fin s → Fin v) (hl : ∀ j, u j ≠ w j) :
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
private theorem psb_card_eq {v s : ℕ} (u w : Fin s → Fin v) (hl : ∀ j, u j ≠ w j)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (hd : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hleaf : ∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) : v = s + 1 := by
  obtain ⟨i₀, hi₀⟩ := hleaf
  have hsum := psb_sum_degree u w hl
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
private theorem psb_degree_pos {v s : ℕ} (u w : Fin s → Fin v)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (j j' : Fin v) (hjj : j ≠ j') :
    1 ≤ (Finset.univ.filter fun k => u k = j ∨ w k = j).card := by
  rcases (hc j j').cases_head with h | ⟨c, ⟨k, hk⟩, _⟩
  · exact absurd h hjj
  · refine Finset.card_pos.2 ⟨k, ?_⟩
    rcases hk with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp_all

/-- A product of integer powers of a positive real. -/
private theorem psb_prod_zpow {ι : Type*} (t : Finset ι) (ζ : ℝ) (hζ : ζ ≠ 0) (e : ι → ℤ) :
    ∏ j ∈ t, ζ ^ e j = ζ ^ (∑ j ∈ t, e j) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hζ]

/-- The right side of the path sum bound in unnormalized form: the graph unit and the factor
`G^(-s)` turn the product of the volume-biased moments into the product of the full-space
moments `𝔼[|K|^(k_j - 1) f_j(K)]`. -/
private theorem psb_rhs_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {v s : ℕ} (u w : Fin s → Fin v) (hl : ∀ j, u j ≠ w j)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (hd : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hleaf : ∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1)
    (a : Fin v → ℕ) (odd : Fin v → Bool) (f : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞) :
    ENNReal.ofReal (exposureUnit L β (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph) a) *
        ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) *
        ∏ j, volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^
          (((Finset.univ.filter fun k => u k = j ∨ w k = j).card + a j : ℕ) - (2 : ℤ))) * f j A) =
      ∏ j, ∫⁻ ω, finLift (fun A => (A.card : ℝ≥0∞) ^
          ((Finset.univ.filter fun k => u k = j ∨ w k = j).card + a j - 1) * f j A)
          (cluster ω 0) ∂percolationMeasure L β := by
  set deg := fun j : Fin v => (Finset.univ.filter fun k => u k = j ∨ w k = j).card with hdeg
  have hv := psb_card_eq u w hl hc hd hleaf
  have hsum := psb_sum_degree u w hl
  have hk : ∀ j, 1 ≤ deg j + a j := by
    intro j
    obtain ⟨j', hj'⟩ : ∃ j' : Fin v, j' ≠ j := by
      subst hv
      by_cases h0 : j = 0
      · exact ⟨Fin.last s, by
          rintro rfl
          obtain ⟨i₀, hi₀⟩ := hleaf
          have : 0 < s := by
            by_contra hs0
            have hs0' : s = 0 := by omega
            subst hs0'
            simp at hi₀
          exact absurd (congrArg Fin.val h0) (by simp; omega)⟩
      · exact ⟨0, Ne.symm h0⟩
    have := psb_degree_pos u w hc j j' (Ne.symm hj')
    simp only [hdeg]
    omega
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG : 0 < flowG L β := flow_pos hL hβ
  have hχe : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hfac : ∀ j, (∫⁻ ω, finLift (fun A => (A.card : ℝ≥0∞) ^ (deg j + a j - 1) * f j A)
      (cluster ω 0) ∂percolationMeasure L β) = susceptibility L β *
        ENNReal.ofReal (zetaReal L β ^ (((deg j + a j : ℕ) : ℤ) - 2)) *
        volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^
          (((deg j + a j : ℕ) : ℤ) - 2)) * f j A) := by
    intro j
    rw [Auxiliary2113.lintegral_card_pow_eq hβ]
    have : (((deg j + a j - 1 : ℕ) : ℤ) - 1) = ((deg j + a j : ℕ) : ℤ) - 2 := by
      have := hk j
      push_cast [Nat.cast_sub this]
      ring
    rw [this]
  refine Eq.trans ?_ (Finset.prod_congr rfl fun j _ => (hfac j).symm)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (zpow_pos hζ _).le),
    psb_prod_zpow _ _ hζ.ne']
  have hexp : ∑ j, (((deg j + a j : ℕ) : ℤ) - 2) = ((∑ i, a i : ℕ) : ℤ) - 2 := by
    simp only [Finset.sum_sub_distrib, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    have h1 : ∑ j, (deg j : ℤ) = 2 * s := by
      simp only [hdeg]; exact_mod_cast hsum
    have hv' : (v : ℤ) = s + 1 := by exact_mod_cast hv
    push_cast
    rw [h1, nsmul_eq_mul, hv']
    ring
  rw [hexp]
  congr 1
  simp only [exposureUnit, cycleUnitT, Bool.false_eq_true, ↓reduceIte]
  have hpow : susceptibility L β ^ v = susceptibility L β ^ (s + 1) := by rw [hv]
  rw [← ENNReal.ofReal_mul (by positivity), hpow, ← hχe, ← ENNReal.ofReal_pow hχ.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, zpow_neg, zpow_natCast]
  field_simp
  ring

/-- The odd-first exposure sum of a shape test as a weighted sum over cluster tuples: the odd
positions occur as distinct clusters of the shared configuration, each even position as a
cluster off the odd union in its own configuration. -/
private theorem psb_exposure_eq (L : ℕ) (β : ℝ≥0) {v s : ℕ} (u w : Fin s → Fin v)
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
        Auxiliary2113.edgeW L graph A * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) * F A /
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
        Auxiliary2113.edgeW L graph A * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) * F A /
          ((A root).card : ℝ≥0∞) else 0) ω)).trans ?_
  · rw [Auxiliary2113.lw_eq]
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

/-- The core domination in probability form: the tuple sum of `psb_exposure_eq` for the cutoff
test with the exceptional position `i` is at most the product of the full-space moments. -/
private theorem psb_core_prob {L : ℕ} (_hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {v s : ℕ} (u w : Fin s → Fin v) (root : Fin v) (hl : ∀ j, u j ≠ w j)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool) (_hbip : ∀ j, odd (u j) ≠ odd (w j))
    (hd : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hleaf : ∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1)
    (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) :
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    ∑' A : Fin v → Finset (Fin 6 → ℤ), (if (0 : Fin 6 → ℤ) ∈ A root then
        Auxiliary2113.edgeW L graph A * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) *
          (cutoffWeight L β graph γ A * g (A i)) / ((A root).card : ℝ≥0∞) else 0) *
        (percolationMeasure L β (Auxiliary1205.occurs (graph.parityClass true) A) *
          ∏ j, percolationMeasure L β (if odd j then Set.univ else
            {ω | (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) ω})) ≤
      ∏ j, ∫⁻ ω, finLift (fun A => (A.card : ℝ≥0∞) ^
          ((Finset.univ.filter fun k => u k = j ∨ w k = j).card + a j - 1) *
          (if j = i then g A else
            if flowLambda L β ^ γ ≤ normalizedVolume L β A then 1 else 0))
          (cluster ω 0) ∂percolationMeasure L β := by
  intro graph
  set O := Finset.univ.filter fun j => odd j = true with hO
  let μ := percolationMeasure L β
  let h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun k B =>
    if k = i then g B else if flowLambda L β ^ γ ≤ normalizedVolume L β B then 1 else 0
  let G : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
    (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) *
      ∏ k, ((A k).card : ℝ≥0∞) ^ a k * h k (A k)
  let P : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
    μ (Auxiliary1205.occurs O A) * ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β (O.biUnion A) (A j))
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hmonoh : ∀ k, k ≠ i → ∀ C C', C ⊆ C' → h k C ≤ h k C' := by
    intro k hk C C' hCC'
    have hZ : normalizedVolume L β (C : Set (Fin 6 → ℤ)) ≤ normalizedVolume L β C' := by
      rw [Auxiliary1205.normalized_finset, Auxiliary1205.normalized_finset]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hCC') hζ.le
    simp only [h, hk, ite_false]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hZ) h2
    · exact bot_le
    · exact le_rfl
  have hinvh : ∀ k (z : Fin 6 → ℤ) C, h k (C.image (· + z)) = h k C := by
    intro k z C
    by_cases hk : k = i
    · simp only [h, hk, ite_true]; exact hg z C
    · simp only [h, hk, ite_false, Auxiliary1205.normalized_finset,
        Finset.card_image_of_injective _ (add_left_injective z)]
  -- the measure factors and the contact weights
  have hmeas : ∀ A, (∏ j, percolationMeasure L β (if odd j then Set.univ else
      {ω | (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) ω})) =
      ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β (O.biUnion A) (A j)) := by
    intro A
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · exact measure_univ
    · rfl
  have hE : ∀ A, Auxiliary2113.edgeW L graph A = ∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e)) := by
    intro A
    have h1 := Auxiliary2113.lw_eq L graph (fun _ => 0) (fun _ _ => false) A (fun _ => 1)
    have h2 := Auxiliary164.label_identity L graph (fun _ => 0) (fun _ _ => false) A (fun _ => 1)
    simp only [pow_zero, Finset.prod_const_one, mul_one] at h1 h2
    exact h1.symm.trans h2
  have hcut : ∀ A, cutoffWeight L β graph γ A * g (A i) ≤ ∏ k, h k (A k) := by
    intro A
    unfold cutoffWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun k => h k (A k)) (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, h k (A k) = ∏ k ∈ Finset.univ.erase i,
        (if flowLambda L β ^ γ ≤ normalizedVolume L β (A k : Set (Fin 6 → ℤ)) then 1 else 0) :=
      Finset.prod_congr rfl fun k hk => by simp only [h, Finset.ne_of_mem_erase hk, ite_false]
    rw [hrest]
    simp only [h, ite_true]
    calc _ ≤ 1 * (∏ k ∈ Finset.univ.erase i,
          (if flowLambda L β ^ γ ≤ normalizedVolume L β (A k : Set (Fin 6 → ℤ)) then
            (1 : ℝ≥0∞) else 0)) * g (A i) := by
          gcongr
          split_ifs <;> simp
      _ = _ := by ring
  -- step 1: the weight with the cutoff relaxed off `i`
  have step1 : ∀ A, (if (0 : Fin 6 → ℤ) ∈ A root then
        Auxiliary2113.edgeW L graph A * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) *
          (cutoffWeight L β graph γ A * g (A i)) / ((A root).card : ℝ≥0∞) else 0) *
        (percolationMeasure L β (Auxiliary1205.occurs (graph.parityClass true) A) *
          ∏ j, percolationMeasure L β (if odd j then Set.univ else
            {ω | (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) ω})) ≤
      if (0 : Fin 6 → ℤ) ∈ A root then G A * P A / ((A root).card : ℝ≥0∞) else 0 := by
    intro A
    split_ifs with h0
    · have hPC : graph.parityClass true = O := rfl
      rw [hmeas, hE, hPC]
      simp only [G, P, div_eq_mul_inv, Finset.prod_mul_distrib]
      change _ ≤ (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) *
        ((∏ k, ((A k).card : ℝ≥0∞) ^ a k) * ∏ k, h k (A k)) *
        (percolationMeasure L β (Auxiliary1205.occurs O A) * _) * _
      calc _ = (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) *
            ((∏ k, ((A k).card : ℝ≥0∞) ^ a k) * (cutoffWeight L β graph γ A * g (A i))) *
            (percolationMeasure L β (Auxiliary1205.occurs O A) *
              ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β (O.biUnion A) (A j))) *
            ((A root).card : ℝ≥0∞)⁻¹ := by ring
        _ ≤ _ := by gcongr; exact hcut A
    · simp
  -- step 2: rerooting at `i`
  have hs : ∀ A (x : Fin 6 → ℤ), G (fun k => (A k).image (· + x)) * P (fun k => (A k).image (· + x)) =
      G A * P A := by
    intro A x
    simp only [G, P, Finset.coe_image, Auxiliary45.mergeRate_shift,
      Finset.card_image_of_injective _ (add_left_injective x), hinvh, μ,
      Auxiliary2202.psb_occurs_shift, ← Finset.biUnion_image, Auxiliary93.shapeProb_shift]
  have hz : ∀ A k, A k = ∅ → G A * P A = 0 := by
    intro A k hk
    suffices P A = 0 by rw [this, mul_zero]
    by_cases hok : odd k = true
    · have : Auxiliary1205.occurs O A = ∅ := by
        ext ω
        simp only [Auxiliary1205.occurs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1
        obtain ⟨y, hy⟩ := h1 k (by simp [O, hok])
        have := mem_cluster_self ω y
        rw [hy, hk] at this
        simp at this
      simp only [P, μ, this, measure_empty, zero_mul]
    · simp only [P]
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hok, hk]), mul_zero]
  -- step 3: the chain to independent full-space clusters
  have hR : ∀ j, j ≠ i → ∀ A, ∃ (B : Finset (Fin 6 → ℤ)) (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞),
      (∀ C C', C ⊆ C' → Φ C ≤ Φ C') ∧
      ∀ C, Auxiliary2202.psbR L u w i a h (Function.update A j C) =
        mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C := by
    intro j hj A
    obtain ⟨e0, he0⟩ := Finset.card_pos.1 (psb_degree_pos u w hc j i hj)
    exact Auxiliary2202.psbR_split L u w hl i a h j hj e0 (Finset.mem_filter.1 he0).2 (hmonoh j hj) A
  have hchain := Auxiliary2202.psb_chain hβ (Auxiliary2202.psbR L u w i a h) i odd hR
  obtain ⟨κ, hκ, hroot, hpar⟩ := Auxiliary2202.psb_key u w i hc
  have hv := psb_card_eq u w hl hc hd hleaf
  have hn : 1 ≤ (Finset.univ.filter fun e => u e = i ∨ w e = i).card + a i := by
    obtain ⟨j', hj'⟩ : ∃ j' : Fin v, j' ≠ i := by
      obtain ⟨i₀, hi₀⟩ := hleaf
      have hs1 : 1 ≤ s := by
        have := Finset.card_le_univ (Finset.univ.filter fun j => u j = i₀ ∨ w j = i₀)
        simp only [Fintype.card_fin] at this
        omega
      by_cases h0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 (by rw [← h])⟩
    have := psb_degree_pos u w hc i j' (Ne.symm hj')
    omega
  have htree := Auxiliary2202.psb_tree κ u w hβ hκ hl i hroot hpar hv a h hmonoh
    (fun k _ => hinvh k) hn
  have hF : ∀ A, Auxiliary2202.psbR L u w i a h A * ∏ j, Auxiliary93.shapeProb L β ∅ (A j) =
      Auxiliary2202.psbF L β κ u w i a h Finset.univ A := by
    intro A
    rw [Auxiliary2202.psbR_def, Auxiliary2202.psbF_def]
    by_cases h0 : (0 : Fin 6 → ℤ) ∈ A i
    · have hc' : (∀ k ∉ (Finset.univ : Finset (Fin v)), A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A i :=
        ⟨fun k hk => absurd (Finset.mem_univ k) hk, h0⟩
      rw [ite_eq_left h0, ite_eq_left hc']
      have hρ : ∏ e, Auxiliary2202.psbRho L κ u w Finset.univ A e =
          ∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e)) :=
        Finset.prod_congr rfl fun e _ => by
          rw [Auxiliary2202.psbRho_def, ite_eq_left (Finset.mem_univ _)]
          exact (Auxiliary2202.psb_mergeRate_far κ u w L A e).symm
      rw [hρ]
      simp only [div_eq_mul_inv, Finset.prod_mul_distrib]
      ring
    · rw [ite_eq_right h0, ite_eq_right (fun hc' => h0 hc'.2), zero_mul]
  calc _ ≤ ∑' A : Fin v → Finset (Fin 6 → ℤ),
        (if (0 : Fin 6 → ℤ) ∈ A root then G A * P A / ((A root).card : ℝ≥0∞) else 0) :=
        tsum_le_tsum step1
    _ = ∑' A : Fin v → Finset (Fin 6 → ℤ),
        (if (0 : Fin 6 → ℤ) ∈ A i then G A * P A / ((A i).card : ℝ≥0∞) else 0) :=
        Auxiliary2202.psb_reroot (fun A => G A * P A) hs hz root i
    _ = ∑' A, Auxiliary2202.psbR L u w i a h A * P A := by
        refine tsum_congr fun A => ?_
        rw [Auxiliary2202.psbR_def]
        split_ifs
        · simp only [G, div_eq_mul_inv]; ring
        · rw [zero_mul]
    _ ≤ ∑' A, Auxiliary2202.psbR L u w i a h A * ∏ j, Auxiliary93.shapeProb L β ∅ (A j) := hchain
    _ = ∑' A, Auxiliary2202.psbF L β κ u w i a h Finset.univ A := tsum_congr hF
    _ ≤ _ := htree

/-- The core domination: the odd-first path sum with the exceptional position `i` retained
exactly is at most the product of the full-space moments `𝔼[|K|^(k_j - 1) f_j(K)]`, with
`f_i = g` and the cutoff `f_j = 1⟨λ^γ ≤ Z⟩` elsewhere. -/
private theorem psb_core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {v s : ℕ} (u w : Fin s → Fin v) (root : Fin v) (hl : ∀ j, u j ≠ w j)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool) (hbip : ∀ j, odd (u j) ≠ odd (w j))
    (hd : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hleaf : ∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1)
    (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) :
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    exposureSum L β graph root
        (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
          ∀ j ∈ graph.parityClass false,
            (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
        (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
        (withCutoff L β graph a γ fun _ A _ _ => g (A i)) ≤
      ∏ j, ∫⁻ ω, finLift (fun A => (A.card : ℝ≥0∞) ^
          ((Finset.univ.filter fun k => u k = j ∨ w k = j).card + a j - 1) *
          (if j = i then g A else
            if flowLambda L β ^ γ ≤ normalizedVolume L β A then 1 else 0))
          (cluster ω 0) ∂percolationMeasure L β := by
  intro graph
  have hF : withCutoff L β graph a γ (fun _ A _ _ => g (A i)) =
      fun _ A _ _ => cutoffWeight L β graph γ A * g (A i) := rfl
  rw [hF, psb_exposure_eq]
  exact psb_core_prob hL hβ u w root hl hc a γ odd hbip hd hleaf i g hg

theorem path_sum_bound :
    ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
  ∀ (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) →
    ∀ (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool),
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    let lam := flowLambda L β
    let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
    let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
    (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) → (∃ i, degree i = 1) →
      ∀ (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞),
        (∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) →
        let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
          volumeBiased L β (finLift fun A => ENNReal.ofReal
            (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
        exposureSum L β graph root
          (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
            ∀ j ∈ graph.parityClass false,
              (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
          (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
          (withCutoff L β graph a γ fun _ A _ _ => g (A i)) ≤
            ENNReal.ofReal (exposureUnit L β graph a) *
          ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) * moment i g *
            ∏ j ∈ Finset.univ.erase i, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0) := by
  intro L hL β hβ v s u w root hl hc a γ odd graph lam Z degree hbip hdeg hleaf i g hg moment
  let f : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun j A =>
    if j = i then g A else if lam ^ γ ≤ Z A then 1 else 0
  have hprod : moment i g * ∏ j ∈ Finset.univ.erase i,
      moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0) = ∏ j, moment j (f j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => moment j (f j)) (Finset.mem_univ i)]
    congr 1
    · simp only [f, ↓reduceIte]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [f, Finset.ne_of_mem_erase hj, ↓reduceIte]
  rw [mul_assoc, hprod]
  refine le_of_le_of_eq (psb_core hL hβ u w root hl hc a γ odd hbip hdeg hleaf i g hg) ?_
  exact (psb_rhs_eq hL hβ u w hl hc hdeg hleaf a odd f).symm

end Aux5Split
end Z6
