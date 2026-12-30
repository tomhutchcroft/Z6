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
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux2
import Z6.Proofs.OddFirstPairSumBoundAux2
import Z6.Proofs.OddFirstPairSumBoundAux3

/-! # The odd-first pair sum bound -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Aux5Split

/-- The unrooted summand of the odd-first pair sum: contact rates, volume marks, the cutoff, the
pair test and the odd-first law. -/
private noncomputable def prbFr (L : ℕ) (β : ℝ≥0) {v s : ℕ} (u w : Fin s → Fin v)
    (odd : Fin v → Bool) (a : Fin v → ℕ) (γ : ℝ) (k : Fin s) (h : ℝ≥0∞ → ℝ≥0∞)
    (A : Fin v → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) * (∏ j, ((A j).card : ℝ≥0∞) ^ a j) *
    ((∏ j, if flowLambda L β ^ γ ≤ normalizedVolume L β (A j) then (1 : ℝ≥0∞) else 0) *
      h (mergeRate L (A (u k) : Set (Fin 6 → ℤ)) (A (w k)))) *
    (percolationMeasure L β (Auxiliary1205.occurs (Finset.univ.filter fun j => odd j = true) A) *
      ∏ j, (if odd j then 1 else
        Auxiliary93.shapeProb L β ((Finset.univ.filter fun j => odd j = true).biUnion A) (A j)))

private theorem prb_Fr_shift (L : ℕ) (β : ℝ≥0) {v s : ℕ} (u w : Fin s → Fin v)
    (odd : Fin v → Bool) (a : Fin v → ℕ) (γ : ℝ) (k : Fin s) (h : ℝ≥0∞ → ℝ≥0∞)
    (A : Fin v → Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    prbFr L β u w odd a γ k h (fun j => (A j).image (· + x)) = prbFr L β u w odd a γ k h A := by
  unfold prbFr
  have hU : ((Finset.univ.filter fun j => odd j = true).biUnion fun j => (A j).image (· + x)) =
      ((Finset.univ.filter fun j => odd j = true).biUnion A).image (· + x) :=
    (Finset.biUnion_image).symm
  simp only [Auxiliary2232.prb_rate_shift, Finset.card_image_of_injective _ (add_left_injective x),
    Auxiliary2232.prb_cut_inv, Auxiliary2232.prb_occurs_shift, hU, Auxiliary93.shapeProb_shift]

private theorem prb_Fr_zero (L : ℕ) (β : ℝ≥0) {v s : ℕ} (u w : Fin s → Fin v)
    (odd : Fin v → Bool) (a : Fin v → ℕ) (γ : ℝ) (k : Fin s) (h : ℝ≥0∞ → ℝ≥0∞)
    (A : Fin v → Finset (Fin 6 → ℤ)) (j : Fin v) (hj : A j = ∅) :
    prbFr L β u w odd a γ k h A = 0 := by
  unfold prbFr
  refine mul_eq_zero_of_right _ ?_
  by_cases ho : odd j = true
  · refine mul_eq_zero_of_left (measure_mono_null (fun ω hω => ?_) measure_empty) _
    obtain ⟨y, hy⟩ := hω.1 j (by simp [ho])
    have : y ∈ (A j : Set (Fin 6 → ℤ)) := hy ▸ mem_cluster_self ω y
    simp [hj] at this
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    simp [ho, hj]

/-- The core domination: the odd-first exposure sum of the cutoff pair test is at most the
product of the full-space moments off the pair times the genuine pair sum, with `p` the odd and
`q` the even end of the contact `k`. -/
private theorem prb_core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {v s : ℕ} (u w : Fin s → Fin v) (root : Fin v) (hl : ∀ j, u j ≠ w j)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool)
    (hd : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hleaf : ∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1)
    (k : Fin s) (h : ℝ≥0∞ → ℝ≥0∞) (p q : Fin v) (hp : odd p = true) (hq : odd q = false)
    (hpq : (u k = p ∧ w k = q) ∨ (u k = q ∧ w k = p)) :
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    let c := fun B : Finset (Fin 6 → ℤ) =>
      if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0
    let deg := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
    exposureSum L β graph root
        (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
          ∀ j ∈ graph.parityClass false,
            (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
        (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
        (withCutoff L β graph a γ fun _ A _ _ => h (mergeRate L (A (u k)) (A (w k)))) ≤
      (∏ j ∈ Finset.univ \ {p, q}, ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
        (deg j + a j - 1) * c B) (cluster ω 0) ∂percolationMeasure L β) *
      ∑' X : Finset (Fin 6 → ℤ), ∑' Z : Finset (Fin 6 → ℤ), (if (0 : Fin 6 → ℤ) ∈ X then
        mergeRate L (X : Set (Fin 6 → ℤ)) Z *
          ((X.card : ℝ≥0∞) ^ (deg p - 1) * (Z.card : ℝ≥0∞) ^ (deg q - 1)) *
          (Auxiliary93.shapeProb L β ∅ X * Auxiliary93.shapeProb L β X Z * ((X.card : ℝ≥0∞) ^ a p * c X) *
            ((Z.card : ℝ≥0∞) ^ a q * c Z) * h (mergeRate L (X : Set (Fin 6 → ℤ)) Z)) /
          (X.card : ℝ≥0∞) else 0) := by
  intro graph c deg
  have hpq' : p ≠ q := fun h' => by rw [h', hq] at hp; exact Bool.false_ne_true hp
  have hv := Auxiliary2232.prb_card_eq u w hl hc hd hleaf
  set O := Finset.univ.filter fun j => odd j = true with hO
  -- the summand of the tuple sum
  have hF : withCutoff L β graph a γ (fun _ A _ _ => h (mergeRate L (A (u k)) (A (w k)))) =
      fun _ A _ _ => cutoffWeight L β graph γ A * h (mergeRate L (A (u k)) (A (w k))) := rfl
  rw [hF, Auxiliary2232.prb_exposure_eq]
  have step1 : ∀ A : Fin v → Finset (Fin 6 → ℤ),
      (if (0 : Fin 6 → ℤ) ∈ A root then
        (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) *
          (∏ j, ((A j).card : ℝ≥0∞) ^ a j) *
          (cutoffWeight L β graph γ A * h (mergeRate L (A (u k)) (A (w k)))) /
          ((A root).card : ℝ≥0∞) else 0) *
        (percolationMeasure L β (Auxiliary1205.occurs (graph.parityClass true) A) *
          ∏ j, percolationMeasure L β (if odd j then Set.univ else
            {ω | (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) ω})) =
      if (0 : Fin 6 → ℤ) ∈ A root then
        prbFr L β u w odd a γ k h A / ((A root).card : ℝ≥0∞) else 0 := by
    intro A
    have hP : ∏ j, percolationMeasure L β (if odd j then Set.univ else
        {ω | (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) ω}) =
        ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β (O.biUnion A) (A j)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : odd j = true
      · simp [hj]
      · simp only [hj, Bool.false_eq_true, ite_false]
        rfl
    have hpc : graph.parityClass true = O := rfl
    split_ifs
    · rw [hP, hpc]
      simp only [prbFr, div_eq_mul_inv, cutoffWeight]
      ring
    · rw [zero_mul]
  refine le_trans (le_of_eq (tsum_congr step1)) ?_
  rw [Auxiliary2232.prb_reroot _ (prb_Fr_shift L β u w odd a γ k h) (prb_Fr_zero L β u w odd a γ k h)
    root p]
  -- the rooted weight of the chain
  let G : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun X Z =>
    h (mergeRate L (X : Set (Fin 6 → ℤ)) Z)
  let R := Auxiliary2232.prbR L u w p q a (fun _ => c) G
  have step2 : ∀ A : Fin v → Finset (Fin 6 → ℤ),
      (if (0 : Fin 6 → ℤ) ∈ A p then
        prbFr L β u w odd a γ k h A / ((A p).card : ℝ≥0∞) else 0) =
      R A * (percolationMeasure L β (Auxiliary1205.occurs O A) *
        ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β (O.biUnion A) (A j))) := by
    intro A
    have hG : h (mergeRate L (A (u k) : Set (Fin 6 → ℤ)) (A (w k))) = G (A p) (A q) := by
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Auxiliary45.mergeRate_symm]
    simp only [R, Auxiliary2232.prbR_def]
    split_ifs
    · simp only [prbFr, hG, div_eq_mul_inv, Finset.prod_mul_distrib, c]
      ring
    · rw [zero_mul]
  rw [tsum_congr step2]
  -- the key: `p` first, `q` second, then breadth first from `p`
  obtain ⟨κ0, hκ0, -, hκ0p⟩ := Auxiliary2232.prb_key u w p hc
  let κ : Fin v → ℕ := fun j => if j = p then 0 else if j = q then 1 else κ0 j + 2
  have hκle : ∀ x, κ x ≤ κ0 x + 2 := fun x => by
    simp only [κ]; split_ifs <;> omega
  have hκo : ∀ x, x ≠ p → x ≠ q → κ x = κ0 x + 2 := fun x h1 h2 => by simp [κ, h1, h2]
  have hκpv : κ p = 0 := by simp [κ]
  have hκqv : κ q = 1 := by simp [κ, hpq'.symm]
  have hκ : Function.Injective κ := by
    intro i j hij
    by_cases hip : i = p
    · by_cases hjp : j = p
      · rw [hip, hjp]
      by_cases hjq : j = q
      · rw [hip, hjq, hκpv, hκqv] at hij; omega
      rw [hip, hκpv, hκo j hjp hjq] at hij; omega
    by_cases hiq : i = q
    · by_cases hjp : j = p
      · rw [hiq, hjp, hκpv, hκqv] at hij; omega
      by_cases hjq : j = q
      · rw [hiq, hjq]
      rw [hiq, hκqv, hκo j hjp hjq] at hij; omega
    by_cases hjp : j = p
    · rw [hjp, hκpv, hκo i hip hiq] at hij; omega
    by_cases hjq : j = q
    · rw [hjq, hκqv, hκo i hip hiq] at hij; omega
    rw [hκo i hip hiq, hκo j hjp hjq] at hij
    exact hκ0 (by omega)
  have hκp : ∀ x, x ≠ p → κ p < κ x := fun x hx => by
    rw [hκpv]
    by_cases hxq : x = q
    · rw [hxq, hκqv]; omega
    rw [hκo x hx hxq]; omega
  have hκq : ∀ x, x ≠ p → x ≠ q → κ q < κ x := fun x h1 h2 => by
    rw [hκqv, hκo x h1 h2]; omega
  have hpar : ∀ j, j ≠ p → ∃ e, (u e = j ∧ κ (w e) < κ j) ∨ (w e = j ∧ κ (u e) < κ j) := by
    intro j hj
    by_cases hjq : j = q
    · subst hjq
      refine ⟨k, ?_⟩
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, by rw [h1, hκpv, hκqv]; omega⟩
      · exact Or.inl ⟨h1, by rw [h2, hκpv, hκqv]; omega⟩
    obtain ⟨e, he⟩ := hκ0p j hj
    refine ⟨e, ?_⟩
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by have := hκle (w e); rw [hκo j hj hjq]; omega⟩
    · exact Or.inr ⟨h1, by have := hκle (u e); rw [hκo j hj hjq]; omega⟩
  have hcmono : ∀ C C' : Finset (Fin 6 → ℤ), C ⊆ C' → c C ≤ c C' :=
    fun C C' hCC => Auxiliary2232.prb_cut_mono hβ γ C C' hCC
  have hR : ∀ j, j ≠ p → j ≠ q → ∀ A, ∃ (B : Finset (Fin 6 → ℤ))
      (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ C C', C ⊆ C' → Φ C ≤ Φ C') ∧
      ∀ C, R (Function.update A j C) = mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C := by
    intro j hjp hjq A
    obtain ⟨e0, he0⟩ := Finset.card_pos.1 (Auxiliary2232.prb_degree_pos u w hc j p hjp)
    exact Auxiliary2232.prbR_split L u w hl p q a (fun _ => c) G j hjp hjq e0
      (Finset.mem_filter.1 he0).2 hcmono A
  refine (Auxiliary2232.prb_chain hβ R p q odd hp hq κ hκ hκp hκq hR).trans ?_
  let Y : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun X Z =>
    Auxiliary93.shapeProb L β ∅ X * Auxiliary93.shapeProb L β X Z * ((X.card : ℝ≥0∞) ^ a p * c X) *
      ((Z.card : ℝ≥0∞) ^ a q * c Z) * h (mergeRate L (X : Set (Fin 6 → ℤ)) Z)
  have hseq : ∀ A : Fin v → Finset (Fin 6 → ℤ), Auxiliary2232.prbSeq L β κ (insert p (insert q ∅)) A =
      Auxiliary93.shapeProb L β ∅ (A p) * Auxiliary93.shapeProb L β (A p) (A q) := by
    intro A
    have hlt : κ p < κ q := hκp q hpq'.symm
    have f1 : ((insert p (insert q ∅) : Finset (Fin v)).filter fun k' => κ k' < κ p) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, or_false,
        iff_false, not_and]
      rintro (rfl | rfl)
      · exact lt_irrefl _
      · exact not_lt.2 hlt.le
    have f2 : ((insert p (insert q ∅) : Finset (Fin v)).filter fun k' => κ k' < κ q) = {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, or_false,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd h (lt_irrefl _)
      · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
    rw [Auxiliary2232.prbSeq_def, Finset.prod_insert (by simp [hpq']), Finset.prod_insert (by simp),
      Finset.prod_empty, mul_one, f1, f2, Finset.biUnion_empty, Finset.singleton_biUnion]
  have step3 : ∀ A : Fin v → Finset (Fin 6 → ℤ),
      R A * (Auxiliary2232.prbSeq L β κ (insert p (insert q ∅)) A *
        ∏ j ∈ (insert p (insert q ∅) : Finset (Fin v))ᶜ, Auxiliary93.shapeProb L β ∅ (A j)) =
      Auxiliary2232.prbG L β κ u w p q a (fun _ => c) Y Finset.univ A := by
    intro A
    have hρ : ∏ e, Auxiliary2232.prbRho L κ u w Finset.univ A e =
        ∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e)) :=
      Finset.prod_congr rfl fun e _ => by
        simp only [Auxiliary2232.prbRho_def, Finset.mem_univ, ite_true]
        exact (Auxiliary2232.prb_mergeRate_far κ u w L A e).symm
    have hπ : ∏ j, Auxiliary2232.prbPi L β p q a (fun _ => c) A j =
        ∏ j ∈ (insert p (insert q ∅) : Finset (Fin v))ᶜ,
          Auxiliary93.shapeProb L β ∅ (A j) * (((A j).card : ℝ≥0∞) ^ a j * c (A j)) := by
      rw [Auxiliary2232.prb_prod_pair p q hpq']
      simp only [Auxiliary2232.prbPi_def, true_or, or_true, ite_true, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' : ¬ (j = p ∨ j = q) := by simpa using hj
      simp only [hj', ite_false]
    simp only [R, Auxiliary2232.prbR_def, Auxiliary2232.prbG_def, Finset.mem_univ, not_true_eq_false, false_imp_iff,
      implies_true, true_and]
    split_ifs
    · rw [hρ, hπ, hseq, Auxiliary2232.prb_prod_pair p q hpq' (fun j => ((A j).card : ℝ≥0∞) ^ a j * c (A j))]
      simp only [Y, G, div_eq_mul_inv, Finset.prod_mul_distrib]
      ring
    · rw [zero_mul]
  rw [tsum_congr step3]
  exact Auxiliary2232.prb_tree κ u w hβ hκ hl p q hpq' hκp hκq hpar hv a (fun _ => c)
    (fun _ _ _ => hcmono) (fun _ _ _ z C => Auxiliary2232.prb_cut_inv L β γ z C) Y

/-- The volume factor of a nonempty shape in normalized units. -/
private theorem prb_card_unit {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (X : Finset (Fin 6 → ℤ)) (hX : X.Nonempty) (d m : ℕ) (hd : 1 ≤ d) :
    (X.card : ℝ≥0∞) ^ (d - 1) * (X.card : ℝ≥0∞) ^ m = (X.card : ℝ≥0∞) *
      (ENNReal.ofReal (zetaReal L β ^ (((d + m : ℕ) : ℤ) - 2)) *
        ENNReal.ofReal (normalizedVolume L β X ^ ((d + m : ℕ) - (2 : ℤ)))) := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  rw [← pow_add, Auxiliary2113.card_pow_eq _ hζ X.card (d - 1 + m) (Finset.card_pos.2 hX), Auxiliary2232.prb_nv]
  have he : (((d - 1 + m : ℕ) : ℤ) - 1) = ((d + m : ℕ) : ℤ) - 2 := by
    push_cast [Nat.cast_sub hd]; ring
  rw [he]

/-- The retained pair in normalized units. -/
private theorem prb_pair_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (h : ℝ≥0∞ → ℝ≥0∞) (dp ap dq aq : ℕ) (hdp : 1 ≤ dp) (hdq : 1 ≤ dq) :
    let c := fun B : Finset (Fin 6 → ℤ) =>
      if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0
    (∑' X : Finset (Fin 6 → ℤ), ∑' Z : Finset (Fin 6 → ℤ), (if (0 : Fin 6 → ℤ) ∈ X then
        mergeRate L (X : Set (Fin 6 → ℤ)) Z *
          ((X.card : ℝ≥0∞) ^ (dp - 1) * (Z.card : ℝ≥0∞) ^ (dq - 1)) *
          (Auxiliary93.shapeProb L β ∅ X * Auxiliary93.shapeProb L β X Z * ((X.card : ℝ≥0∞) ^ ap * c X) *
            ((Z.card : ℝ≥0∞) ^ aq * c Z) * h (mergeRate L (X : Set (Fin 6 → ℤ)) Z)) /
          (X.card : ℝ≥0∞) else 0)) =
      ENNReal.ofReal (zetaReal L β ^ (((dp + ap : ℕ) : ℤ) - 2)) *
        ENNReal.ofReal (zetaReal L β ^ (((dq + aq : ℕ) : ℤ) - 2)) *
        ∑' A : Finset (Fin 6 → ℤ),
          percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ∑' C : Finset (Fin 6 → ℤ),
            percolationMeasure L β {ω | (C : Set (Fin 6 → ℤ)) ∈ clustersOff A ω} *
              ((C.card : ℝ≥0∞) * mergeRate L A C) *
              (ENNReal.ofReal (normalizedVolume L β A ^ ((dp + ap : ℕ) - (2 : ℤ))) * c A *
                ENNReal.ofReal (normalizedVolume L β C ^ ((dq + aq : ℕ) - (2 : ℤ))) * c C *
                h (mergeRate L A C)) := by
  intro c
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun X => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun Z => ?_
  have hsp : percolationMeasure L β {ω | (Z : Set (Fin 6 → ℤ)) ∈ clustersOff X ω} =
      Auxiliary93.shapeProb L β X Z := rfl
  rw [Auxiliary93.rootProb_eq, hsp]
  by_cases h0 : (0 : Fin 6 → ℤ) ∈ X
  swap
  · simp [h0]
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp [h0]
  have hX : X.Nonempty := ⟨0, h0⟩
  have hX0 : (X.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hX).ne'
  simp only [h0, ite_true]
  calc _ = ((X.card : ℝ≥0∞) ^ (dp - 1) * (X.card : ℝ≥0∞) ^ ap) *
        ((Z.card : ℝ≥0∞) ^ (dq - 1) * (Z.card : ℝ≥0∞) ^ aq) *
        (mergeRate L (X : Set (Fin 6 → ℤ)) Z * Auxiliary93.shapeProb L β ∅ X * Auxiliary93.shapeProb L β X Z *
          c X * c Z * h (mergeRate L (X : Set (Fin 6 → ℤ)) Z)) * (X.card : ℝ≥0∞)⁻¹ := by
        rw [div_eq_mul_inv]; ring
    _ = ((X.card : ℝ≥0∞) * (X.card : ℝ≥0∞)⁻¹) *
        (ENNReal.ofReal (zetaReal L β ^ (((dp + ap : ℕ) : ℤ) - 2)) *
          ENNReal.ofReal (zetaReal L β ^ (((dq + aq : ℕ) : ℤ) - 2)) *
          (Auxiliary93.shapeProb L β ∅ X * (Auxiliary93.shapeProb L β X Z *
            ((Z.card : ℝ≥0∞) * mergeRate L (X : Set (Fin 6 → ℤ)) Z) *
            (ENNReal.ofReal (normalizedVolume L β X ^ ((dp + ap : ℕ) - (2 : ℤ))) * c X *
              ENNReal.ofReal (normalizedVolume L β Z ^ ((dq + aq : ℕ) - (2 : ℤ))) * c Z *
              h (mergeRate L (X : Set (Fin 6 → ℤ)) Z))))) := by
        rw [prb_card_unit hβ X hX dp ap hdp, prb_card_unit hβ Z hZ dq aq hdq]
        ring
    _ = _ := by
        rw [ENNReal.mul_inv_cancel hX0 (ENNReal.natCast_ne_top _), one_mul]

/-- The genuine pair sum is symmetric under exchanging the roles of its two clusters. -/
private theorem prb_pair_swap {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (γ : ℝ) (h : ℝ≥0∞ → ℝ≥0∞)
    (m n : ℕ) :
    let c := fun B : Finset (Fin 6 → ℤ) =>
      if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0
    (∑' A : Finset (Fin 6 → ℤ),
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
      ∑' C : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | (C : Set (Fin 6 → ℤ)) ∈ clustersOff A ω} *
          ((C.card : ℝ≥0∞) * mergeRate L A C) *
          (ENNReal.ofReal (normalizedVolume L β A ^ ((m : ℕ) - (2 : ℤ))) * c A *
            ENNReal.ofReal (normalizedVolume L β C ^ ((n : ℕ) - (2 : ℤ))) * c C *
            h (mergeRate L A C))) =
      ∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        ∑' C : Finset (Fin 6 → ℤ),
          percolationMeasure L β {ω | (C : Set (Fin 6 → ℤ)) ∈ clustersOff A ω} *
            ((C.card : ℝ≥0∞) * mergeRate L A C) *
            (ENNReal.ofReal (normalizedVolume L β A ^ ((n : ℕ) - (2 : ℤ))) * c A *
              ENNReal.ofReal (normalizedVolume L β C ^ ((m : ℕ) - (2 : ℤ))) * c C *
              h (mergeRate L A C)) := by
  intro c
  let ψ : ℕ → Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun m A =>
    ENNReal.ofReal (normalizedVolume L β A ^ ((m : ℕ) - (2 : ℤ))) * c A
  let H : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A C =>
    Auxiliary93.shapeProb L β ∅ A * Auxiliary93.shapeProb L β A C *
      (mergeRate L (A : Set (Fin 6 → ℤ)) C * (ψ m A * ψ n C * h (mergeRate L A C)))
  have hψ : ∀ m A (z : Fin 6 → ℤ), ψ m (A.image (· + z)) = ψ m A := by
    intro m A z
    simp only [ψ, c, Auxiliary2232.prb_nv, Finset.card_image_of_injective _ (add_left_injective z)]
  have hH : ∀ A C z, H (A.image (· + z)) (C.image (· + z)) = H A C := by
    intro A C z
    have h0 := Auxiliary93.shapeProb_shift L β ∅ A z
    simp only [Finset.image_empty] at h0
    simp only [H, h0, Auxiliary93.shapeProb_shift, Auxiliary2232.prb_rate_shift, hψ]
  have key := Auxiliary93.reroot_pair_ennreal H hH
  have hsp : ∀ X Y : Finset (Fin 6 → ℤ),
      percolationMeasure L β {ω | (Y : Set (Fin 6 → ℤ)) ∈ clustersOff X ω} =
        Auxiliary93.shapeProb L β X Y := fun _ _ => rfl
  calc _ = ∑' A, ∑' C, if (0 : Fin 6 → ℤ) ∈ A then (C.card : ℝ≥0∞) * H A C else 0 := by
        refine tsum_congr fun A => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun C => ?_
        rw [Auxiliary93.rootProb_eq, hsp]
        split_ifs
        · simp only [H, ψ]; ring
        · rw [zero_mul]
    _ = ∑' C, ∑' A, if (0 : Fin 6 → ℤ) ∈ C then (A.card : ℝ≥0∞) * H A C else 0 := key
    _ = _ := by
        refine tsum_congr fun C => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun A => ?_
        rw [Auxiliary93.rootProb_eq, hsp]
        split_ifs
        · simp only [H, ψ]
          rw [Auxiliary93.pair_prob_swap hL, Auxiliary45.mergeRate_symm L (A : Set (Fin 6 → ℤ)) C]
          ring
        · rw [zero_mul]

/-- The units: the graph unit and `G^(-s)` turn the full-space moments off the pair and the pair
in normalized units into the volume-biased moments and the pair sum over `χ²`. -/
private theorem prb_final {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {v s : ℕ} (u w : Fin s → Fin v)
    (hl : ∀ j, u j ≠ w j)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (hd : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hleaf : ∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1)
    (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool) (p q : Fin v) (hpq : p ≠ q) (hs : 1 ≤ s)
    (P : ℝ≥0∞) :
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    let c := fun B : Finset (Fin 6 → ℤ) =>
      if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0
    let deg := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
    (∏ j ∈ Finset.univ \ {p, q}, ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
        (deg j + a j - 1) * c B) (cluster ω 0) ∂percolationMeasure L β) *
      (ENNReal.ofReal (zetaReal L β ^ (((deg p + a p : ℕ) : ℤ) - 2)) *
        ENNReal.ofReal (zetaReal L β ^ (((deg q + a q : ℕ) : ℤ) - 2)) * P) =
      ENNReal.ofReal (exposureUnit L β graph a) * ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) *
        (P / susceptibility L β ^ 2) *
        ∏ j ∈ Finset.univ \ {p, q}, volumeBiased L β (finLift fun A => ENNReal.ofReal
          (normalizedVolume L β A ^ ((deg j + a j : ℕ) - (2 : ℤ))) * c A) := by
  intro graph c deg
  have hv := Auxiliary2232.prb_card_eq u w hl hc hd hleaf
  have hsum := Auxiliary2232.prb_sum_degree u w hl
  have hk : ∀ j, 1 ≤ deg j + a j := by
    intro j
    obtain ⟨j', hj'⟩ : ∃ j' : Fin v, j' ≠ j := by
      by_cases hjp : j = p
      · exact ⟨q, by rw [hjp]; exact hpq.symm⟩
      · exact ⟨p, Ne.symm hjp⟩
    have := Auxiliary2232.prb_degree_pos u w hc j j' (Ne.symm hj')
    simp only [deg]
    omega
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  have hχe : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hχ0 : susceptibility L β ≠ 0 := by rw [← hχe]; exact ENNReal.ofReal_ne_zero_iff.2 hχ
  have hχt : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  set e : Fin v → ℤ := fun j => ((deg j + a j : ℕ) : ℤ) - 2 with he
  have hfac : ∀ j, (∫⁻ ω, finLift (fun A => (A.card : ℝ≥0∞) ^ (deg j + a j - 1) * c A)
      (cluster ω 0) ∂percolationMeasure L β) = susceptibility L β *
        ENNReal.ofReal (zetaReal L β ^ e j) *
        volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^
          ((deg j + a j : ℕ) - (2 : ℤ))) * c A) := by
    intro j
    rw [Auxiliary2113.lintegral_card_pow_eq hβ]
    have : (((deg j + a j - 1 : ℕ) : ℤ) - 1) = ((deg j + a j : ℕ) : ℤ) - 2 := by
      have := hk j
      push_cast [Nat.cast_sub this]
      ring
    rw [this]
  set S := Finset.univ \ ({p, q} : Finset (Fin v)) with hS
  have hSc : S.card = s - 1 := by
    rw [hS, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hpq]
    omega
  have hexp : ∑ j, e j = ((∑ i, a i : ℕ) : ℤ) - 2 := by
    simp only [he, Finset.sum_sub_distrib, Nat.cast_add, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ∑ j, (deg j : ℤ) = 2 * s := by
      simp only [deg]; exact_mod_cast hsum
    have hv' : (v : ℤ) = s + 1 := by exact_mod_cast hv
    push_cast
    rw [h1, nsmul_eq_mul, hv']
    ring
  have hsplit : ∑ j ∈ S, e j + e p + e q = ((∑ i, a i : ℕ) : ℤ) - 2 := by
    rw [← hexp, ← Finset.sum_sdiff (Finset.subset_univ ({p, q} : Finset (Fin v))),
      Finset.sum_pair hpq]
    ring
  have hU : ENNReal.ofReal (exposureUnit L β graph a) * ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) =
      susceptibility L β ^ (s + 1) * ENNReal.ofReal (zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)) := by
    simp only [exposureUnit, cycleUnitT, graph, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by positivity), ← hχe, ← ENNReal.ofReal_pow hχ.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, zpow_neg, zpow_natCast]
    field_simp
    ring
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (zpow_pos hζ _).le),
    Auxiliary2232.prb_prod_zpow _ _ hζ.ne', hSc, hU]
  have hz : ENNReal.ofReal (zetaReal L β ^ ∑ j ∈ S, e j) *
      ENNReal.ofReal (zetaReal L β ^ e p) * ENNReal.ofReal (zetaReal L β ^ e q) =
      ENNReal.ofReal (zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)) := by
    rw [← ENNReal.ofReal_mul (zpow_pos hζ _).le, ← ENNReal.ofReal_mul (by positivity),
      ← zpow_add₀ hζ.ne', ← zpow_add₀ hζ.ne', hsplit]
  have hχs : susceptibility L β ^ (s + 1) = susceptibility L β ^ (s - 1) * susceptibility L β ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hinv : susceptibility L β ^ 2 * (susceptibility L β ^ 2)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (pow_ne_zero _ hχ0) (ENNReal.pow_ne_top hχt)
  rw [← hz, hχs, div_eq_mul_inv]
  calc _ = susceptibility L β ^ (s - 1) * (ENNReal.ofReal (zetaReal L β ^ ∑ j ∈ S, e j) *
        ENNReal.ofReal (zetaReal L β ^ e p) * ENNReal.ofReal (zetaReal L β ^ e q)) * P *
        ∏ j ∈ S, volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^
          ((deg j + a j : ℕ) - (2 : ℤ))) * c A) := by ring
    _ = _ := by
      rw [show ∀ x y z w : ℝ≥0∞, x * y * z * w = x * (susceptibility L β ^ 2 *
          (susceptibility L β ^ 2)⁻¹) * y * z * w from fun x y z w => by rw [hinv, mul_one]]
      ring

theorem pair_sum_bound :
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
      ∀ (k : Fin s) (h : ℝ≥0∞ → ℝ≥0∞), Monotone h →
        let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
          volumeBiased L β (finLift fun A => ENNReal.ofReal
            (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
        exposureSum L β graph root
          (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
            ∀ j ∈ graph.parityClass false,
              (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
          (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
          (withCutoff L β graph a γ fun _ A _ _ => h (mergeRate L (A (u k)) (A (w k)))) ≤
            ENNReal.ofReal (exposureUnit L β graph a) *
          ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) *
          ((∑' A : Finset (Fin 6 → ℤ),
              percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
              ∑' C : Finset (Fin 6 → ℤ),
                percolationMeasure L β {ω | (C : Set (Fin 6 → ℤ)) ∈ clustersOff A ω} *
                  ((C.card : ℝ≥0∞) * mergeRate L A C) *
                  (ENNReal.ofReal (Z A ^ ((degree (u k) + a (u k) : ℕ) - (2 : ℤ))) *
                    (if lam ^ γ ≤ Z A then 1 else 0) *
                    ENNReal.ofReal (Z C ^ ((degree (w k) + a (w k) : ℕ) - (2 : ℤ))) *
                    (if lam ^ γ ≤ Z C then 1 else 0) * h (mergeRate L A C))) /
            susceptibility L β ^ 2) *
            ∏ j ∈ Finset.univ \ {u k, w k}, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0) := by
  intro L hL β hβ v s u w root hl hc a γ odd graph lam Z degree hbip hdeg hleaf k h _ moment
  have hs : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by subst h0; exact k.elim0
  have hpq : u k ≠ w k := hl k
  have hdu : 1 ≤ degree (u k) := Auxiliary2232.prb_degree_pos u w hc (u k) (w k) hpq
  have hdw : 1 ≤ degree (w k) := Auxiliary2232.prb_degree_pos u w hc (w k) (u k) hpq.symm
  by_cases hk : odd (u k) = true
  · have hq : odd (w k) = false := by
      have := hbip k
      rw [hk] at this
      simpa using this.symm
    have e0 := prb_core hβ u w root hl hc a γ odd hdeg hleaf k h (u k) (w k) hk hq
      (Or.inl ⟨rfl, rfl⟩)
    have e1 := prb_pair_eq hβ γ h (degree (u k)) (a (u k)) (degree (w k)) (a (w k)) hdu hdw
    have e2 := prb_final hL hβ u w hl hc hdeg hleaf a γ odd (u k) (w k) hpq hs
    exact e0.trans (le_of_eq ((congrArg (HMul.hMul _) e1).trans (e2 _)))
  · have hp : odd (w k) = true := by
      have := hbip k
      simp only [Bool.not_eq_true] at hk
      rw [hk] at this
      simpa using this.symm
    have hq : odd (u k) = false := by simpa using hk
    have e0 := prb_core hβ u w root hl hc a γ odd hdeg hleaf k h (w k) (u k) hp hq
      (Or.inr ⟨rfl, rfl⟩)
    have e1 := prb_pair_eq hβ γ h (degree (w k)) (a (w k)) (degree (u k)) (a (u k)) hdw hdu
    have esw := prb_pair_swap hL β γ h (degree (w k) + a (w k)) (degree (u k) + a (u k))
    have e2 := prb_final hL hβ u w hl hc hdeg hleaf a γ odd (w k) (u k) hpq.symm hs
    refine e0.trans (le_of_eq ((congrArg (HMul.hMul _) (e1.trans
      (congrArg (HMul.hMul _) esw))).trans ((e2 _).trans ?_)))
    rw [Finset.pair_comm (w k) (u k)]

end Aux5Split
end Z6
