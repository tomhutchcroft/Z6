module

public import Mathlib
public import Z6.Proofs.OddFirstPathSumBoundAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TwoPoint.Translation

/-! # Tools for the odd-first path sum bound, part two -/

public section

open MeasureTheory Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2202

theorem psb_occurs_update {v : ℕ} (S : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ))
    (j : Fin v) (hj : j ∉ S) (C : Finset (Fin 6 → ℤ)) :
    Auxiliary1205.occurs S (Function.update A j C) = Auxiliary1205.occurs S A := by
  have he : ∀ k ∈ S, Function.update A j C k = A k := fun k hk =>
    Function.update_of_ne (fun h => hj (by rw [← h]; exact hk)) _ _
  have heq : Set.EqOn (Function.update A j C) A S := fun k hk => he k hk
  ext ω
  simp only [Auxiliary1205.occurs, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => by rw [← he k hk]; exact h1 k hk, h2.congr heq⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => by rw [he k hk]; exact h1 k hk, h2.congr heq.symm⟩

theorem psb_occurs_shift (L : ℕ) (β : ℝ≥0) {v : ℕ} (S : Finset (Fin v))
    (A : Fin v → Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    percolationMeasure L β (Auxiliary1205.occurs S fun k => (A k).image (· + x)) =
      percolationMeasure L β (Auxiliary1205.occurs S A) := by
  rw [← (measurePreserving_shiftConfig L β x).measure_preimage
    (Auxiliary1205.meas_occurs _ _).nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Auxiliary1205.occurs, Set.mem_ofPred_eq]
  have hinj : Set.InjOn (fun k => (A k).image (· + x)) S ↔ Set.InjOn A S :=
    ⟨fun h a ha b hb hab => h ha hb (by simp only [hab]),
      fun h a ha b hb hab => h ha hb ((Finset.image_injective (add_left_injective x)) hab)⟩
  rw [hinj]
  refine and_congr_left fun _ => forall_congr' fun k => forall_congr' fun _ => ?_
  change (∃ y, cluster (shiftConfig x ω) y = _) ↔ ∃ y, cluster ω y = _
  simp only [Finset.coe_image]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y - x, (add_left_injective x).image_injective ?_⟩
    rw [← cluster_shiftConfig, sub_add_cancel, hy]
  · rintro ⟨y, hy⟩
    exact ⟨y + x, by rw [cluster_shiftConfig, hy]⟩

/-- Rerooting a translation-invariant tuple sum. -/
theorem psb_reroot {v : ℕ} (F : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
    (hs : ∀ A (x : Fin 6 → ℤ), F (fun k => (A k).image (· + x)) = F A)
    (hz : ∀ A k, A k = ∅ → F A = 0) (r p : Fin v) :
    (∑' A, if (0 : Fin 6 → ℤ) ∈ A r then F A / ((A r).card : ℝ≥0∞) else 0) =
      ∑' A, if (0 : Fin 6 → ℤ) ∈ A p then F A / ((A p).card : ℝ≥0∞) else 0 := by
  let sh : (Fin v → Finset (Fin 6 → ℤ)) → (Fin 6 → ℤ) → (Fin v → Finset (Fin 6 → ℤ)) :=
    fun A x k => (A k).image (· + x)
  let f (r p : Fin v) (q : (Fin v → Finset (Fin 6 → ℤ)) × (Fin 6 → ℤ)) : ℝ≥0∞ :=
    if (0 : Fin 6 → ℤ) ∈ q.1 r ∧ q.2 ∈ q.1 p then
      F q.1 / ((q.1 r).card : ℝ≥0∞) / ((q.1 p).card : ℝ≥0∞) else 0
  have h (r p) : (∑' A, if (0 : Fin 6 → ℤ) ∈ A r then F A / ((A r).card : ℝ≥0∞) else 0) =
      ∑' q, f r p q := by
    rw [tsum_prod']
    refine tsum_congr fun A => ?_
    rw [tsum_eq_sum (s := A p) (fun x hx => ite_eq_right (fun he => hx he.2))]
    by_cases ha : (0 : Fin 6 → ℤ) ∈ A r
    · simp only [ha, true_and, ite_true]
      rw [Finset.sum_congr rfl (g := fun _ => F A / ((A r).card : ℝ≥0∞) / ((A p).card : ℝ≥0∞))
        (fun x hx => ite_eq_left hx), Finset.sum_const, nsmul_eq_mul, mul_comm]
      rcases (A p).eq_empty_or_nonempty with hp | hp
      · simp [hz A p hp]
      · exact (ENNReal.div_mul_cancel (by exact_mod_cast (Finset.card_pos.mpr hp).ne')
          (by finiteness)).symm
    · simp [ha]
  let τ := fun q : (Fin v → Finset (Fin 6 → ℤ)) × (Fin 6 → ℤ) => (sh q.1 (-q.2), -q.2)
  have hi : Function.Involutive τ := by
    rintro ⟨A, x⟩
    simp only [τ, sh, neg_neg, Prod.mk.injEq, and_true]
    funext k
    simp only [Finset.image_image, Function.comp_def, add_assoc, neg_add_cancel, add_zero,
      Finset.image_id']
  rw [h r p, h p r, ← hi.toPerm.tsum_eq (f p r)]
  refine tsum_congr fun ⟨A, x⟩ => ?_
  change f r p (A, x) = f p r (sh A (-x), -x)
  have hh (k) (y : Fin 6 → ℤ) : y + -x ∈ sh A (-x) k ↔ y ∈ A k := by simp [sh]
  have h1 : (0 : Fin 6 → ℤ) ∈ sh A (-x) p ↔ x ∈ A p := by simpa using hh p x
  have h2 : -x ∈ sh A (-x) r ↔ (0 : Fin 6 → ℤ) ∈ A r := by simpa using hh r 0
  have hc (k) : (sh A (-x) k).card = (A k).card :=
    Finset.card_image_of_injective _ (add_left_injective _)
  simp only [f, h1, h2, hc, sh, hs, and_comm]
  split <;> simp [div_eq_mul_inv, mul_right_comm]

/-- The reachability of a position within `n` contacts of `i`. -/
def psbReach {v s : ℕ} (u w : Fin s → Fin v) (i : Fin v) : ℕ → Fin v → Prop
  | 0, j => j = i
  | n + 1, j => psbReach u w i n j ∨
      ∃ e, (u e = j ∧ psbReach u w i n (w e)) ∨ (w e = j ∧ psbReach u w i n (u e))

/-- A breadth-first key of a connected contact graph rooted at `i`. -/
theorem psb_key {v s : ℕ} (u w : Fin s → Fin v) (i : Fin v)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) :
    ∃ κ : Fin v → ℕ, Function.Injective κ ∧ (∀ k, k ≠ i → κ i < κ k) ∧
      ∀ j, j ≠ i → ∃ e, (u e = j ∧ κ (w e) < κ j) ∨ (w e = j ∧ κ (u e) < κ j) := by
  have hex : ∀ j, ∃ n, psbReach u w i n j := by
    intro j
    induction hc i j with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ := hbc
      refine ⟨n + 1, Or.inr ⟨k, ?_⟩⟩
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, by rw [h1]; exact hn⟩
      · exact Or.inl ⟨h1, by rw [h2]; exact hn⟩
  let d : Fin v → ℕ := fun j => Nat.find (hex j)
  have hd0 : d i = 0 := Nat.find_eq_zero (hex i) |>.2 rfl
  have hdpos : ∀ k, k ≠ i → 1 ≤ d k := fun k hk => by
    by_contra h
    exact hk ((Nat.find_eq_zero (hex k)).1 (Nat.lt_one_iff.1 (not_le.1 h)))
  refine ⟨fun j => d j * v + j.val, ?_, ?_, ?_⟩
  · intro j k hjk
    have hm : ∀ x : Fin v, (d x * v + x.val) % v = x.val := fun x => by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
    have := congrArg (· % v) hjk
    simp only [hm] at this
    exact Fin.ext this
  · intro k hk
    have h1 := hdpos k hk
    simp only [hd0, zero_mul, zero_add]
    have : v ≤ d k * v := Nat.le_mul_of_pos_left v h1
    have := i.isLt
    omega
  · intro j hj
    obtain ⟨m, hm⟩ : ∃ m, d j = m + 1 := ⟨d j - 1, by have := hdpos j hj; omega⟩
    have hspec : psbReach u w i (m + 1) j := hm ▸ Nat.find_spec (hex j)
    have hmin : ¬ psbReach u w i m j := Nat.find_min (hex j) (by simp only [d] at hm; omega)
    rcases hspec with h | ⟨e, he⟩
    · exact absurd h hmin
    · have hlt : ∀ k, psbReach u w i m k → d k * v + k.val < d j * v + j.val := by
        intro k hk
        have h1 : d k ≤ m := Nat.find_min' _ hk
        have h2 : d k * v ≤ m * v := Nat.mul_le_mul_right v h1
        have h3 := k.isLt
        rw [hm, add_mul, one_mul]
        omega
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, Or.inl ⟨h1, hlt _ h2⟩⟩
      · exact ⟨e, Or.inr ⟨h1, hlt _ h2⟩⟩

/-- The tuple weight rooted at `i`: contact weights, volume marks and tests. -/
noncomputable def psbR (L : ℕ) {v s : ℕ} (u w : Fin s → Fin v) (i : Fin v) (a : Fin v → ℕ)
    (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞) (A : Fin v → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  if (0 : Fin 6 → ℤ) ∈ A i then
    (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) *
      (∏ k, ((A k).card : ℝ≥0∞) ^ a k * h k (A k)) / ((A i).card : ℝ≥0∞)
  else 0

theorem psbR_def (L : ℕ) {v s : ℕ} (u w : Fin s → Fin v) (i : Fin v) (a : Fin v → ℕ)
    (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞) (A : Fin v → Finset (Fin 6 → ℤ)) :
    psbR L u w i a h A = if (0 : Fin 6 → ℤ) ∈ A i then
      (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) *
        (∏ k, ((A k).card : ℝ≥0∞) ^ a k * h k (A k)) / ((A i).card : ℝ≥0∞)
    else 0 := by
  rw [psbR]

/-- Off the root, the tuple weight is a contact weight times an increasing function of the
coordinate. -/
theorem psbR_split (L : ℕ) {v s : ℕ} (u w : Fin s → Fin v) (hl : ∀ e, u e ≠ w e) (i : Fin v)
    (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞) (j : Fin v) (hj : j ≠ i)
    (e0 : Fin s) (he0 : u e0 = j ∨ w e0 = j) (hmono : ∀ C C', C ⊆ C' → h j C ≤ h j C')
    (A : Fin v → Finset (Fin 6 → ℤ)) :
    ∃ (B : Finset (Fin 6 → ℤ)) (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞),
      (∀ C C', C ⊆ C' → Φ C ≤ Φ C') ∧
      ∀ C, psbR L u w i a h (Function.update A j C) =
        mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C := by
  let o := if u e0 = j then w e0 else u e0
  let Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun C =>
    if (0 : Fin 6 → ℤ) ∈ A i then
      (∏ e ∈ Finset.univ.erase e0, mergeRate L (Function.update A j C (u e) : Set (Fin 6 → ℤ))
        (Function.update A j C (w e))) *
        (∏ k, ((Function.update A j C k).card : ℝ≥0∞) ^ a k * h k (Function.update A j C k)) /
        ((A i).card : ℝ≥0∞)
    else 0
  have hAi : ∀ C, Function.update A j C i = A i := fun C => Function.update_of_ne hj.symm _ _
  refine ⟨A o, Φ, ?_, ?_⟩
  · intro C C' hCC'
    have hsub : ∀ k, Function.update A j C k ⊆ Function.update A j C' k := by
      intro k
      by_cases hk : k = j
      · subst hk; simpa using hCC'
      · simp [Function.update_of_ne hk]
    have hh : ∀ k, h k (Function.update A j C k) ≤ h k (Function.update A j C' k) := by
      intro k
      by_cases hk : k = j
      · subst hk; simpa using hmono _ _ hCC'
      · simp [Function.update_of_ne hk]
    simp only [Φ]
    split_ifs
    · refine ENNReal.div_le_div_right (mul_le_mul' (Finset.prod_le_prod fun e _ =>
        psb_mergeRate_mono L (hsub _) (hsub _)) (Finset.prod_le_prod fun k _ => ?_)) _
      refine mul_le_mul' ?_ (hh k)
      gcongr
      exact hsub k
    · exact le_rfl
  · intro C
    have he : mergeRate L (Function.update A j C (u e0) : Set (Fin 6 → ℤ))
        (Function.update A j C (w e0)) = mergeRate L (C : Set (Fin 6 → ℤ)) (A o) := by
      rcases he0 with h1 | h1
      · have h2 : w e0 ≠ j := fun h2 => hl e0 (h1.trans h2.symm)
        simp only [o, h1, ite_true, Function.update_self, Function.update_of_ne h2]
      · have h2 : u e0 ≠ j := fun h2 => hl e0 (h2.trans h1.symm)
        simp only [o, h2, ite_false, h1, Function.update_self, Function.update_of_ne h2]
        exact Auxiliary45.mergeRate_symm L _ _
    simp only [psbR, Φ, hAi]
    split_ifs
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e0), he]
      simp only [div_eq_mul_inv, mul_assoc]
    · simp

/-- The odd-first law with the exceptional position `i` dominated by independent full-space
clusters, for a weight that off `i` is a contact weight times an increasing function. -/
theorem psb_chain {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {v : ℕ}
    (R : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞) (i : Fin v) (odd : Fin v → Bool)
    (hR : ∀ j, j ≠ i → ∀ A, ∃ (B : Finset (Fin 6 → ℤ)) (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞),
      (∀ C C', C ⊆ C' → Φ C ≤ Φ C') ∧
      ∀ C, R (Function.update A j C) = mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C) :
    ∑' A, R A * (percolationMeasure L β
        (Auxiliary1205.occurs (Finset.univ.filter fun j => odd j = true) A) *
      ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β
        ((Finset.univ.filter fun j => odd j = true).biUnion A) (A j))) ≤
      ∑' A, R A * ∏ j, Auxiliary93.shapeProb L β ∅ (A j) := by
  set O := Finset.univ.filter fun j => odd j = true with hO
  let U : (Fin v → Finset (Fin 6 → ℤ)) → Finset (Fin 6 → ℤ) := fun A => O.biUnion A
  have hU : ∀ A j C, j ∉ O → U (Function.update A j C) = U A := by
    intro A j C hj
    refine Finset.biUnion_congr rfl fun k hk => ?_
    exact Function.update_of_ne (fun h => hj (by rw [← h]; exact hk)) _ _
  let E := Finset.univ.filter fun j => odd j = false ∧ j ≠ i
  have hEO : ∀ j ∈ E, j ∉ O := fun j hj => by
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hj.1]; exact Bool.false_ne_true
  have hEi : ∀ j ∈ E, j ≠ i := fun j hj => (Finset.mem_filter.1 hj).2.2
  let fi : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
    if odd i then 1 else Auxiliary93.shapeProb L β (U A) (A i)
  let X : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
    percolationMeasure L β (Auxiliary1205.occurs O A) * fi A
  have hX : ∀ A j C, j ∈ E → X (Function.update A j C) = X A := by
    intro A j C hj
    simp only [X, fi, psb_occurs_update O A j (hEO j hj), hU A j C (hEO j hj),
      Function.update_of_ne (hEi j hj).symm]
  let P0 : (Fin v → Finset (Fin 6 → ℤ)) → Fin v → ℝ≥0∞ := fun A k =>
    Auxiliary93.shapeProb L β ∅ (A k)

  have hstart : ∀ A, percolationMeasure L β (Auxiliary1205.occurs O A) *
      ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β (U A) (A j)) =
      X A * ((∏ j ∈ E, Auxiliary93.shapeProb L β (U A) (A j)) * ∏ j ∈ E \ E, P0 A j) := by
    intro A
    rw [Finset.sdiff_self, Finset.prod_empty, mul_one]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => odd j = false ∧ j ≠ i)]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬ (odd j = false ∧ j ≠ i)),
        (if odd j then 1 else Auxiliary93.shapeProb L β (U A) (A j)) = fi A := by
      rw [Finset.prod_eq_single_of_mem i (by simp)]
      intro j hj hji
      have : odd j = true := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hj
        by_contra hc
        exact hji (hj (by simpa using hc))
      simp [this]
    have h3 : ∏ j ∈ E, (if odd j then 1 else Auxiliary93.shapeProb L β (U A) (A j)) =
        ∏ j ∈ E, Auxiliary93.shapeProb L β (U A) (A j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2.1]; rfl
    change percolationMeasure L β (Auxiliary1205.occurs O A) *
      ((∏ j ∈ E, (if odd j then 1 else Auxiliary93.shapeProb L β (U A) (A j))) *
        ∏ j ∈ Finset.univ.filter (fun j => ¬ (odd j = false ∧ j ≠ i)),
          (if odd j then 1 else Auxiliary93.shapeProb L β (U A) (A j))) = _
    rw [h2, h3]
    simp only [X]
    ring
  have stepB : ∀ F : Finset (Fin v), F ⊆ E →
      ∑' A, R A * (X A * ((∏ j ∈ F, Auxiliary93.shapeProb L β (U A) (A j)) * ∏ j ∈ E \ F, P0 A j)) ≤
        ∑' A, R A * (X A * ∏ j ∈ E, P0 A j) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert j F hjF ih =>
      intro hsub
      have hjE : j ∈ E := hsub (Finset.mem_insert_self _ _)
      have hFE : F ⊆ E := fun k hk => hsub (Finset.mem_insert_of_mem hk)
      let F1 : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
        X A * (∏ k ∈ F, Auxiliary93.shapeProb L β (U A) (A k)) * ∏ k ∈ E \ insert j F, P0 A k
      have hF1 : ∀ A C, F1 (Function.update A j C) = F1 A := by
        intro A C
        have e1 : ∏ k ∈ F, Auxiliary93.shapeProb L β (U A) (Function.update A j C k) =
            ∏ k ∈ F, Auxiliary93.shapeProb L β (U A) (A k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [Function.update_of_ne (fun h => hjF (by rw [← h]; exact hk))]
        have e2 : ∏ k ∈ E \ insert j F, P0 (Function.update A j C) k =
            ∏ k ∈ E \ insert j F, P0 A k := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have : k ≠ j := fun h =>
            (Finset.mem_sdiff.1 hk).2 (by rw [h]; exact Finset.mem_insert_self _ _)
          simp only [P0, Function.update_of_ne this]
        simp only [F1, hX A j C hjE, hU A j C (hEO j hjE)]
        rw [e1, e2]
      have key := psb_peel1 hβ j R F1 U (hR j (hEi j hjE)) hF1
        (fun A C => hU A j C (hEO j hjE))
      have hEF : E \ F = insert j (E \ insert j F) := by
        rw [Finset.sdiff_insert, Finset.insert_erase (Finset.mem_sdiff.2 ⟨hjE, hjF⟩)]
      refine le_trans (le_of_eq ?_) (key.trans (le_trans (le_of_eq ?_) (ih hFE)))
      · refine tsum_congr fun A => ?_
        rw [Finset.prod_insert hjF]
        simp only [F1]
        ring
      · refine tsum_congr fun A => ?_
        rw [hEF, Finset.prod_insert (by simp)]
        simp only [F1, P0]
        ring
  let κ0 : Fin v → ℕ := fun k => if k = i then 0 else k.val + 1
  have hκ0 : Function.Injective κ0 := by
    intro j k hjk
    simp only [κ0] at hjk
    split_ifs at hjk with h1 h2 h2 <;>
      first | (rw [h1, h2]) | omega
  have hκ0i : ∀ k, k ≠ i → κ0 i < κ0 k := fun k hk => by simp [κ0, hk]
  have hiO : ∀ A, X A ≤ psbSeq L β κ0 (insert i O) A := by
    intro A
    by_cases hi : odd i = true
    · have hiO : i ∈ O := by simp [O, hi]
      simp only [X, fi, hi, ite_true, mul_one, Finset.insert_eq_of_mem hiO]
      exact psb_occurs_le_seq L β κ0 hκ0 O A
    · have hiO : i ∉ O := by simp [O, hi]
      simp only [X, fi, hi]
      exact (psb_occurs_insert L β O A i hiO).trans (psb_occurs_le_seq L β κ0 hκ0 _ A)
  have hEc : E = (insert i O)ᶜ := by
    ext j
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [h1]; exact Bool.false_ne_true⟩
    · rintro ⟨h1, h2⟩; exact ⟨by simpa using h2, h1⟩
  have stepD : ∀ S : Finset (Fin v), i ∉ S →
      ∑' A, R A * (psbSeq L β κ0 (insert i S) A * ∏ k ∈ (insert i S)ᶜ, P0 A k) ≤
        ∑' A, R A * ∏ k, P0 A k := by
    intro S
    induction S using Finset.induction_on_max_value κ0 with
    | empty =>
      intro _
      refine le_of_eq (tsum_congr fun A => ?_)
      congr 1
      have hf : (({i} : Finset (Fin v)).filter fun k' => κ0 k' < κ0 i) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl; exact lt_irrefl _
      rw [show insert i (∅ : Finset (Fin v)) = {i} from rfl, psbSeq_def, Finset.prod_singleton, hf,
        Finset.biUnion_empty, ← Finset.prod_mul_prod_compl {i}, Finset.prod_singleton]
    | insert m T hmT hle ih =>
      intro hi
      have hmi : m ≠ i := fun h => hi (by rw [h]; exact Finset.mem_insert_self _ _)
      have hiT : i ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
      set S' := insert i T with hS'
      have hmS' : m ∉ S' := by
        simp only [S', Finset.mem_insert, not_or]; exact ⟨hmi, hmT⟩
      have hlt : ∀ k ∈ S', κ0 k < κ0 m := by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hκ0i m hmi
        · exact lt_of_le_of_ne (hle k hk) fun h => hmT (by rw [← hκ0 h]; exact hk)
      have hins : insert i (insert m T) = insert m S' := Finset.insert_comm _ _ _
      let F1 : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
        psbSeq L β κ0 S' A * ∏ k ∈ S'ᶜ.erase m, P0 A k
      have hF1 : ∀ A C, F1 (Function.update A m C) = F1 A := by
        intro A C
        have e2 : ∏ k ∈ S'ᶜ.erase m, P0 (Function.update A m C) k = ∏ k ∈ S'ᶜ.erase m, P0 A k :=
          Finset.prod_congr rfl fun k hk => by
            simp only [P0, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        simp only [F1, psbSeq_update L β κ0 hmS']
        rw [e2]
      have hV : ∀ (A : Fin v → Finset (Fin 6 → ℤ)) (C : Finset (Fin 6 → ℤ)),
          S'.biUnion (Function.update A m C) = S'.biUnion A := by
        intro A C
        refine Finset.biUnion_congr rfl fun k hk => ?_
        exact Function.update_of_ne (fun h => hmS' (by rw [← h]; exact hk)) _ _
      have key := psb_peel1 hβ m R F1 (fun A => S'.biUnion A) (hR m hmi) hF1 hV
      refine le_trans (le_of_eq ?_) (key.trans (le_trans (le_of_eq ?_) (ih hiT)))
      · refine tsum_congr fun A => ?_
        rw [hins, psbSeq_insert L β κ0 hmS' hlt, Finset.compl_insert]
        simp only [F1]
        ring
      · refine tsum_congr fun A => ?_
        simp only [F1]
        rw [← Finset.mul_prod_erase (S'ᶜ) (P0 A) (Finset.mem_compl.2 hmS')]
        simp only [P0]
        ring
  have hOi : insert i (O.erase i) = insert i O := by
    ext k; simp only [Finset.mem_insert, Finset.mem_erase]; tauto
  calc _ = ∑' A, R A * (X A * ((∏ j ∈ E, Auxiliary93.shapeProb L β (U A) (A j)) * ∏ j ∈ E \ E, P0 A j)) :=
        tsum_congr fun A => by rw [← hstart A]
    _ ≤ ∑' A, R A * (X A * ∏ j ∈ E, P0 A j) := stepB E subset_rfl
    _ ≤ ∑' A, R A * (psbSeq L β κ0 (insert i (O.erase i)) A *
          ∏ k ∈ (insert i (O.erase i))ᶜ, P0 A k) := by
        refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
        rw [hOi, ← hEc]
        exact mul_le_mul_left (hiO A) _
    _ ≤ _ := stepD (O.erase i) (Finset.notMem_erase i O)

end Auxiliary2202
end Z6
