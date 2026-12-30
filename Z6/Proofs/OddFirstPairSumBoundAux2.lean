module

public import Mathlib
public import Z6.Proofs.OddFirstPairSumBoundAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.Brackets

/-! # Tools for the odd-first pair sum bound, part two -/

public section

open MeasureTheory Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2232

/-- The tuple weight rooted at `p`: contact weights, volume marks, tests, and a pair factor of
the positions `p` and `q`. -/
noncomputable def prbR (L : ℕ) {v s : ℕ} (u w : Fin s → Fin v) (p q : Fin v) (a : Fin v → ℕ)
    (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (G : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Fin v → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  if (0 : Fin 6 → ℤ) ∈ A p then
    (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) *
      (∏ k, ((A k).card : ℝ≥0∞) ^ a k * h k (A k)) * G (A p) (A q) / ((A p).card : ℝ≥0∞)
  else 0

/-- Off the pair, the tuple weight is a contact weight times an increasing function of the
coordinate. -/
theorem prbR_split (L : ℕ) {v s : ℕ} (u w : Fin s → Fin v) (hl : ∀ e, u e ≠ w e) (p q : Fin v)
    (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (G : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞) (j : Fin v) (hjp : j ≠ p)
    (hjq : j ≠ q) (e0 : Fin s) (he0 : u e0 = j ∨ w e0 = j)
    (hmono : ∀ C C', C ⊆ C' → h j C ≤ h j C') (A : Fin v → Finset (Fin 6 → ℤ)) :
    ∃ (B : Finset (Fin 6 → ℤ)) (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞),
      (∀ C C', C ⊆ C' → Φ C ≤ Φ C') ∧
      ∀ C, prbR L u w p q a h G (Function.update A j C) =
        mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C := by
  let o := if u e0 = j then w e0 else u e0
  let Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun C =>
    if (0 : Fin 6 → ℤ) ∈ A p then
      (∏ e ∈ Finset.univ.erase e0, mergeRate L (Function.update A j C (u e) : Set (Fin 6 → ℤ))
        (Function.update A j C (w e))) *
        (∏ k, ((Function.update A j C k).card : ℝ≥0∞) ^ a k * h k (Function.update A j C k)) *
        G (A p) (A q) / ((A p).card : ℝ≥0∞)
    else 0
  have hAp : ∀ C, Function.update A j C p = A p := fun C => Function.update_of_ne hjp.symm _ _
  have hAq : ∀ C, Function.update A j C q = A q := fun C => Function.update_of_ne hjq.symm _ _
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
    · refine ENNReal.div_le_div_right (mul_le_mul' (mul_le_mul' (Finset.prod_le_prod fun e _ =>
        prb_mergeRate_mono L (hsub _) (hsub _)) (Finset.prod_le_prod fun k _ => ?_)) le_rfl) _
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
    simp only [prbR, Φ, hAp, hAq]
    split_ifs
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e0), he]
      simp only [div_eq_mul_inv, mul_assoc]
    · simp

/-- The odd-first law with the pair `p` (odd) and `q` (even) kept under the sequential law of
two distinct clusters, every other position dominated by an independent full-space cluster, for
a weight that off the pair is a contact weight times an increasing function. -/
theorem prb_chain {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {v : ℕ}
    (R : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞) (p q : Fin v) (odd : Fin v → Bool)
    (hp : odd p = true) (hq : odd q = false) (κ : Fin v → ℕ) (hκ : Function.Injective κ)
    (hκp : ∀ k, k ≠ p → κ p < κ k) (hκq : ∀ k, k ≠ p → k ≠ q → κ q < κ k)
    (hR : ∀ j, j ≠ p → j ≠ q → ∀ A, ∃ (B : Finset (Fin 6 → ℤ))
      (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ C C', C ⊆ C' → Φ C ≤ Φ C') ∧
      ∀ C, R (Function.update A j C) = mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C) :
    ∑' A, R A * (percolationMeasure L β
        (Auxiliary1205.occurs (Finset.univ.filter fun j => odd j = true) A) *
      ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β
        ((Finset.univ.filter fun j => odd j = true).biUnion A) (A j))) ≤
      ∑' A, R A * (prbSeq L β κ (insert p (insert q ∅)) A *
        ∏ k ∈ (insert p (insert q ∅) : Finset (Fin v))ᶜ, Auxiliary93.shapeProb L β ∅ (A k)) := by
  have hpq : p ≠ q := fun h => by rw [h, hq] at hp; exact Bool.false_ne_true hp
  set O := Finset.univ.filter fun j => odd j = true with hO
  have hpO : p ∈ O := by simp [O, hp]
  have hqO : q ∉ O := by simp [O, hq]
  let U : (Fin v → Finset (Fin 6 → ℤ)) → Finset (Fin 6 → ℤ) := fun A => O.biUnion A
  have hU : ∀ A j C, j ∉ O → U (Function.update A j C) = U A := by
    intro A j C hj
    refine Finset.biUnion_congr rfl fun k hk => ?_
    exact Function.update_of_ne (fun h => hj (by rw [← h]; exact hk)) _ _
  let E := Finset.univ.filter fun j => odd j = false ∧ j ≠ q
  have hEO : ∀ j ∈ E, j ∉ O := fun j hj => by
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hj.1]; exact Bool.false_ne_true
  have hEi : ∀ j ∈ E, j ≠ q := fun j hj => (Finset.mem_filter.1 hj).2.2
  have hEp : ∀ j ∈ E, j ≠ p := fun j hj h => hEO j hj (h ▸ hpO)
  let fi : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A => Auxiliary93.shapeProb L β (U A) (A q)
  let X : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
    percolationMeasure L β (Auxiliary1205.occurs O A) * fi A
  have hX : ∀ A j C, j ∈ E → X (Function.update A j C) = X A := by
    intro A j C hj
    simp only [X, fi, prb_occurs_update O A j (hEO j hj), hU A j C (hEO j hj),
      Function.update_of_ne (hEi j hj).symm]
  let P0 : (Fin v → Finset (Fin 6 → ℤ)) → Fin v → ℝ≥0∞ := fun A k =>
    Auxiliary93.shapeProb L β ∅ (A k)
  have hstart : ∀ A, percolationMeasure L β (Auxiliary1205.occurs O A) *
      ∏ j, (if odd j then 1 else Auxiliary93.shapeProb L β (U A) (A j)) =
      X A * ((∏ j ∈ E, Auxiliary93.shapeProb L β (U A) (A j)) * ∏ j ∈ E \ E, P0 A j) := by
    intro A
    rw [Finset.sdiff_self, Finset.prod_empty, mul_one]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => odd j = false ∧ j ≠ q)]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬ (odd j = false ∧ j ≠ q)),
        (if odd j then 1 else Auxiliary93.shapeProb L β (U A) (A j)) = fi A := by
      rw [Finset.prod_eq_single_of_mem q (by simp)]
      · simp [fi, hq]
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
        ∏ j ∈ Finset.univ.filter (fun j => ¬ (odd j = false ∧ j ≠ q)),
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
      have key := prb_peel1 hβ j R F1 U (hR j (hEp j hjE) (hEi j hjE)) hF1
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
  have hiO : ∀ A, X A ≤ prbSeq L β κ (insert q O) A := fun A =>
    (prb_occurs_insert L β O A q hqO).trans (prb_occurs_le_seq L β κ hκ _ A)
  have hEc : E = (insert q O)ᶜ := by
    ext j
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [h1]; exact Bool.false_ne_true⟩
    · rintro ⟨h1, h2⟩; exact ⟨by simpa using h2, h1⟩
  have stepD : ∀ S : Finset (Fin v), p ∉ S → q ∉ S →
      ∑' A, R A * (prbSeq L β κ (insert p (insert q S)) A *
        ∏ k ∈ (insert p (insert q S))ᶜ, P0 A k) ≤
        ∑' A, R A * (prbSeq L β κ (insert p (insert q ∅)) A *
          ∏ k ∈ (insert p (insert q ∅) : Finset (Fin v))ᶜ, P0 A k) := by
    intro S
    induction S using Finset.induction_on_max_value κ with
    | empty => intro _ _; exact le_rfl
    | insert m T hmT hle ih =>
      intro hpS hqS
      have hmp : m ≠ p := fun h => hpS (by rw [h]; exact Finset.mem_insert_self _ _)
      have hmq : m ≠ q := fun h => hqS (by rw [h]; exact Finset.mem_insert_self _ _)
      have hpT : p ∉ T := fun h => hpS (Finset.mem_insert_of_mem h)
      have hqT : q ∉ T := fun h => hqS (Finset.mem_insert_of_mem h)
      set S' := insert p (insert q T) with hS'
      have hmS' : m ∉ S' := by
        simp only [S', Finset.mem_insert, not_or]; exact ⟨hmp, hmq, hmT⟩
      have hlt : ∀ k ∈ S', κ k < κ m := by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hκp m hmp
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hκq m hmp hmq
        · exact lt_of_le_of_ne (hle k hk) fun h => hmT (by rw [← hκ h]; exact hk)
      have hins : insert p (insert q (insert m T)) = insert m S' := by
        simp only [S']
        rw [Finset.insert_comm q m, Finset.insert_comm p m]
      let F1 : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun A =>
        prbSeq L β κ S' A * ∏ k ∈ S'ᶜ.erase m, P0 A k
      have hF1 : ∀ A C, F1 (Function.update A m C) = F1 A := by
        intro A C
        simp only [F1, prbSeq_update L β κ hmS']
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        simp only [P0, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have hV : ∀ (A : Fin v → Finset (Fin 6 → ℤ)) (C : Finset (Fin 6 → ℤ)),
          S'.biUnion (Function.update A m C) = S'.biUnion A := by
        intro A C
        refine Finset.biUnion_congr rfl fun k hk => ?_
        exact Function.update_of_ne (fun h => hmS' (by rw [← h]; exact hk)) _ _
      have key := prb_peel1 hβ m R F1 (fun A => S'.biUnion A) (hR m hmp hmq) hF1 hV
      refine le_trans (le_of_eq ?_) (key.trans (le_trans (le_of_eq ?_) (ih hpT hqT)))
      · refine tsum_congr fun A => ?_
        rw [hins, prbSeq_insert L β κ hmS' hlt, Finset.compl_insert]
        simp only [F1]
        ring
      · refine tsum_congr fun A => ?_
        simp only [F1]
        rw [← Finset.mul_prod_erase (S'ᶜ) (P0 A) (Finset.mem_compl.2 hmS')]
        simp only [P0]
        ring
  have hOi : insert p (insert q (O.erase p)) = insert q O := by
    ext k; simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨_, hk⟩)
      · exact Or.inr hpO
      · exact Or.inl rfl
      · exact Or.inr hk
    · rintro (rfl | hk)
      · exact Or.inr (Or.inl rfl)
      · by_cases hkp : k = p
        · exact Or.inl hkp
        · exact Or.inr (Or.inr ⟨hkp, hk⟩)
  calc _ = ∑' A, R A * (X A * ((∏ j ∈ E, Auxiliary93.shapeProb L β (U A) (A j)) *
          ∏ j ∈ E \ E, P0 A j)) :=
        tsum_congr fun A => by rw [← hstart A]
    _ ≤ ∑' A, R A * (X A * ∏ j ∈ E, P0 A j) := stepB E subset_rfl
    _ ≤ ∑' A, R A * (prbSeq L β κ (insert p (insert q (O.erase p))) A *
          ∏ k ∈ (insert p (insert q (O.erase p)))ᶜ, P0 A k) := by
        refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
        rw [hOi, ← hEc]
        exact mul_le_mul_left (hiO A) _
    _ ≤ _ := stepD (O.erase p) (Finset.notMem_erase p O) (by simp [hqO])

theorem prb_prod_ite_pow {ι : Type*} (t : Finset ι) (p : ι → Prop) [DecidablePred p]
    (c : ℝ≥0∞) : ∏ e ∈ t, (if p e then c else 1) = c ^ (t.filter p).card := by
  rw [← Finset.prod_filter, Finset.prod_const]

/-- The contact factor of a partially peeled tree: a contact inside `T` keeps its weight, a
contact whose far end is peeled leaves the volume of its near end. -/
noncomputable def prbRho {v s : ℕ} (L : ℕ) (κ : Fin v → ℕ) (u w : Fin s → Fin v)
    (T : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) (e : Fin s) : ℝ≥0∞ :=
  if prbFar κ u w e ∈ T then
    mergeRate L (A (prbFar κ u w e) : Set (Fin 6 → ℤ)) (A (prbNear κ u w e))
  else if prbNear κ u w e ∈ T then ((A (prbNear κ u w e)).card : ℝ≥0∞) else 1

/-- The position factor of the peeling: an independent full-space cluster off the pair. -/
noncomputable def prbPi {v : ℕ} (L : ℕ) (β : ℝ≥0) (p q : Fin v) (a : Fin v → ℕ)
    (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞) (A : Fin v → Finset (Fin 6 → ℤ)) (k : Fin v) :
    ℝ≥0∞ :=
  if k = p ∨ k = q then 1 else
    Auxiliary93.shapeProb L β ∅ (A k) * (((A k).card : ℝ≥0∞) ^ a k * h k (A k))

/-- The tuple weight of a partially peeled tree with remaining positions `T` and the pair
factor `Y`. -/
noncomputable def prbG {v s : ℕ} (L : ℕ) (β : ℝ≥0) (κ : Fin v → ℕ) (u w : Fin s → Fin v)
    (p q : Fin v) (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (Y : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (T : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  if (∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A p then
    (∏ e, prbRho L κ u w T A e) * Y (A p) (A q) * (∏ k ∈ T, prbPi L β p q a h A k) /
      ((A p).card : ℝ≥0∞)
  else 0

theorem prbR_def (L : ℕ) {v s : ℕ} (u w : Fin s → Fin v) (p q : Fin v) (a : Fin v → ℕ)
    (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (G : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Fin v → Finset (Fin 6 → ℤ)) : prbR L u w p q a h G A =
      if (0 : Fin 6 → ℤ) ∈ A p then
        (∏ e, mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e))) *
          (∏ k, ((A k).card : ℝ≥0∞) ^ a k * h k (A k)) * G (A p) (A q) / ((A p).card : ℝ≥0∞)
      else 0 := by
  unfold prbR; rfl

theorem prbRho_def {v s : ℕ} (L : ℕ) (κ : Fin v → ℕ) (u w : Fin s → Fin v)
    (T : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) (e : Fin s) :
    prbRho L κ u w T A e = if prbFar κ u w e ∈ T then
      mergeRate L (A (prbFar κ u w e) : Set (Fin 6 → ℤ)) (A (prbNear κ u w e))
    else if prbNear κ u w e ∈ T then ((A (prbNear κ u w e)).card : ℝ≥0∞) else 1 := by
  unfold prbRho; rfl

theorem prbPi_def {v : ℕ} (L : ℕ) (β : ℝ≥0) (p q : Fin v) (a : Fin v → ℕ)
    (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞) (A : Fin v → Finset (Fin 6 → ℤ)) (k : Fin v) :
    prbPi L β p q a h A k = if k = p ∨ k = q then 1 else
      Auxiliary93.shapeProb L β ∅ (A k) * (((A k).card : ℝ≥0∞) ^ a k * h k (A k)) := by
  unfold prbPi; rfl

theorem prbG_def {v s : ℕ} (L : ℕ) (β : ℝ≥0) (κ : Fin v → ℕ) (u w : Fin s → Fin v)
    (p q : Fin v) (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (Y : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (T : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) :
    prbG L β κ u w p q a h Y T A = if (∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A p then
      (∏ e, prbRho L κ u w T A e) * Y (A p) (A q) * (∏ k ∈ T, prbPi L β p q a h A k) /
        ((A p).card : ℝ≥0∞)
    else 0 := by
  unfold prbG; rfl

section Tree

variable {v s : ℕ} (κ : Fin v → ℕ) (u w : Fin s → Fin v)

/-- The leaf step of the peeling: the far end `ℓ` of largest key, a leaf of the remaining tree
off the pair, is summed out against its parent contact. -/
theorem prb_tree_step {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (p q : Fin v)
    (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (Y : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞) (T : Finset (Fin v))
    (hgood : ∀ e, prbFar κ u w e ∈ T → prbNear κ u w e ∈ T) (ℓ : Fin v) (hℓT : ℓ ∈ T)
    (hℓp : ℓ ≠ p) (hℓq : ℓ ≠ q) (hmax : ∀ k ∈ T, κ k ≤ κ ℓ) (eℓ : Fin s)
    (heℓ : prbFar κ u w eℓ = ℓ) (huniq : ∀ e, prbFar κ u w e = ℓ → e = eℓ)
    (hmono : ∀ C C', C ⊆ C' → h ℓ C ≤ h ℓ C')
    (hinv : ∀ (z : Fin 6 → ℤ) C, h ℓ (C.image (· + z)) = h ℓ C) :
    ∑' A, prbG L β κ u w p q a h Y T A ≤
      (∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
        (a ℓ + (Finset.univ.filter fun e => prbNear κ u w e = ℓ).card) * h ℓ B)
        (cluster ω 0) ∂percolationMeasure L β) *
      ∑' A, prbG L β κ u w p q a h Y (T.erase ℓ) A := by
  set nc := (Finset.univ.filter fun e => prbNear κ u w e = ℓ).card with hnc
  set M := ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^ (a ℓ + nc) * h ℓ B)
    (cluster ω 0) ∂percolationMeasure L β with hM
  set n := prbNear κ u w eℓ with hn
  have hnT : n ∈ T := hgood eℓ (heℓ ▸ hℓT)
  have hnℓ : n ≠ ℓ := heℓ ▸ prb_near_ne_far κ u w hκ hl eℓ
  have hℓ' : ℓ ∉ T.erase ℓ := Finset.notMem_erase ℓ T
  rw [← ENNReal.tsum_mul_left]
  apply prb_coord ℓ
  intro A
  have hR : ∑' C, M * prbG L β κ u w p q a h Y (T.erase ℓ) (Function.update A ℓ C) =
      M * prbG L β κ u w p q a h Y (T.erase ℓ) (Function.update A ℓ ∅) := by
    rw [ENNReal.tsum_mul_left]
    congr 1
    refine tsum_eq_single ∅ fun C hC => ?_
    rw [prbG, ite_eq_right]
    rintro ⟨h1, -⟩
    exact hC (by simpa using h1 ℓ hℓ')
  rw [hR]
  have hAp : ∀ C, Function.update A ℓ C p = A p := fun C => Function.update_of_ne hℓp.symm _ _
  have hAq : ∀ C, Function.update A ℓ C q = A q := fun C => Function.update_of_ne hℓq.symm _ _
  have hc1 : ∀ C, ((∀ k ∉ T, Function.update A ℓ C k = ∅) ∧
      (0 : Fin 6 → ℤ) ∈ Function.update A ℓ C p) ↔
      ((∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A p) := by
    intro C
    rw [hAp]
    refine and_congr_left fun _ => forall_congr' fun k => forall_congr' fun hk => ?_
    rw [Function.update_of_ne (fun h' => hk (by rw [h']; exact hℓT))]
  have hc2 : ((∀ k ∉ T.erase ℓ, Function.update A ℓ ∅ k = ∅) ∧
      (0 : Fin 6 → ℤ) ∈ Function.update A ℓ ∅ p) ↔
      ((∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A p) := by
    rw [hAp]
    refine and_congr_left fun _ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
    · have := h k (fun h' => hk (Finset.mem_of_mem_erase h'))
      rwa [Function.update_of_ne (fun h' => hk (by rw [h']; exact hℓT))] at this
    · by_cases hkℓ : k = ℓ
      · subst hkℓ; exact Function.update_self _ _ _
      · rw [Function.update_of_ne hkℓ]
        exact h k fun h' => hk (Finset.mem_erase.2 ⟨hkℓ, h'⟩)
  by_cases hX : (∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A p
  swap
  · have h0 : ∀ C, prbG L β κ u w p q a h Y T (Function.update A ℓ C) = 0 := fun C => by
      rw [prbG, ite_eq_right ((hc1 C).not.2 hX)]
    simp [h0]
  let π := prbPi L β p q a h
  let Q := ∏ e ∈ Finset.univ.erase eℓ, prbRho L κ u w (T.erase ℓ) (Function.update A ℓ ∅) e
  let Pr := ∏ k ∈ T.erase ℓ, π A k
  have hedge : ∀ C e, e ≠ eℓ → prbRho L κ u w T (Function.update A ℓ C) e =
      (if prbNear κ u w e = ℓ then (C.card : ℝ≥0∞) else 1) *
        prbRho L κ u w (T.erase ℓ) (Function.update A ℓ ∅) e := by
    intro C e he
    have hfar : prbFar κ u w e ≠ ℓ := fun h => he (huniq e h)
    by_cases hne : prbNear κ u w e = ℓ
    · have hf : prbFar κ u w e ∉ T := fun hf => by
        have h1 := hmax _ hf
        have h2 := prb_near_lt κ u w hκ hl e
        rw [hne] at h2
        omega
      have hf' : prbFar κ u w e ∉ T.erase ℓ := fun h => hf (Finset.mem_of_mem_erase h)
      simp only [prbRho, hf, hf', hne, hℓT, hℓ', ite_true, ite_false, Function.update_self,
        mul_one]
    · simp only [prbRho, hne, ite_false, one_mul, Finset.mem_erase, ne_eq, hfar,
        not_false_eq_true, true_and, Function.update_of_ne hfar, Function.update_of_ne hne]
  have hcard : ((Finset.univ.erase eℓ).filter fun e => prbNear κ u w e = ℓ).card = nc := by
    rw [hnc, Finset.filter_erase, Finset.erase_eq_of_notMem]
    simpa using hnℓ
  have hρ1 : ∀ C, ∏ e, prbRho L κ u w T (Function.update A ℓ C) e =
      mergeRate L (C : Set (Fin 6 → ℤ)) (A n) * ((C.card : ℝ≥0∞) ^ nc * Q) := by
    intro C
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ eℓ)]
    congr 1
    · simp only [prbRho, heℓ, hℓT, ite_true, Function.update_self, ← hn,
        Function.update_of_ne hnℓ]
    · rw [Finset.prod_congr rfl (fun e he => hedge C e (Finset.ne_of_mem_erase he)),
        Finset.prod_mul_distrib, prb_prod_ite_pow, hcard]
  have hρ2 : ∏ e, prbRho L κ u w (T.erase ℓ) (Function.update A ℓ ∅) e =
      ((A n).card : ℝ≥0∞) * Q := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ eℓ)]
    congr 1
    have hn' : n ∈ T.erase ℓ := Finset.mem_erase.2 ⟨hnℓ, hnT⟩
    simp only [prbRho, heℓ, hℓ', ite_false, ← hn, hn', ite_true, Function.update_of_ne hnℓ]
  have hπℓ : ∀ C, π (Function.update A ℓ C) ℓ =
      Auxiliary93.shapeProb L β ∅ C * ((C.card : ℝ≥0∞) ^ a ℓ * h ℓ C) := by
    intro C
    simp only [π, prbPi, hℓp, hℓq, or_self, ite_false, Function.update_self]
  have hπk : ∀ B k, k ≠ ℓ → π (Function.update A ℓ B) k = π A k := by
    intro B k hk
    simp only [π, prbPi, Function.update_of_ne hk]
  have hπ : ∀ C, ∏ k ∈ T, π (Function.update A ℓ C) k = π (Function.update A ℓ C) ℓ * Pr := by
    intro C
    rw [← Finset.mul_prod_erase _ _ hℓT]
    congr 1
    exact Finset.prod_congr rfl fun k hk => hπk C k (Finset.ne_of_mem_erase hk)
  have hπ' : ∏ k ∈ T.erase ℓ, π (Function.update A ℓ ∅) k = Pr :=
    Finset.prod_congr rfl fun k hk => hπk ∅ k (Finset.ne_of_mem_erase hk)
  have hT1 : ∀ C, prbG L β κ u w p q a h Y T (Function.update A ℓ C) =
      Auxiliary93.shapeProb L β ∅ C * (mergeRate L (C : Set (Fin 6 → ℤ)) (A n) *
        (C.card : ℝ≥0∞) ^ (a ℓ + nc) * h ℓ C) *
        (Q * Y (A p) (A q) * Pr / ((A p).card : ℝ≥0∞)) := by
    intro C
    rw [prbG, ite_eq_left ((hc1 C).2 hX), hρ1, hπ, hπℓ, hAp, hAq]
    simp only [div_eq_mul_inv, pow_add]
    ring
  have hT2 : prbG L β κ u w p q a h Y (T.erase ℓ) (Function.update A ℓ ∅) =
      ((A n).card : ℝ≥0∞) * (Q * Y (A p) (A q) * Pr / ((A p).card : ℝ≥0∞)) := by
    rw [prbG, ite_eq_left (hc2.2 hX), hρ2, hπ', hAp, hAq]
    simp only [div_eq_mul_inv]
    ring
  simp_rw [hT1]
  rw [hT2, ENNReal.tsum_mul_right]
  calc _ ≤ ((A n).card : ℝ≥0∞) * M * (Q * Y (A p) (A q) * Pr / ((A p).card : ℝ≥0∞)) :=
        mul_le_mul_left (prb_even_leaf hβ ∅ (A n) (a ℓ + nc) (h ℓ) hmono hinv) _
    _ = _ := by ring

/-- The base of the peeling: the retained pair. -/
theorem prb_tree_base {L : ℕ} {β : ℝ≥0} (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e)
    (p q : Fin v) (hpq : p ≠ q) (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (Y : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hfi : ∀ e, prbFar κ u w e ≠ p) (e0 : Fin s) (he0 : prbFar κ u w e0 = q)
    (hn0 : prbNear κ u w e0 = p) (huniq : ∀ e, prbFar κ u w e = q → e = e0)
    (hq1 : (Finset.univ.filter fun e => prbFar κ u w e = q).card = 1) :
    ∑' A, prbG L β κ u w p q a h Y {p, q} A =
      ∑' X : Finset (Fin 6 → ℤ), ∑' Z : Finset (Fin 6 → ℤ), (if (0 : Fin 6 → ℤ) ∈ X then
        mergeRate L (X : Set (Fin 6 → ℤ)) Z *
          ((X.card : ℝ≥0∞) ^ ((Finset.univ.filter fun e => u e = p ∨ w e = p).card - 1) *
           (Z.card : ℝ≥0∞) ^ ((Finset.univ.filter fun e => u e = q ∨ w e = q).card - 1)) *
          Y X Z / (X.card : ℝ≥0∞) else 0) := by
  let g : Finset (Fin 6 → ℤ) × Finset (Fin 6 → ℤ) → (Fin v → Finset (Fin 6 → ℤ)) :=
    fun XZ => Function.update (Function.update (fun _ => ∅) p XZ.1) q XZ.2
  have gp : ∀ XZ, g XZ p = XZ.1 := fun XZ => by
    simp only [g, Function.update_of_ne hpq, Function.update_self]
  have gq : ∀ XZ, g XZ q = XZ.2 := fun XZ => by simp only [g, Function.update_self]
  have go : ∀ XZ k, k ≠ p → k ≠ q → g XZ k = ∅ := fun XZ k hkp hkq => by
    simp only [g, Function.update_of_ne hkp, Function.update_of_ne hkq]
  have hg : Function.Injective g := fun XZ XZ' h => by
    have h1 := congrFun h p
    have h2 := congrFun h q
    rw [gp, gp] at h1
    rw [gq, gq] at h2
    exact Prod.ext h1 h2
  have hsupp : Function.support (prbG L β κ u w p q a h Y {p, q}) ⊆ Set.range g := by
    intro A hA
    have hc : (∀ k ∉ ({p, q} : Finset (Fin v)), A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A p := by
      by_contra hc
      exact hA (by simp only [prbG, hc, ite_false])
    refine ⟨(A p, A q), funext fun k => ?_⟩
    by_cases hkp : k = p
    · subst hkp; exact gp _
    by_cases hkq : k = q
    · subst hkq; exact gq _
    rw [go _ k hkp hkq, hc.1 k (by simp [hkp, hkq])]
  rw [← hg.tsum_eq hsupp]
  refine (tsum_prod (f := fun X Z => prbG L β κ u w p q a h Y {p, q} (g (X, Z)))).trans
    (tsum_congr fun X => tsum_congr fun Z => ?_)
  have hdp := prb_deg_split κ u w hκ hl p
  have hdq := prb_deg_split κ u w hκ hl q
  have hfp : (Finset.univ.filter fun e => prbFar κ u w e = p).card = 0 := by
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun e _ => hfi e
  have hcp : ((Finset.univ.erase e0).filter fun e => prbNear κ u w e = p).card =
      (Finset.univ.filter fun e => u e = p ∨ w e = p).card - 1 := by
    rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp [hn0]), hdp, hfp, add_zero]
  have hcq : ((Finset.univ.erase e0).filter fun e => prbNear κ u w e = q).card =
      (Finset.univ.filter fun e => u e = q ∨ w e = q).card - 1 := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hn0, hpq]), hdq, hq1]
    omega
  have hρ : ∏ e, prbRho L κ u w {p, q} (g (X, Z)) e =
      mergeRate L (Z : Set (Fin 6 → ℤ)) X *
        ((X.card : ℝ≥0∞) ^ ((Finset.univ.filter fun e => u e = p ∨ w e = p).card - 1) *
          (Z.card : ℝ≥0∞) ^ ((Finset.univ.filter fun e => u e = q ∨ w e = q).card - 1)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e0)]
    congr 1
    · simp only [prbRho, he0, hn0, Finset.mem_insert, Finset.mem_singleton, or_true, ite_true,
        gp, gq]
    · rw [← hcp, ← hcq, ← prb_prod_ite_pow, ← prb_prod_ite_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he => ?_
      have hne := Finset.ne_of_mem_erase he
      have hfq : prbFar κ u w e ≠ q := fun h => hne (huniq e h)
      have hfT : prbFar κ u w e ∉ ({p, q} : Finset (Fin v)) := by simp [hfi e, hfq]
      simp only [prbRho, hfT, ite_false, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : prbNear κ u w e = p
      · simp [h1, hpq, gp]
      · by_cases h2 : prbNear κ u w e = q
        · simp [h2, gq, hpq.symm]
        · simp [h1, h2]
  have hπ : ∏ k ∈ ({p, q} : Finset (Fin v)), prbPi L β p q a h (g (X, Z)) k = 1 :=
    Finset.prod_eq_one fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp [prbPi, hk]
  by_cases h0 : (0 : Fin 6 → ℤ) ∈ X
  · have hc : (∀ k ∉ ({p, q} : Finset (Fin v)), g (X, Z) k = ∅) ∧
        (0 : Fin 6 → ℤ) ∈ g (X, Z) p := by
      refine ⟨fun k hk => go _ k (by simp_all) (by simp_all), by rw [gp]; exact h0⟩
    rw [prbG, ite_eq_left hc, ite_eq_left h0, hρ, hπ, mul_one, gp, gq,
      Auxiliary45.mergeRate_symm L (Z : Set (Fin 6 → ℤ)) X]
  · have hc : ¬ ((∀ k ∉ ({p, q} : Finset (Fin v)), g (X, Z) k = ∅) ∧
        (0 : Fin 6 → ℤ) ∈ g (X, Z) p) := fun hc => h0 (by have := hc.2; rwa [gp] at this)
    rw [prbG, ite_eq_right hc, ite_eq_right h0]

/-- The leaf peeling of a tree of independent full-space clusters towards the retained pair
`p`, `q` (`p` the root of the key, `q` the second key): the tuple sum is at most the product of
the full-space moments `𝔼[|K|^(k_j - 1) h_j(K)]` off the pair times the pair sum. -/
theorem prb_tree {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (p q : Fin v) (hpq : p ≠ q)
    (hroot : ∀ k, k ≠ p → κ p < κ k) (hκq : ∀ k, k ≠ p → k ≠ q → κ q < κ k)
    (hpar : ∀ j, j ≠ p → ∃ e, (u e = j ∧ κ (w e) < κ j) ∨ (w e = j ∧ κ (u e) < κ j))
    (hv : v = s + 1) (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hmono : ∀ k, k ≠ p → k ≠ q → ∀ C C', C ⊆ C' → h k C ≤ h k C')
    (hinv : ∀ k, k ≠ p → k ≠ q → ∀ (z : Fin 6 → ℤ) C, h k (C.image (· + z)) = h k C)
    (Y : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' A, prbG L β κ u w p q a h Y Finset.univ A ≤
      (∏ k ∈ Finset.univ \ {p, q}, ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
        ((Finset.univ.filter fun e => u e = k ∨ w e = k).card + a k - 1) * h k B)
        (cluster ω 0) ∂percolationMeasure L β) *
      ∑' X : Finset (Fin 6 → ℤ), ∑' Z : Finset (Fin 6 → ℤ), (if (0 : Fin 6 → ℤ) ∈ X then
        mergeRate L (X : Set (Fin 6 → ℤ)) Z *
          ((X.card : ℝ≥0∞) ^ ((Finset.univ.filter fun e => u e = p ∨ w e = p).card - 1) *
           (Z.card : ℝ≥0∞) ^ ((Finset.univ.filter fun e => u e = q ∨ w e = q).card - 1)) *
          Y X Z / (X.card : ℝ≥0∞) else 0) := by
  obtain ⟨hfi, hone⟩ := prb_parent κ u w hκ hl p hroot hpar hv
  obtain ⟨e0, heq0⟩ := Finset.card_eq_one.1 (hone q hpq.symm)
  have he0 : prbFar κ u w e0 = q := by
    have := Finset.mem_singleton_self e0
    rw [← heq0, Finset.mem_filter] at this
    exact this.2
  have huniq0 : ∀ e, prbFar κ u w e = q → e = e0 := fun e he => by
    have : e ∈ Finset.univ.filter fun e => prbFar κ u w e = q :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
    rwa [heq0, Finset.mem_singleton] at this
  have hn0 : prbNear κ u w e0 = p := by
    by_contra hne
    have h1 := prb_near_lt κ u w hκ hl e0
    have h2 := prb_near_ne_far κ u w hκ hl e0
    rw [he0] at h1 h2
    have := hκq _ hne h2
    omega
  set Mk : Fin v → ℝ≥0∞ := fun k => ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
    (a k + (Finset.univ.filter fun e => prbNear κ u w e = k).card) * h k B)
    (cluster ω 0) ∂percolationMeasure L β with hMk
  have hpq' : ({p, q} : Finset (Fin v)) = insert p {q} := rfl
  have claim : ∀ N : ℕ, ∀ T : Finset (Fin v), T.card ≤ N → p ∈ T → q ∈ T →
      (∀ e, prbFar κ u w e ∈ T → prbNear κ u w e ∈ T) →
      ∑' A, prbG L β κ u w p q a h Y T A ≤
        (∏ k ∈ T \ {p, q}, Mk k) * ∑' A, prbG L β κ u w p q a h Y {p, q} A := by
    intro N
    induction N with
    | zero =>
      intro T hT hpT _ _
      exact absurd (Finset.card_pos.2 ⟨p, hpT⟩) (by omega)
    | succ N ih =>
      intro T hT hpT hqT hgood
      by_cases hTi : T ⊆ {p, q}
      · have hT2 : T = {p, q} := Finset.Subset.antisymm hTi (by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hpT
          · exact hqT)
        subst hT2
        rw [Finset.sdiff_self, Finset.prod_empty, one_mul]
      obtain ⟨k0, hk0T, hk0⟩ := Finset.not_subset.1 hTi
      have hk0p : k0 ≠ p := fun h => hk0 (by simp [h])
      have hk0q : k0 ≠ q := fun h => hk0 (by simp [h])
      obtain ⟨ℓ, hℓT, hmax⟩ := Finset.exists_max_image T κ ⟨p, hpT⟩
      have hℓp : ℓ ≠ p := by
        rintro rfl
        have := hmax k0 hk0T
        have := hroot k0 hk0p
        omega
      have hℓq : ℓ ≠ q := by
        rintro rfl
        have := hmax k0 hk0T
        have := hκq k0 hk0p hk0q
        omega
      obtain ⟨eℓ, heq⟩ := Finset.card_eq_one.1 (hone ℓ hℓp)
      have heℓ : prbFar κ u w eℓ = ℓ := by
        have := Finset.mem_singleton_self eℓ
        rw [← heq, Finset.mem_filter] at this
        exact this.2
      have huniq : ∀ e, prbFar κ u w e = ℓ → e = eℓ := fun e he => by
        have : e ∈ Finset.univ.filter fun e => prbFar κ u w e = ℓ :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
        rwa [heq, Finset.mem_singleton] at this
      have hstep := prb_tree_step κ u w hβ hκ hl p q a h Y T hgood ℓ hℓT hℓp hℓq hmax eℓ heℓ
        huniq (hmono ℓ hℓp hℓq) (hinv ℓ hℓp hℓq)
      have hgood' : ∀ e, prbFar κ u w e ∈ T.erase ℓ → prbNear κ u w e ∈ T.erase ℓ := by
        intro e he
        refine Finset.mem_erase.2 ⟨fun hne => ?_, hgood e (Finset.mem_of_mem_erase he)⟩
        have h1 := hmax _ (Finset.mem_of_mem_erase he)
        have h2 := prb_near_lt κ u w hκ hl e
        rw [hne] at h2
        omega
      have hih := ih (T.erase ℓ) (by rw [Finset.card_erase_of_mem hℓT]; omega)
        (Finset.mem_erase.2 ⟨hℓp.symm, hpT⟩) (Finset.mem_erase.2 ⟨hℓq.symm, hqT⟩) hgood'
      have hℓS : ℓ ∈ T \ {p, q} := by simp [hℓT, hℓp, hℓq]
      rw [← Finset.mul_prod_erase _ _ hℓS, ← Finset.erase_sdiff_comm, mul_assoc]
      exact hstep.trans (mul_le_mul_right hih _)
  refine (claim v Finset.univ (by simp) (Finset.mem_univ p) (Finset.mem_univ q)
    (fun _ _ => Finset.mem_univ _)).trans (le_of_eq ?_)
  rw [prb_tree_base κ u w hκ hl p q hpq a h Y hfi e0 he0 hn0 huniq0 (hone q hpq.symm)]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkp : k ≠ p := fun h => by simp [h] at hk
  have hsplit := prb_deg_split κ u w hκ hl k
  rw [hone k hkp] at hsplit
  rw [hMk]
  simp only [hsplit]
  congr 1
  funext ω
  congr 1
  funext B
  congr 2
  omega

end Tree

end Auxiliary2232
end Z6
