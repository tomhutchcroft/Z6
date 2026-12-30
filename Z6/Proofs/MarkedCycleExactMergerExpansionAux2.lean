module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.MarkedCycleExactMergerExpansionAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-! # Exact merger expansion of marked cycles -/
public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary1102
private theorem mark_product {r d : ℕ} (x : Fin r → ℝ≥0∞) (m : Fin d → Fin r) :
    ∏ j, x j ^ markVector (List.ofFn m) j = ∏ v, x (m v) := by
  classical
  simp only [markVector, List.count_ofFn, ← Finset.prod_const]
  exact Finset.prod_fiberwise' Finset.univ m x

@[expose] noncomputable def finiteTuples {X : Type*} (r : ℕ) (P : Finset X) :
    Finset (Fin r → X) := (Fintype.piFinset fun _ => P).filter Function.Injective

theorem mem_finiteTuples {X : Type*} {P : Finset X} {r : ℕ} {A : Fin r → X} :
    A ∈ finiteTuples r P ↔ (∀ j, A j ∈ P) ∧ Function.Injective A := by
  simp only [finiteTuples, Finset.mem_filter, Fintype.mem_piFinset]

private theorem sum_insert_block {X R : Type*} [DecidableEq X] [AddCommMonoid R]
    {r : ℕ} {P : Finset X} {x : X} (hx : x ∉ P) (g : (Fin (r + 1) → X) → R) :
    ∑ A ∈ finiteTuples (r + 1) (insert x P), g A =
      (∑ A ∈ finiteTuples (r + 1) P, g A) +
      ∑ j, ∑ A ∈ finiteTuples r P, g (Fin.insertNth j x A) := by
  classical
  let S := (finiteTuples (r + 1) (insert x P)).filter fun A => ∀ j, A j ≠ x
  let T := (finiteTuples (r + 1) (insert x P)).filter fun A => ∃ j, A j = x
  have hS : S = finiteTuples (r + 1) P := by
    ext A
    simp only [S, Finset.mem_filter, mem_finiteTuples, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h, hi⟩, hne⟩
      exact ⟨fun j => (h j).resolve_left (hne j), hi⟩
    · rintro ⟨h, hi⟩
      exact ⟨⟨fun j => Or.inr (h j), hi⟩, fun j hne => hx (hne ▸ h j)⟩
  have hT : (∑ A ∈ T, g A) = ∑ j, ∑ A ∈ finiteTuples r P, g (Fin.insertNth j x A) := by
    rw [Finset.sum_sigma' (Finset.univ : Finset (Fin (r + 1))) (fun _ => finiteTuples r P)
      (fun j A => g (Fin.insertNth j x A))]
    symm
    refine Finset.sum_bij (fun q _ => Fin.insertNth q.1 x q.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨j, A⟩ h
      have ⟨hA, hi⟩ := mem_finiteTuples.mp (Finset.mem_sigma.mp h).2
      apply Finset.mem_filter.mpr
      refine ⟨mem_finiteTuples.mpr ⟨fun i => ?_, ?_⟩, ⟨j, Fin.insertNth_apply_same _ _ _⟩⟩
      · refine Fin.succAboveCases j ?_ (fun i => ?_) i
        · simp
        · simpa using Finset.mem_insert_of_mem (hA i)
      · intro u v
        refine Fin.succAboveCases j ?_ (fun u' => ?_) u <;>
          refine Fin.succAboveCases j ?_ (fun v' => ?_) v <;> intro H
        · rfl
        · exact False.elim (hx ((by simpa using H : x = A v') ▸ hA v'))
        · exact False.elim (hx ((by simpa using H : A u' = x) ▸ hA u'))
        · exact congrArg j.succAbove (hi (by simpa using H))
    · rintro ⟨j, A⟩ hA ⟨l, B⟩ hB he
      have hj : j = l := by
        by_contra hne
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
        have hm := (mem_finiteTuples.mp (Finset.mem_sigma.mp hB).2).1 i
        have he' := congrFun he j
        rw [Fin.insertNth_apply_same, ← hi, Fin.insertNth_apply_succAbove] at he'
        exact hx (he'.symm ▸ hm)
      subst l
      congr 1
      funext i
      simpa using congrFun he (j.succAbove i)
    · intro A hA
      obtain ⟨hm, ⟨j, hj⟩⟩ := Finset.mem_filter.mp hA
      obtain ⟨hp, hi⟩ := mem_finiteTuples.mp hm
      refine ⟨⟨j, A ∘ j.succAbove⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j,
        mem_finiteTuples.mpr ⟨fun i => ?_, hi.comp j.succAbove_right_injective⟩⟩, ?_⟩
      · exact (Finset.mem_insert.mp (hp _)).resolve_left fun he =>
          j.succAbove_ne i (hi (he.trans hj.symm))
      · funext i
        refine Fin.succAboveCases j ?_ (fun i => ?_) i
        · simpa using hj.symm
        · simp
  have he : (∑ A ∈ finiteTuples (r + 1) (insert x P), g A) =
      (∑ A ∈ S, g A) + ∑ A ∈ T, g A := by
    rw [show T = (finiteTuples (r + 1) (insert x P)).filter (fun A => ¬ ∀ j, A j ≠ x) by
      ext A; simp [T]]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [he, hS, hT]

private theorem pair_increment {r : ℕ} {P : Finset (Finset Site)} {U V : Finset Site}
    (hU : U ∉ P) (hV : V ∉ P) (hUV : U ≠ V) (hM : U ∪ V ∉ P)
    (g : (Fin (r + 2) → Finset Site) → ℝ) :
    (∑ A ∈ finiteTuples (r + 2) (insert (U ∪ V) P), g A) -
        (∑ A ∈ finiteTuples (r + 2) (insert U (insert V P)), g A) =
      (∑ j : Fin (r + 2), ∑ A ∈ finiteTuples (r + 1) P,
        (g (j.insertNth (U ∪ V) A) - g (j.insertNth U A) - g (j.insertNth V A))) -
        ∑ j : Fin (r + 2), ∑ k : Fin (r + 1), ∑ A ∈ finiteTuples r P, g (j.insertNth U (k.insertNth V A)) := by
  classical
  rw [sum_insert_block hM, sum_insert_block (by simp [hU, hUV]), sum_insert_block hV]
  simp_rw [sum_insert_block hV (fun A => g (Fin.insertNth _ U A)),
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem rotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  let _ := i.neZero
  have hi := i.isLt
  rw [finRotate_apply, Fin.add_def, Fin.val_one']
  by_cases hn : n = 1
  · subst n
    simp
  · have hn₁ : 1 < n := by omega
    rw [Nat.mod_eq_of_lt hn₁]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · change (i.val + 1) % n = 0
      rw [show i.val + 1 = n by omega, Nat.mod_self]

private theorem insertSlot_val {r : ℕ} (j k : Fin r) :
    (j.succ.succAbove k).val = if k.val ≤ j.val then k.val else k.val + 1 := by
  unfold Fin.succAbove
  split_ifs with hpos hle hle
  · rfl
  · exact False.elim (hle (by exact Nat.le_of_lt_succ hpos))
  · exact False.elim (hpos (Nat.lt_succ_of_le hle))
  · rfl

private theorem insertSlot_rotate {r : ℕ} (j k : Fin r) :
    finRotate (r + 1) (j.succ.succAbove k) =
      if k = j then j.succ else j.succ.succAbove (finRotate r k) := by
  have hk := k.isLt
  have hj := j.isLt
  apply Fin.ext
  by_cases he : k = j
  · subst k
    simp
  · rw [ite_eq_right he, rotate_val, insertSlot_val, insertSlot_val, rotate_val]
    simp only [Fin.ne_iff_vne] at he
    split_ifs <;> omega

private theorem rotate_inserted {r : ℕ} (j : Fin r) :
    finRotate (r + 1) j.succ = j.succ.succAbove (finRotate r j) := by
  have hj := j.isLt
  apply Fin.ext
  rw [rotate_val, insertSlot_val, rotate_val]
  simp only [Fin.val_succ]
  split_ifs <;> omega

private theorem insertSlot_mark {r d : ℕ} (j : Fin r) (m : Fin d → Fin r)
    (S : Finset (Fin d)) (v : Fin d) :
    (if m v = j ∧ v ∈ S then j.succ else j.succ.succAbove (m v)) =
      if m v < j then (m v).castSucc else if j < m v then (m v).succ
        else if v ∈ S then j.succ else j.castSucc := by
  apply Fin.ext
  by_cases h : m v = j
  · by_cases hv : v ∈ S <;> simp [h, hv]
  · rw [ite_eq_right (fun h' => h h'.1), insertSlot_val]
    by_cases hvj : m v < j
    · rw [ite_eq_left hvj, ite_eq_left (show (m v).val ≤ j.val from hvj.le)]
      rfl
    · have hjv : j < m v := lt_of_le_of_ne (le_of_not_gt hvj) (Ne.symm h)
      rw [ite_eq_right hvj, ite_eq_left hjv,
        ite_eq_right (not_le_of_gt (show j.val < (m v).val from hjv))]
      rfl

private theorem rootedProduct_insert (L : ℕ) (x : Site) {r : ℕ} [NeZero r] (j : Fin r)
    (A : Fin r → Finset Site) (B : Finset Site) :
    rootedProduct L x (j.succ.insertNth B A) =
      (∏ k ∈ Finset.univ.erase j, mergeRate L (A k)
        (rootedTarget x (finRotate r k) (A (finRotate r k)))) *
      mergeRate L (A j) B *
        mergeRate L B (rootedTarget x (finRotate r j) (A (finRotate r j))) := by
  classical
  have hσ (k : Fin r) : j.succ.succAbove k = 0 ↔ k = 0 := by
    have h₀ := Fin.succAbove_ne_zero_zero (by simp : j.succ ≠ 0)
    rw [← h₀, Fin.succAbove_right_inj]
  let C : Fin (r + 1) → Finset Site := j.succ.insertNth B A
  have h₁ (k : Fin r) (hk : k ≠ j) :
      mergeRate L (C (j.succ.succAbove k))
        (rootedTarget x (finRotate (r + 1) (j.succ.succAbove k))
          (C (finRotate (r + 1) (j.succ.succAbove k)))) =
      mergeRate L (A k) (rootedTarget x (finRotate r k) (A (finRotate r k))) := by
    rw [insertSlot_rotate, ite_eq_right hk]
    simp only [C, Fin.insertNth_apply_succAbove, rootedTarget, hσ]
  unfold rootedProduct
  change (∏ k, mergeRate L (C k) (rootedTarget x (finRotate (r + 1) k) (C (finRotate (r + 1) k)))) = _
  rw [Fin.prod_univ_succAbove _ j.succ, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hprod := Finset.prod_congr (rfl : Finset.univ.erase j = _) (fun k hk => h₁ k (Finset.ne_of_mem_erase hk))
  rw [hprod]
  simp only [insertSlot_rotate j j, ite_true, rotate_inserted, C, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, rootedTarget, hσ, Fin.succ_ne_zero, ite_false]
  ac_rfl

private theorem mergeRate_union_left (L : ℕ) {A B C : Finset Site} (h : Disjoint A B) :
    mergeRate L (A ∪ B : Finset Site) C = mergeRate L A C + mergeRate L B C := by
  simp only [mergeRate_finsets, attachWeight, Finset.sum_union h,
    ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _)
      (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _), Finset.sum_add_distrib]

private theorem mergeRate_union_right (L : ℕ) {A B C : Finset Site} (h : Disjoint B C) :
    mergeRate L A (B ∪ C : Finset Site) = mergeRate L A B + mergeRate L A C := by
  simp only [mergeRate_finsets, Finset.sum_union h]

private theorem rootedTarget_union {r : ℕ} [NeZero r] (x : Site) (j : Fin r)
    (A B : Finset Site) :
    rootedTarget x j (A ∪ B) = rootedTarget x j A ∪ rootedTarget x j B := by
  unfold rootedTarget
  split_ifs <;> simp [Finset.union_inter_distrib_right]

private theorem rootedProduct_update {r : ℕ} [NeZero r] (L : ℕ) (x : Site)
    (A : Fin r → Finset Site) (j : Fin r) (B : Finset Site) (h : finRotate r j ≠ j) :
    rootedProduct L x (Function.update A j B) =
      (∏ i ∈ (Finset.univ.erase j).erase ((finRotate r).symm j),
        mergeRate L (A i) (rootedTarget x (finRotate r i) (A (finRotate r i)))) *
      mergeRate L (A ((finRotate r).symm j)) (rootedTarget x j B) *
      mergeRate L B (rootedTarget x (finRotate r j) (A (finRotate r j))) := by
  classical
  let p := (finRotate r).symm j
  have hp : p ≠ j := fun he => h ((finRotate r).eq_symm_apply.mp he.symm)
  unfold rootedProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)]
  have H (i : Fin r) (hi : i ∈ (Finset.univ.erase j).erase p) :
      mergeRate L (Function.update A j B i)
        (rootedTarget x (finRotate r i) (Function.update A j B (finRotate r i))) =
        mergeRate L (A i) (rootedTarget x (finRotate r i) (A (finRotate r i))) := by
    have hi₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hi₂ : finRotate r i ≠ j := fun hn =>
      (Finset.ne_of_mem_erase hi) ((finRotate r).eq_symm_apply.mpr hn)
    rw [Function.update_of_ne hi₁, Function.update_of_ne hi₂]
  rw [Finset.prod_congr rfl H]
  simp only [show finRotate r p = j by simp [p], Function.update_self, Function.update_of_ne h,
    Function.update_of_ne hp]
  rfl

theorem mark_attachment_increment (u v : ℝ) {k : ℕ} (hk : k ≤ 2) :
    (u + v) ^ k - u ^ k = (k : ℝ) * u ^ (k - 1) * v + if k = 2 then v ^ 2 else 0 := by
  interval_cases k
  · norm_num
  · norm_num
  · norm_num
    ring

private theorem label_split_sum {R ι : Type*} [CommSemiring R] [DecidableEq ι] (F : Finset ι) (u v : R) :
    (∑ S ∈ F.powerset, ∏ i ∈ F, if i ∈ S then v else u) = (u + v) ^ F.card := by
  classical
  rw [← Finset.prod_const (s := F) (u + v), add_comm u v, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hsub := Finset.mem_powerset.mp hS
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hsub h, h⟩⟩
  · congr 1
    ext i
    simp

private theorem sum_split_score (L : ℕ) {r d : ℕ} [NeZero r]
    (j : Fin r) (m : Fin d → Fin r) (A : Fin r → Finset Site) (B : Finset Site) :
    (∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
      cycleScore L (markVector (List.ofFn fun v =>
        if m v < j then (m v).castSucc
        else if j < m v then (m v).succ
        else if v ∈ S then j.succ else j.castSucc)) (j.succ.insertNth B A)) =
      rootedProduct L 0 (j.succ.insertNth B A) *
        (((A j).card : ℝ≥0∞) + B.card) ^ (markVector (List.ofFn m) j) *
          ∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ≥0∞) := by
  classical
  let F := Finset.univ.filter fun v => m v = j
  let R := ∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ≥0∞)
  let C : Fin (r + 1) → Finset Site := j.succ.insertNth B A
  have hp (S : Finset (Fin d)) :
      (∏ v, ((C (if m v = j ∧ v ∈ S then j.succ else j.succ.succAbove (m v))).card : ℝ≥0∞)) =
        (∏ v ∈ F, if v ∈ S then (B.card : ℝ≥0∞) else (A j).card) * R := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => m v = j)]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hm := (Finset.mem_filter.mp hv).2
      by_cases h : v ∈ S
      · simp only [hm, h, and_self, ite_true, C, Fin.insertNth_apply_same]
      · rw [ite_eq_right (fun e => h e.2), ite_eq_right h, hm]
        simp only [C, Fin.insertNth_apply_succAbove]
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hm := (Finset.mem_filter.mp hv).2
      simp [C, hm]
  simp_rw [cycleScore, mark_product, ← insertSlot_mark]
  change (∑ S ∈ F.powerset, rootedProduct L 0 C *
    ∏ v, ((C (if m v = j ∧ v ∈ S then j.succ else j.succ.succAbove (m v))).card : ℝ≥0∞)) =
      rootedProduct L 0 C * _ * R
  rw [← Finset.mul_sum]
  simp_rw [hp]
  rw [← Finset.sum_mul]
  have hl := label_split_sum F ((A j).card : ℝ≥0∞) (B.card : ℝ≥0∞)
  rw [hl, mul_assoc]
  simp [F, markVector]

private noncomputable def unaffectedContacts (L : ℕ) {r : ℕ} [NeZero r]
    (A : Fin r → Finset Site) (j : Fin r) : ℝ≥0∞ :=
  ∏ i ∈ (Finset.univ.erase j).erase ((finRotate r).symm j),
    mergeRate L (A i) (rootedTarget 0 (finRotate r i) (A (finRotate r i)))

private theorem rootedProduct_cross {r : ℕ} [NeZero r] (L : ℕ)
    (A : Fin r → Finset Site) (j : Fin r) (U B : Finset Site) (h : finRotate r j ≠ j) :
    rootedProduct L 0 (j.succ.insertNth B (Function.update A j U)) =
      unaffectedContacts L A j *
        mergeRate L (A ((finRotate r).symm j)) (rootedTarget 0 j U) *
        mergeRate L U B * mergeRate L B (rootedTarget 0 (finRotate r j) (A (finRotate r j))) := by
  classical
  let p := (finRotate r).symm j
  have hp : p ≠ j := fun he => h ((finRotate r).eq_symm_apply.mp he.symm)
  rw [rootedProduct_insert, ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)]
  have H (i : Fin r) (hi : i ∈ (Finset.univ.erase j).erase p) :
      mergeRate L (Function.update A j U i)
        (rootedTarget 0 (finRotate r i) (Function.update A j U (finRotate r i))) =
        mergeRate L (A i) (rootedTarget 0 (finRotate r i) (A (finRotate r i))) := by
    have hi₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hi₂ : finRotate r i ≠ j := fun hn =>
      (Finset.ne_of_mem_erase hi) ((finRotate r).eq_symm_apply.mpr hn)
    rw [Function.update_of_ne hi₁, Function.update_of_ne hi₂]
  rw [Finset.prod_congr rfl H]
  simp only [show finRotate r p = j by simp [p], Function.update_self, Function.update_of_ne h,
    Function.update_of_ne hp, unaffectedContacts, p]

private theorem markedScore_update {r d : ℕ} [NeZero r] (L : ℕ)
    (m : Fin d → Fin r) (A : Fin r → Finset Site) (j : Fin r) (U : Finset Site)
    (h : finRotate r j ≠ j) :
    cycleScore L (markVector (List.ofFn m)) (Function.update A j U) =
      unaffectedContacts L A j *
        mergeRate L (A ((finRotate r).symm j)) (rootedTarget 0 j U) *
        mergeRate L U (rootedTarget 0 (finRotate r j) (A (finRotate r j))) *
        (U.card : ℝ≥0∞) ^ markVector (List.ofFn m) j *
        (∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ≥0∞)) := by
  classical
  rw [cycleScore, mark_product, rootedProduct_update L 0 A j U h,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => m v = j)]
  have hf : (∏ v ∈ Finset.univ.filter (fun v => m v = j),
      ((Function.update A j U (m v)).card : ℝ≥0∞)) =
      (U.card : ℝ≥0∞) ^ markVector (List.ofFn m) j := by
    rw [show markVector (List.ofFn m) j =
      (Finset.univ.filter fun v => m v = j).card by simp [markVector], ← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2, Function.update_self]
  have hf' : (∏ v ∈ Finset.univ.filter (fun v => m v ≠ j),
      ((Function.update A j U (m v)).card : ℝ≥0∞)) =
      ∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ≥0∞) :=
    Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.mem_filter.mp hv).2]
  rw [hf, hf', unaffectedContacts]
  ac_rfl

private theorem mergeRate_real_add_left {L : ℕ} (hL : 1 ≤ L) {A B C : Finset Site}
    (h : Disjoint A B) :
    (mergeRate L (A ∪ B : Finset Site) C).toReal =
      (mergeRate L A C).toReal + (mergeRate L B C).toReal := by
  rw [mergeRate_union_left L h, ENNReal.toReal_add
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C))
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL B C))]

private theorem mergeRate_real_add_right {L : ℕ} (hL : 1 ≤ L) {A B C : Finset Site}
    (h : Disjoint B C) :
    (mergeRate L A (B ∪ C : Finset Site)).toReal =
      (mergeRate L A B).toReal + (mergeRate L A C).toReal := by
  rw [mergeRate_union_right L h, ENNReal.toReal_add
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A B))
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C))]

private noncomputable def splitScore (L : ℕ) {r d : ℕ} [NeZero r] (j : Fin r)
    (m : Fin d → Fin r) (A : Fin r → Finset Site) (B : Finset Site) : ℝ≥0∞ :=
  ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
    cycleScore L (markVector (List.ofFn fun v =>
      if m v < j then (m v).castSucc
      else if j < m v then (m v).succ
      else if v ∈ S then j.succ else j.castSucc)) (j.succ.insertNth B A)

private theorem one_slot_expansion {r d : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L)
    (m : Fin d → Fin r) (A : Fin r → Finset Site) (j : Fin r) (U V : Finset Site)
    (h : finRotate r j ≠ j) (hUV : Disjoint U V) :
    let k := markVector (List.ofFn m) j
    let old (X : Finset Site) := Function.update A j X
    let f (X : Finset Site) := (cycleScore L (markVector (List.ofFn m)) (old X)).toReal
    let growth (X Y : Finset Site) := (rootedProduct L 0 (old X)).toReal *
      (∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ)) *
      ((((X.card : ℝ) + Y.card) ^ k) - (X.card : ℝ) ^ k)
    (mergeRate L U V).toReal * (f (U ∪ V) - f U - f V) =
      (splitScore L j m (old U) V).toReal + (splitScore L j m (old V) U).toReal +
      (mergeRate L U V).toReal * (growth U V + growth V U) := by
  classical
  dsimp only
  have hrest (X : Finset Site) :
      (∏ v ∈ Finset.univ.filter (fun v => m v ≠ j),
        ((Function.update A j X (m v)).card : ℝ≥0∞)) =
        ∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ≥0∞) :=
    Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.mem_filter.mp hv).2]
  have hsub (X : Finset Site) : rootedTarget 0 j X ⊆ X := by
    unfold rootedTarget
    split_ifs
    · exact Finset.inter_subset_left
    · exact Finset.Subset.refl _
  simp only [splitScore, sum_split_score, rootedProduct_cross L A j _ _ h, hrest,
    markedScore_update L m A j _ h, rootedProduct_update L 0 A j _ h,
    unaffectedContacts, Function.update_self, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_prod]
  rw [rootedTarget_union, mergeRate_real_add_right hL (hUV.mono (hsub U) (hsub V)),
    mergeRate_real_add_left hL hUV, Finset.card_union_of_disjoint hUV, Nat.cast_add]
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _),
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)]
  rw [Auxiliary45.mergeRate_symm L (V : Set Site) (U : Set Site)]
  simp only [ENNReal.toReal_natCast]
  ring

private theorem sum_tuple_pivot {X R : Type*} [DecidableEq X] [AddCommMonoid R]
    {r : ℕ} (P : Finset X) (j : Fin (r + 1)) (g : (Fin (r + 1) → X) → R) :
    ∑ A ∈ finiteTuples (r + 1) P, g A =
      ∑ u ∈ P, ∑ A ∈ finiteTuples r (P.erase u), g (j.insertNth u A) := by
  classical
  rw [Finset.sum_sigma' P (fun u => finiteTuples r (P.erase u)) (fun u A => g (j.insertNth u A))]
  symm
  refine Finset.sum_bij (fun q _ => j.insertNth q.1 q.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u,A⟩ h
    obtain ⟨hu, hA⟩ := Finset.mem_sigma.mp h
    obtain ⟨hm, hi⟩ := mem_finiteTuples.mp hA
    refine mem_finiteTuples.mpr ⟨fun i => ?_, ?_⟩
    · refine Fin.succAboveCases j ?_ (fun i => ?_) i
      · simpa using hu
      · simpa using (Finset.mem_erase.mp (hm i)).2
    · intro v w
      refine Fin.succAboveCases j ?_ (fun v' => ?_) v <;>
        refine Fin.succAboveCases j ?_ (fun w' => ?_) w <;> intro H
      · rfl
      · exact False.elim ((Finset.ne_of_mem_erase (hm w')) (by simpa using H.symm))
      · exact False.elim ((Finset.ne_of_mem_erase (hm v')) (by simpa using H))
      · exact congrArg j.succAbove (hi (by simpa using H))
  · rintro ⟨u,A⟩ _ ⟨v,B⟩ _ he
    have huv : u = v := by simpa using congrFun he j
    subst v
    congr 1
    funext i
    simpa using congrFun he (j.succAbove i)
  · intro A hA
    obtain ⟨hm, hi⟩ := mem_finiteTuples.mp hA
    refine ⟨⟨A j, A ∘ j.succAbove⟩, Finset.mem_sigma.mpr ⟨hm j,
      mem_finiteTuples.mpr ⟨fun i => Finset.mem_erase.mpr
        ⟨fun he => j.succAbove_ne i (hi he), hm _⟩, hi.comp j.succAbove_right_injective⟩⟩, ?_⟩
    funext i
    refine Fin.succAboveCases j ?_ (fun i => ?_) i <;> simp

private theorem sum_offDiag_rows {X R : Type*} [DecidableEq X] [AddCommMonoid R]
    (P : Finset X) (f : X → X → R) :
    ∑ p ∈ P.offDiag, f p.1 p.2 = ∑ x ∈ P, ∑ y ∈ P.erase x, f x y := by
  classical
  have hP : P.offDiag = (P.product P).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp [Finset.mem_offDiag, and_assoc]
  rw [hP, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ y ∈ P, if x ≠ y then f x y else 0) = _
  rw [← Finset.sum_filter, show P.filter (fun y => x ≠ y) = P.erase x by ext y; simp [ne_comm, and_comm]]

private theorem sum_offDiag_flip {X R : Type*} [DecidableEq X] [AddCommMonoid R]
    (P : Finset X) (f : X → X → R) :
    ∑ p ∈ P.offDiag, f p.1 p.2 = ∑ p ∈ P.offDiag, f p.2 p.1 := by
  classical
  refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    ?_ ?_ (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun _ _ => rfl)
  all_goals
    rintro ⟨x,y⟩ h
    simpa only [Finset.mem_offDiag, Prod.swap_prod_mk] using
      (show y ∈ P ∧ x ∈ P ∧ y ≠ x from
        ⟨(Finset.mem_offDiag.mp h).2.1, (Finset.mem_offDiag.mp h).1,
          Ne.symm (Finset.mem_offDiag.mp h).2.2⟩)

private theorem finiteTuples_erase {X : Type*} [DecidableEq X] {r : ℕ} (P : Finset X) (u : X) :
    finiteTuples r (P.erase u) =
      (finiteTuples r P).filter (fun A => ∀ j, A j ≠ u) := by
  classical
  ext A
  simp only [Finset.mem_filter, mem_finiteTuples, Finset.mem_erase, forall_and]
  tauto

theorem sum_exterior_reindex {X R : Type*} [DecidableEq X] [AddCommMonoid R] {r : ℕ}
    (P : Finset X) (f : (Fin r → X) → X → R) :
    (∑ V ∈ P, ∑ A ∈ finiteTuples r (P.erase V), f A V) =
      ∑ A ∈ finiteTuples r P, ∑ V ∈ P.filter (fun V => ∀ j, A j ≠ V), f A V := by
  classical
  simp_rw [finiteTuples_erase, Finset.sum_filter]
  exact Finset.sum_comm

theorem sum_cross_reindex {X R : Type*} [DecidableEq X] [AddCommMonoid R] {r : ℕ}
    (P : Finset X) (j : Fin (r + 1)) (f : (Fin (r + 1) → X) → R) :
    (∑ A ∈ finiteTuples r P, ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), f (j.insertNth V A)) =
      ∑ C ∈ finiteTuples (r + 1) P, f C := by
  rw [← sum_exterior_reindex P, ← sum_tuple_pivot]

private theorem sum_growth_reindex {X R : Type*} [DecidableEq X] [AddCommMonoid R] {r : ℕ}
    (P : Finset X) (f : Fin (r + 1) → (Fin (r + 1) → X) → X → R) :
    (∑ p ∈ P.offDiag, ∑ j, ∑ A ∈ finiteTuples r ((P.erase p.1).erase p.2), f j (j.insertNth p.1 A) p.2) =
      ∑ j, ∑ A ∈ finiteTuples (r + 1) P, ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), f j A V := by
  classical
  rw [sum_offDiag_flip P (fun U V => ∑ j, ∑ A ∈ finiteTuples r ((P.erase U).erase V),
      f j (j.insertNth U A) V),
    sum_offDiag_rows P (fun V U => ∑ j, ∑ A ∈ finiteTuples r ((P.erase U).erase V),
      f j (j.insertNth U A) V)]
  have hswap (V : X) :
      (∑ U ∈ P.erase V, ∑ j, ∑ A ∈ finiteTuples r ((P.erase U).erase V), f j (j.insertNth U A) V) =
      ∑ j, ∑ U ∈ P.erase V, ∑ A ∈ finiteTuples r ((P.erase U).erase V), f j (j.insertNth U A) V :=
    Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_exterior_reindex]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [sum_tuple_pivot (P.erase V) j]
  exact Finset.sum_congr rfl fun U _ => by rw [Finset.erase_right_comm]

private theorem sum_chord_reindex {X R : Type*} [DecidableEq X] [AddCommMonoid R] {r : ℕ}
    (P : Finset X) (f : (Fin (r + 2) → X) → Fin (r + 2) → Fin (r + 2) → R) :
    (∑ p ∈ P.offDiag, ∑ j, ∑ k : Fin (r + 1), ∑ A ∈ finiteTuples r ((P.erase p.1).erase p.2),
      f (j.insertNth p.1 (k.insertNth p.2 A)) j (j.succAbove k)) =
      ∑ A ∈ finiteTuples (r + 2) P, ∑ j, ∑ k : Fin (r + 1), f A j (j.succAbove k) := by
  classical
  rw [sum_offDiag_rows P (fun U V => ∑ j, ∑ k : Fin (r + 1),
    ∑ A ∈ finiteTuples r ((P.erase U).erase V), f (j.insertNth U (k.insertNth V A)) j (j.succAbove k))]
  have hswap (U : X) :
      (∑ V ∈ P.erase U, ∑ j, ∑ k : Fin (r + 1), ∑ A ∈ finiteTuples r ((P.erase U).erase V),
        f (j.insertNth U (k.insertNth V A)) j (j.succAbove k)) =
      ∑ j, ∑ k : Fin (r + 1), ∑ V ∈ P.erase U, ∑ A ∈ finiteTuples r ((P.erase U).erase V),
        f (j.insertNth U (k.insertNth V A)) j (j.succAbove k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hinner (U : X) (j : Fin (r + 2)) (k : Fin (r + 1)) :=
    (sum_tuple_pivot (P.erase U) k (fun B => f (j.insertNth U B) j (j.succAbove k))).symm
  simp_rw [hswap, hinner]
  rw [Finset.sum_comm (s := P), Finset.sum_comm (s := finiteTuples (r + 2) P)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, sum_tuple_pivot P j, Finset.sum_comm (t := P)]
  refine Finset.sum_congr rfl fun U _ => ?_
  exact Finset.sum_comm

private theorem sum_succAbove {r : ℕ} {R : Type*} [AddCommMonoid R]
    (j : Fin (r + 1)) (f : Fin (r + 1) → R) :
    ∑ k, f (j.succAbove k) = ∑ k ∈ Finset.univ.erase j, f k := by
  exact Finset.sum_bij (fun k _ => j.succAbove k)
    (fun k _ => Finset.mem_erase.mpr ⟨j.succAbove_ne k, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => j.succAbove_right_injective h)
    (fun _ hk => let ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hk)
      ⟨k, Finset.mem_univ _, hk⟩)
    (fun _ _ => rfl)

private theorem half_sum_chords {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f i j = f j i) :
    (1 / 2 : ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  classical
  have he (i : Fin n) : (∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    rw [show Finset.univ.erase i = Finset.univ.filter (· ≠ i) by ext j; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', h.not_gt]
    · simp [h]
    · simp [h, h.ne, h.not_gt]
  have hre : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      if_congr Iff.rfl (hs j i) rfl
  simp_rw [he, Finset.sum_add_distrib, hre]
  ring

@[expose] noncomputable def growthScore (L : ℕ) {r d : ℕ} [NeZero r] (m : Fin d → Fin r)
    (j : Fin r) (A : Fin r → Finset Site) (B : Finset Site) : ℝ :=
  let k := markVector (List.ofFn m) j
  (mergeRate L (A j) B).toReal * (rootedProduct L 0 A).toReal *
    (∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ)) *
    ((((A j).card : ℝ) + B.card) ^ k - ((A j).card : ℝ) ^ k)

private theorem pair_cycle_expansion {L r d : ℕ} (hL : 1 ≤ L) (m : Fin d → Fin (r + 2))
    {P : Finset (Finset Site)} {U V : Finset Site} (hU : U ∉ P) (hV : V ∉ P)
    (hUV : U ≠ V) (hd : Disjoint U V) (hM : U ∪ V ∉ P) :
    let g (A : Fin (r + 2) → Finset Site) := (cycleScore L (markVector (List.ofFn m)) A).toReal
    let h (j : Fin (r + 2)) (A : Fin (r + 1) → Finset Site) (X Y : Finset Site) :=
      (splitScore L j m (j.insertNth X A) Y).toReal + growthScore L m j (j.insertNth X A) Y
    (mergeRate L U V).toReal * ((∑ A ∈ finiteTuples (r + 2) (insert (U ∪ V) P), g A) -
      (∑ A ∈ finiteTuples (r + 2) (insert U (insert V P)), g A)) =
      ∑ j, ∑ A ∈ finiteTuples (r + 1) P, (h j A U V + h j A V U) -
        ∑ j : Fin (r + 2), ∑ k : Fin (r + 1), ∑ A ∈ finiteTuples r P,
          (mergeRate L U V).toReal * g (j.insertNth U (k.insertNth V A)) := by
  classical
  intro g h
  rw [pair_increment hU hV hUV hM]
  simp only [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ => ?_
  have hf : finRotate (r + 2) j ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    have hj := j.isLt
    rw [rotate_val] at hv
    split_ifs at hv <;> omega
  have he := one_slot_expansion hL m (j.insertNth U A) j U V hf hd
  have hp : (∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), (Finset.card (Fin.insertNth (α := fun _ => Finset Site) j V A (m v)) : ℝ)) =
      ∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), (Finset.card (Fin.insertNth (α := fun _ => Finset Site) j U A (m v)) : ℝ) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [← Fin.update_insertNth (α := fun _ => Finset Site) j U V A, Function.update_of_ne (Finset.mem_filter.mp hv).2]
  simp only [Fin.update_insertNth, h, g, growthScore, Fin.insertNth_apply_same, hp] at he ⊢
  rw [Auxiliary45.mergeRate_symm L (V : Set Site) (U : Set Site)]
  linarith

/-- The finite partition calculation, including both split orientations and one loss per chord. -/
theorem finite_partition_expansion {L r d : ℕ} (hL : 1 ≤ L) (m : Fin d → Fin (r + 2))
    (P : Finset (Finset Site))
    (hP : ∀ U ∈ P, ∀ V ∈ P, U ≠ V → Disjoint U V) (hn : ∀ U ∈ P, U.Nonempty) :
    let w (U V : Finset Site) := (mergeRate L U V).toReal
    let g (A : Fin (r + 2) → Finset Site) := (cycleScore L (markVector (List.ofFn m)) A).toReal
    let f (Q : Finset (Finset Site)) := ∑ A ∈ finiteTuples (r + 2) Q, g A
    (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
      (f (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) - f P)) =
      (∑ j : Fin (r + 2), ∑ A ∈ finiteTuples (r + 3) P,
        (∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
          cycleScore L (markVector (List.ofFn fun v =>
            if m v < j then (m v).castSucc
            else if j < m v then (m v).succ
            else if v ∈ S then j.succ else j.castSucc)) A).toReal) +
      (∑ j, ∑ A ∈ finiteTuples (r + 2) P,
        ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), growthScore L m j A V) -
      (∑ A ∈ finiteTuples (r + 2) P, g A * ∑ j, ∑ k, if j < k then w (A j) (A k) else 0) := by
  classical
  intro w g f
  let Q (U V : Finset Site) := (P.erase U).erase V
  let G (j : Fin (r + 2)) (A : Fin (r + 2) → Finset Site) (V : Finset Site) :=
    (splitScore L j m A V).toReal + growthScore L m j A V
  let H (U V : Finset Site) := ∑ j, ∑ A ∈ finiteTuples (r + 1) (Q U V), G j (j.insertNth U A) V
  let D (U V : Finset Site) := ∑ j : Fin (r + 2), ∑ k : Fin (r + 1),
    ∑ A ∈ finiteTuples r (Q U V), w U V * g (j.insertNth U (k.insertNth V A))
  have hgen (p : Finset Site × Finset Site) (hp : p ∈ P.offDiag) :
      w p.1 p.2 * (f (insert (p.1 ∪ p.2) (Q p.1 p.2)) - f P) =
        H p.1 p.2 + H p.2 p.1 - D p.1 p.2 := by
    obtain ⟨hU, hV, hUV⟩ := Finset.mem_offDiag.mp hp
    have hpart : insert p.1 (insert p.2 (Q p.1 p.2)) = P := by
      dsimp only [Q]
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hUV.symm, hV⟩), Finset.insert_erase hU]
    have hM : p.1 ∪ p.2 ∉ Q p.1 p.2 := by
      intro hu
      have hn' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
      have hd := hP p.1 hU (p.1 ∪ p.2)
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)) hn'.symm
      obtain ⟨x, hx⟩ := hn p.1 hU
      exact Finset.disjoint_left.mp hd hx (Finset.mem_union_left _ hx)
    have hinc := pair_cycle_expansion hL m (P := Q p.1 p.2) (by simp [Q])
      (by simp [Q]) hUV (hP p.1 hU p.2 hV hUV) hM
    rw [hpart] at hinc
    have hQ : Q p.2 p.1 = Q p.1 p.2 := Finset.erase_right_comm
    simpa only [w, f, g, H, D, G, hQ, Finset.sum_add_distrib] using hinc
  have hD : (∑ p ∈ P.offDiag, D p.1 p.2) =
      ∑ A ∈ finiteTuples (r + 2) P, ∑ j, ∑ k : Fin (r + 1), w (A j) (A (j.succAbove k)) * g A := by
    unfold D Q
    have h := sum_chord_reindex (r := r) P (fun A j l => w (A j) (A l) * g A)
    simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using h
  have hchord : (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, D p.1 p.2) =
      ∑ A ∈ finiteTuples (r + 2) P, g A * ∑ j, ∑ k, if j < k then w (A j) (A k) else 0 := by
    rw [hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    have he (j : Fin (r + 2)) :
        (∑ k : Fin (r + 1), w (A j) (A (j.succAbove k)) * g A) =
          (∑ l ∈ Finset.univ.erase j, w (A j) (A l)) * g A := by
      rw [← Finset.sum_mul, sum_succAbove j (fun l => w (A j) (A l))]
    simp_rw [he, ← Finset.sum_mul]
    rw [← mul_assoc, half_sum_chords _ (fun i j => congrArg ENNReal.toReal (Auxiliary45.mergeRate_symm L _ _))]
    ring
  have hH : (∑ p ∈ P.offDiag, H p.1 p.2) =
      ∑ j, ∑ A ∈ finiteTuples (r + 2) P, ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), G j A V :=
    sum_growth_reindex P G
  have hsplit (j : Fin (r + 2)) : (∑ A ∈ finiteTuples (r + 2) P,
      ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), (splitScore L j m A V).toReal) =
      ∑ C ∈ finiteTuples (r + 3) P,
        (∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
          cycleScore L (markVector (List.ofFn fun v =>
            if m v < j then (m v).castSucc
            else if j < m v then (m v).succ
            else if v ∈ S then j.succ else j.castSucc)) C).toReal :=
    sum_cross_reindex (r := r + 2) P j.succ (fun C =>
      (∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        cycleScore L (markVector (List.ofFn fun v =>
          if m v < j then (m v).castSucc
          else if j < m v then (m v).succ
          else if v ∈ S then j.succ else j.castSucc)) C).toReal)
  change (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
    (f (insert (p.1 ∪ p.2) (Q p.1 p.2)) - f P)) = _
  rw [Finset.sum_congr rfl hgen, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← sum_offDiag_flip P H, mul_sub, hchord]
  rw [show (1 / 2 : ℝ) * ((∑ p ∈ P.offDiag, H p.1 p.2) + ∑ p ∈ P.offDiag, H p.1 p.2) =
    ∑ p ∈ P.offDiag, H p.1 p.2 by ring, hH]
  simp only [G, Finset.sum_add_distrib, hsplit]

theorem contact_near {L : ℕ} {A B : Finset Site} (h : mergeRate L A B ≠ 0) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ i, |y i - x i| ≤ (L : ℤ) := by
  classical
  by_contra hc
  push Not at hc
  apply h
  rw [mergeRate_finsets]
  refine Finset.sum_eq_zero fun y hy => ?_
  suffices attachWeight L A y = 0 by simp [this]
  unfold attachWeight
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨i, hi⟩ := hc x hx y hy
  rw [interaction_eq_ite, ite_eq_right]
  exact fun H => (not_le_of_gt hi) (H.2 i)

theorem rootedProduct_connected {L r : ℕ} [NeZero r]
    (A : Fin r → Finset Site) (h : rootedProduct L 0 A ≠ 0) : connectedTuple L A := by
  classical
  refine ⟨not_not.mp (fun h0 => h (rootedProduct_eq_zero L 0 A h0)), ?_⟩
  intro j hj
  let i := (finRotate r).symm j
  have hcontact : mergeRate L (A i) (A j) ≠ 0 := by
    intro hn
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [rootedTarget, i, hj] using hn)
  exact ⟨i, (finRotate_symm_lt_iff_ne_zero j).mpr hj, contact_near hcontact⟩

theorem cycleScore_bound {L r : ℕ} [NeZero r] (hL : 1 ≤ L)
    (a : Fin r → ℕ) (A : Fin r → Finset Site) (M : ℕ) (hM : ∀ j, (A j).card ≤ M) :
    cycleScore L a A ≤ (M : ℝ≥0∞) ^ (r + ∑ j, a j) := by
  rw [cycleScore, pow_add, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j _
  · exact rootedProduct_bound hL A M hM
  · exact_mod_cast hM j

theorem cycleSum_eq_rooted {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (r : ℕ) [NeZero r] (a : Fin r → ℕ) :
    cycleSum L β r a = ∫⁻ ω, tupleSum (fun A => rootedProduct L 0 A *
      ∏ j, ((A j).card : ℝ≥0∞) ^ a j) ω ∂percolationMeasure L β := by
  classical
  rw [cycleSum_eq_tuples hβ]
  let b (x : Site) (A : Fin r → Finset Site) :=
    rootedProduct L x A * ∏ j, ((A j).card : ℝ≥0∞) ^ a j
  have hs (A : Fin r → Finset Site) :
      ∑ x ∈ A 0, b x A = cycleWeight L (fun j => (A j : Set Site)) *
        ∏ j, ((A j).card : ℝ≥0∞) ^ a j := by
    dsimp only [b]
    rw [← Finset.sum_mul, sum_rootedProduct]
  have hroot := reroot_tupleSum L β b (fun x A h => by simp [b, rootedProduct_eq_zero L x A h])
    (fun z x A => by
      simp only [b, rootedProduct_translate]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by simp [translateTuple, Equiv.arrowCongr_apply])
  simp_rw [hs] at hroot
  exact hroot

end Z6.Auxiliary1102
