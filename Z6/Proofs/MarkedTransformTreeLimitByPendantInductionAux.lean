/-
Parts of this file are adapted, with changes, from:
* lean/Z6/ISE/TreeIntegral.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Sec10
public import Z6.Proofs.InternalTreeEdgesEquivPartitionSubtrees
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZero

/-! # Marked transform tree limit by pendant induction -/

@[expose] public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Classical Nat ComplexConjugate

namespace Z6.Auxiliary1353

abbrev Freq := EuclideanSpace ℝ (Fin 6)

private theorem tree_mem {n : ℕ} (T : ↥(trivalentTrees n)) :
    T.1 ∈ ShapeCount.hierSet (univ : Finset (Fin (n + 1))) := by
  rw [← binaryHierarchies_eq_hierSet]
  exact T.2

abbrev internalEdges {n : ℕ} (T : ↥(trivalentTrees n)) :=
  T.1.attach.filter fun A => 2 ≤ A.1.card ∧ A.1 ≠ univ

private abbrev singletonEdges (n : ℕ) : Finset (Finset (Fin (n + 1))) :=
  univ.image fun i => {i}

private theorem univ_not_singletonEdges {n : ℕ} (hn : 1 ≤ n) :
    (univ : Finset (Fin (n + 1))) ∉ singletonEdges n := by
  simp only [singletonEdges, mem_image, mem_univ, true_and]
  rintro ⟨i, hi⟩
  have := congrArg Finset.card hi
  simp only [card_singleton, card_univ, Fintype.card_fin] at this
  omega

private theorem pendant_filter {n : ℕ} (T : ↥(trivalentTrees n)) :
    (T.1.filter fun A => ¬ (2 ≤ A.card ∧ A ≠ univ)) = insert univ (singletonEdges n) := by
  have hT := (ShapeCount.mem_hierSet.1 (tree_mem T)).1
  ext A
  simp only [singletonEdges, mem_filter, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hm, h⟩
    by_cases hA : A = univ
    · exact Or.inl hA
    · have hpos := card_pos.2 (hT.ne A hm)
      have hl : ¬ 2 ≤ A.card := fun hle => h ⟨hle, hA⟩
      have : A.card = 1 := by omega
      obtain ⟨i, rfl⟩ := card_eq_one.1 this
      exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨hT.top, by simp⟩
    · exact ⟨hT.single i (mem_univ _), by simp⟩

private theorem internalEdges_card {n : ℕ} (hn : 1 ≤ n) (T : ↥(trivalentTrees n)) :
    (internalEdges T).card = n - 1 := by
  have hc := (ShapeCount.mem_hierSet.1 (tree_mem T)).2
  rw [card_univ, Fintype.card_fin] at hc
  have hs : (insert univ (singletonEdges n)).card = n + 2 := by
    rw [card_insert_of_notMem (univ_not_singletonEdges hn), singletonEdges,
      card_image_of_injective, card_univ, Fintype.card_fin]
    exact fun i j h => singleton_injective h
  have hf := card_filter_add_card_filter_not (s := T.1) (fun A => 2 ≤ A.card ∧ A ≠ univ)
  rw [pendant_filter T, hs] at hf
  have he : (internalEdges T).map ⟨Subtype.val, Subtype.val_injective⟩ =
      T.1.filter (fun A => 2 ≤ A.card ∧ A ≠ univ) := by
    ext A
    simp only [internalEdges, Finset.mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨B, hB, e⟩ => ⟨e ▸ B.2, e ▸ hB⟩,
      fun ⟨hm, hA⟩ => ⟨⟨A, hm⟩, hA, rfl⟩⟩
  rw [← he, card_map] at hf
  omega

private noncomputable def edgeAt {ι : Type*} (a : ι → ℝ) (i : ι) (r : ℝ) : ℝ :=
  (1 + r * a i)⁻¹

private theorem edgeAt_pos {ι : Type*} {a : ι → ℝ} {i : ι} {r : ℝ}
    (ha : 0 ≤ a i) (hr : 0 ≤ r) : 0 < edgeAt a i r := by
  unfold edgeAt
  positivity

private theorem edgeAt_deriv {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (edgeAt a i) (-(a i) * edgeAt a i r ^ 2) r := by
  have hpos : 0 < 1 + r * a i := by have := ha i; positivity
  have h : HasDerivAt (fun x : ℝ => 1 + x * a i) (a i) r := by
    simpa using ((hasDerivAt_id r).mul_const (a i)).const_add 1
  rw [show edgeAt a i = fun x => (1 + x * a i)⁻¹ from rfl]
  convert h.inv hpos.ne' using 1
  dsimp only
  rw [inv_pow, div_eq_mul_inv]

private theorem edge_primitive_deriv {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (j : ℕ) (hm : s.card = j + 1) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun x => x ^ (j + 1) * ∏ i ∈ s, edgeAt a i x)
      (r ^ j * (∏ i ∈ s, edgeAt a i r) * ∑ i ∈ s, edgeAt a i r) r := by
  have hprod := HasDerivAt.fun_finsetProd (u := s) (x := r)
    (f := fun i => edgeAt a i) (f' := fun i => -(a i) * edgeAt a i r ^ 2)
    (fun i _ => edgeAt_deriv a ha i hr)
  convert ((hasDerivAt_pow (j + 1) r)).mul hprod using 1
  have hψ (i : ι) : 0 < edgeAt a i r := edgeAt_pos (ha i) hr
  have hrel (i : ι) : edgeAt a i r = 1 - r * (a i * edgeAt a i r) := by
    have hpos : 0 < 1 + r * a i := by have := ha i; positivity
    simp only [edgeAt]
    field_simp
    ring
  have hcard : (s.card : ℝ) = j + 1 := by exact_mod_cast hm
  have hP (i : ι) (hi : i ∈ s) :
      ∏ k ∈ s.erase i, edgeAt a k r = (∏ k ∈ s, edgeAt a k r) / edgeAt a i r := by
    rw [eq_div_iff (hψ i).ne', Finset.prod_erase_mul _ _ hi]
  have hsum : ∑ i ∈ s, (∏ k ∈ s.erase i, edgeAt a k r) * (-(a i) * edgeAt a i r ^ 2) =
      -(∏ k ∈ s, edgeAt a k r) * ∑ i ∈ s, a i * edgeAt a i r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hP i hi]
    field_simp [(hψ i).ne']
  have hs : ∑ i ∈ s, edgeAt a i r = ((j : ℝ) + 1) - r * ∑ i ∈ s, a i * edgeAt a i r := by
    rw [Finset.mul_sum, ← hcard]
    calc
      _ = ∑ i ∈ s, (1 - r * (a i * edgeAt a i r)) := Finset.sum_congr rfl fun i _ => hrel i
      _ = _ := by simp
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  rw [hsum, hs, pow_succ]
  push_cast
  ring

private theorem edgeAt_eq (v : Freq) {r : ℝ} (hr : 0 ≤ r) :
    profilePsi (Real.sqrt r • v) = (1 + r * (‖v‖ ^ 2 / 12))⁻¹ := by
  rw [profilePsi, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hr,
    one_div, mul_div_assoc]

theorem tree_calculus (n : ℕ) (hn : 2 ≤ n) (w : Fin (n + 2) → Freq)
    (T : ↥(trivalentTrees n)) :
    let E := internalEdges T
    let m := n - 1
    let p := fun (r : ℝ) (A : ↥T.1) =>
      profilePsi (Real.sqrt r • trivalentEdgeFrequency w T A)
    let f := fun (r : ℝ) => r ^ (m - 1) * (∏ A ∈ E, p r A) * (∑ A ∈ E, p r A)
    E.card = m ∧
    (∀ r > (0 : ℝ), HasDerivAt (fun r => r ^ m * ∏ A ∈ E, p r A) (f r) r) ∧
    IntervalIntegrable f volume 0 1 ∧ (∫ r in (0 : ℝ)..1, f r) = ∏ A ∈ E, p 1 A := by
  let E := internalEdges T
  let j := n - 2
  let a := fun A : ↥T.1 => ‖trivalentEdgeFrequency w T A‖ ^ 2 / 12
  have hn' : n - 1 = j + 1 := by dsimp [j]; omega
  have hcard : E.card = n - 1 := internalEdges_card (by omega) T
  have ha (i : ↥T.1) : 0 ≤ a i := by dsimp [a]; positivity
  have hcont : ∀ i, ContinuousOn (edgeAt a i) (Set.uIcc 0 1) := by
    intro i
    refine (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).inv₀ fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have := hx.1
    exact (show 0 < 1 + x * a i by positivity).ne'
  have hint : IntervalIntegrable
      (fun r => r ^ j * (∏ i ∈ E, edgeAt a i r) * ∑ i ∈ E, edgeAt a i r) volume 0 1 :=
    (((continuousOn_id.pow j).mul (continuousOn_finsetProd _ fun i _ => hcont i)).mul
      (continuousOn_finsetSum _ fun i _ => hcont i)).intervalIntegrable
  have hd (r : ℝ) := @edge_primitive_deriv _ E a ha j (hcard.trans hn') r
  have hc : ∀ x ≥ (0 : ℝ), ∀ i : ↥T.1,
      profilePsi (Real.sqrt x • trivalentEdgeFrequency w T i) = edgeAt a i x :=
    fun x hx i => edgeAt_eq _ hx
  dsimp only
  rw [hn']
  simp only [Nat.add_sub_cancel]
  refine ⟨hcard.trans hn', ?_, ?_, ?_⟩
  · intro r hr
    simp only [hc r hr.le]
    refine (hd r hr.le).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with x hx
    simp only [hc x hx.le, E]
  · apply hint.congr
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    simp only [hc x hx.1.le, E]
  · calc
      _ = ∫ r in (0 : ℝ)..1, r ^ j * (∏ i ∈ E, edgeAt a i r) *
          ∑ i ∈ E, edgeAt a i r := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le zero_le_one] at hx
        simp only [hc x hx.1, E]
      _ = ∏ i ∈ E, edgeAt a i 1 := by
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hd x (by rw [Set.uIcc_of_le zero_le_one] at hx; exact hx.1)) hint
      _ = _ := by simp only [hc 1 zero_le_one, E]

noncomputable def treeSum {n : ℕ} (w : Fin (n + 2) → Freq) : ℝ :=
  ∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1, profilePsi (trivalentEdgeFrequency w T A)

noncomputable def treeInterior {n : ℕ} (w : Fin (n + 2) → Freq) (r : ℝ) : ℝ :=
  ∑ T : ↥(trivalentTrees n), ∏ A ∈ internalEdges T,
    profilePsi (Real.sqrt r • trivalentEdgeFrequency w T A)

noncomputable def treeForcing {n : ℕ} (w : Fin (n + 2) → Freq) (r : ℝ) : ℝ :=
  ∑ T : ↥(trivalentTrees n),
    (∏ A ∈ internalEdges T, profilePsi (Real.sqrt r • trivalentEdgeFrequency w T A)) *
    ∑ A ∈ internalEdges T, profilePsi (Real.sqrt r • trivalentEdgeFrequency w T A)

theorem profile_range (v : Freq) : 0 < profilePsi v ∧ profilePsi v ≤ 1 := by
  unfold profilePsi
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [sq_nonneg ‖v‖])⟩

theorem interior_bounds {n : ℕ} (w : Fin (n + 2) → Freq) (r : ℝ) :
    0 ≤ treeInterior w r ∧ treeInterior w r ≤ (trivalentTrees n).card := by
  unfold treeInterior
  refine ⟨sum_nonneg (fun T _ => prod_nonneg fun A _ => (profile_range _).1.le), ?_⟩
  calc
    _ ≤ ∑ _T : ↥(trivalentTrees n), (1 : ℝ) :=
      sum_le_sum fun T _ => prod_le_one₀ (fun A _ => (profile_range _).1.le)
        fun A _ => (profile_range _).2
    _ = _ := by simp

theorem forcing_bounds {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 2) → Freq) (r : ℝ) :
    0 ≤ treeForcing w r ∧ treeForcing w r ≤ ((n : ℝ) - 1) * (trivalentTrees n).card := by
  unfold treeForcing
  refine ⟨sum_nonneg (fun T _ => mul_nonneg
    (prod_nonneg fun A _ => (profile_range _).1.le)
    (sum_nonneg fun A _ => (profile_range _).1.le)), ?_⟩
  calc
    _ ≤ ∑ _T : ↥(trivalentTrees n), ((n : ℝ) - 1) := by
      refine sum_le_sum fun T _ => ?_
      have h := sum_nonneg (s := internalEdges T) (fun A _ =>
        (profile_range (Real.sqrt r • trivalentEdgeFrequency w T A)).1.le)
      refine (mul_le_of_le_one_left h (prod_le_one₀ (fun A _ => (profile_range _).1.le)
        (fun A _ => (profile_range _).2))).trans ?_
      calc
        _ ≤ ∑ _A ∈ internalEdges T, (1 : ℝ) := sum_le_sum fun A _ => (profile_range _).2
        _ = _ := by simp [internalEdges_card hn, Nat.cast_sub hn]
    _ = _ := by simp [sub_mul, mul_comm]

theorem interior_deriv {n : ℕ} (hn : 2 ≤ n) (w : Fin (n + 2) → Freq)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (treeInterior w)
      ((treeForcing w r - ((n : ℝ) - 1) * treeInterior w r) / r) r := by
  let m := n - 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have sums := HasDerivAt.fun_sum (u := (univ : Finset ↥(trivalentTrees n)))
    (fun T _ => (tree_calculus n hn w T).2.1 r hr)
  simp only [mul_assoc, ← Finset.mul_sum] at sums
  change HasDerivAt (fun x => x ^ m * treeInterior w x)
    (r ^ (m - 1) * treeForcing w r) r at sums
  have hd := sums.div (hasDerivAt_pow m r) (pow_ne_zero _ hr.ne')
  have heq : (fun x => x ^ m * treeInterior w x / x ^ m) =ᶠ[𝓝 r] treeInterior w := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hx.ne')
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hpow : r ^ m = r ^ (m - 1) * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hm' : (m : ℝ) = (n : ℝ) - 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← hm', hpow]
  field_simp [hr.ne']

private theorem prod_pendant {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 2) → Freq)
    (hw : ∑ i, w i = 0) (T : ↥(trivalentTrees n)) :
    (∏ A : ↥T.1, profilePsi (trivalentEdgeFrequency w T A)) =
      (∏ i, profilePsi (w i)) * ∏ A ∈ internalEdges T,
        profilePsi (trivalentEdgeFrequency w T A) := by
  let g : Finset (Fin (n + 1)) → ℝ := fun A => profilePsi (∑ i ∈ A, w i.succ)
  have hroot : g univ = profilePsi (w 0) := by
    rw [Fin.sum_univ_succ] at hw
    have := eq_neg_of_add_eq_zero_right hw
    simp [g, this, profilePsi]
  change (∏ A : ↥T.1, g A) = _ * ∏ A ∈ internalEdges T, g A
  rw [prod_coe_sort, ← prod_filter_mul_prod_filter_not T.1 (fun A => 2 ≤ A.card ∧ A ≠ univ),
    pendant_filter T, prod_insert (univ_not_singletonEdges hn), hroot, Fin.prod_univ_succ]
  have hB : ∏ A ∈ singletonEdges n, g A = ∏ i : Fin (n + 1), profilePsi (w i.succ) := by
    rw [singletonEdges, prod_image (fun _ _ _ _ h => singleton_injective h)]
    simp [g]
  rw [hB, mul_comm]
  congr 1
  rw [internalEdges, prod_filter, ← prod_attach T.1, prod_filter]

theorem treeSum_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 2) → Freq) (hw : ∑ i, w i = 0) :
    treeSum w = (∏ i, profilePsi (w i)) * treeInterior w 1 := by
  unfold treeSum treeInterior
  rw [mul_sum]
  exact sum_congr rfl fun T _ => by simpa using prod_pendant hn w hw T

theorem treeSum_one (w : Fin 3 → Freq) (hw : ∑ i, w i = 0) :
    treeSum (n := 1) w = ∏ i, profilePsi (w i) := by
  rw [treeSum_eq (n := 1) le_rfl w hw]
  have he (T : ↥(trivalentTrees 1)) : internalEdges T = ∅ :=
    card_eq_zero.1 (internalEdges_card le_rfl T)
  have hc : (trivalentTrees 1).card = 1 := by
    rw [trivalentTrees, card_binaryHierarchies (by decide)]
    decide
  simp [treeInterior, he, hc]

private noncomputable def hierSum {ι : Type*} [DecidableEq ι]
    (w : ι → Freq) (S : Finset ι) : ℝ :=
  ∑ T ∈ ShapeCount.hierSet S, ∏ A ∈ T, profilePsi (∑ i ∈ A, w i)

private theorem hierSet_card_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {S : Finset ι} {U : Finset κ} (hS : S.Nonempty) (h : S.card = U.card) :
    (ShapeCount.hierSet S).card = (ShapeCount.hierSet U).card := by
  have hp : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hS.card_pos).symm
  exact (ShapeCount.card_hierSet _ hp).trans (ShapeCount.card_hierSet _ (h ▸ hp)).symm

private theorem hierSum_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) (w : κ → Freq) (S : Finset ι) (hS : S.Nonempty) :
    hierSum w (S.map e) = hierSum (w ∘ e) S := by
  let g := (Finset.mapEmbedding e).toEmbedding
  have hm (T : Finset (Finset ι)) (hT : T ∈ ShapeCount.hierSet S) :
      T.map g ∈ ShapeCount.hierSet (S.map e) := by
    obtain ⟨hT, hc⟩ := ShapeCount.mem_hierSet.1 hT
    refine ShapeCount.mem_hierSet.2 ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by simpa using hc⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_map.2 ⟨{j}, hT.single j hj, map_singleton e j⟩
    · exact Finset.mem_map.2 ⟨S, hT.top, rfl⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.1 hA
      exact map_subset_map.2 (hT.sub B hB)
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.1 hA
      exact (hT.ne B hB).map
    · intro A hA B hB
      obtain ⟨A, hA', rfl⟩ := Finset.mem_map.1 hA
      obtain ⟨B, hB', rfl⟩ := Finset.mem_map.1 hB
      rcases hT.lam A hA' B hB' with h | h | h
      · exact Or.inl (map_subset_map.2 h)
      · exact Or.inr (Or.inl (map_subset_map.2 h))
      · exact Or.inr (Or.inr ((disjoint_map e).2 h))
  have hmap : (ShapeCount.hierSet S).map (Finset.mapEmbedding g).toEmbedding =
      ShapeCount.hierSet (S.map e) := by
    apply eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨T, hT', rfl⟩ := Finset.mem_map.1 hT
      exact hm T hT'
    · rw [card_map, hierSet_card_eq hS (card_map e).symm]
  unfold hierSum
  rw [← hmap, sum_map]
  exact sum_congr rfl fun T _ => by simp [g, prod_map, sum_map]

private noncomputable def orient {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (q : ι) (B : Finset ι) : Finset ι :=
  if q ∈ B then S \ B else B

private theorem orient_mem {ι : Type*} [DecidableEq ι] {S B : Finset ι} {p q : ι}
    (hB : B ⊆ S.erase p) : orient S q B ⊆ S.erase q := by
  intro i hi
  have hBS := hB.trans (erase_subset p S)
  unfold orient at hi
  split_ifs at hi with h
  · exact mem_erase.2 ⟨fun e => (mem_sdiff.1 hi).2 (e ▸ h), (mem_sdiff.1 hi).1⟩
  · exact mem_erase.2 ⟨fun e => h (e ▸ hi), hBS hi⟩

private theorem orient_inverse {ι : Type*} [DecidableEq ι] {S B : Finset ι} {p q : ι}
    (hp : p ∈ S) (hB : B ⊆ S.erase p) : orient S p (orient S q B) = B := by
  have hpB : p ∉ B := fun h => (mem_erase.1 (hB h)).1 rfl
  by_cases hqB : q ∈ B
  · simp [orient, hqB, hp, hpB, Finset.sdiff_sdiff_eq_self (hB.trans (erase_subset p S))]
  · simp [orient, hqB, hpB]

private theorem orient_lam {ι : Type*} [DecidableEq ι] {S A B : Finset ι} {q : ι}
    (hA : A ⊆ S) (hB : B ⊆ S) (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    orient S q A ⊆ orient S q B ∨ orient S q B ⊆ orient S q A ∨
      Disjoint (orient S q A) (orient S q B) := by
  by_cases ha : q ∈ A <;> by_cases hb : q ∈ B <;> simp only [orient, ha, hb, ite_true, ite_false]
  · rcases h with h | h | h
    · exact Or.inr (Or.inl (sdiff_subset_sdiff Subset.rfl h))
    · exact Or.inl (sdiff_subset_sdiff Subset.rfl h)
    · exact False.elim ((disjoint_left.1 h) ha hb)
  · rcases h with h | h | h
    · exact False.elim (hb (h ha))
    · exact Or.inr (Or.inr (disjoint_left.2 fun i hi hj => (mem_sdiff.1 hi).2 (h hj)))
    · exact Or.inr (Or.inl fun i hi => mem_sdiff.2 ⟨hB hi, fun hj => disjoint_left.1 h hj hi⟩)
  · rcases h with h | h | h
    · exact Or.inr (Or.inr (disjoint_left.2 fun i hi hj => (mem_sdiff.1 hj).2 (h hi)))
    · exact False.elim (ha (h hb))
    · exact Or.inl fun i hi => mem_sdiff.2 ⟨hA hi, fun hj => disjoint_left.1 h hi hj⟩
  · exact h

private theorem hierSum_reroot {ι : Type*} [DecidableEq ι] (w : ι → Freq) {S : Finset ι}
    {p q : ι} (hp : p ∈ S) (hq : q ∈ S) (hw : ∑ i ∈ S, w i = 0) :
    hierSum w (S.erase q) = hierSum w (S.erase p) := by
  by_cases hpq : p = q
  · subst q
    rfl
  have hne : (S.erase p).Nonempty := ⟨q, mem_erase.2 ⟨Ne.symm hpq, hq⟩⟩
  have hm (T : Finset (Finset ι)) (ht : T ∈ ShapeCount.hierSet (S.erase p)) :
      T.image (orient S q) ∈ ShapeCount.hierSet (S.erase q) := by
    obtain ⟨hT, hc⟩ := ShapeCount.mem_hierSet.1 ht
    have hinj : Set.InjOn (orient S q) T := fun A hA B hB e => by
      simpa only [orient_inverse hp (hT.sub A (mem_coe.1 hA)),
        orient_inverse hp (hT.sub B (mem_coe.1 hB))] using congrArg (orient S p) e
    refine ShapeCount.mem_hierSet.2 ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      have hi' := mem_erase.1 hi
      by_cases e : i = p
      · subst i
        refine mem_image.2 ⟨S.erase p, hT.top, ?_⟩
        have he : S \ S.erase p = {p} := by ext x; by_cases hx : x = p <;> simp [hx, hp]
        simpa [orient, Ne.symm hpq, hq] using he
      · exact mem_image.2 ⟨{i}, hT.single i (mem_erase.2 ⟨e, hi'.2⟩),
          by simp [orient, hi'.1.symm]⟩
    · exact mem_image.2 ⟨{q}, hT.single q (mem_erase.2 ⟨Ne.symm hpq, hq⟩), by
        ext i
        simp [orient, and_comm, ne_comm]⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      exact orient_mem (hT.sub B hB)
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      by_cases h : q ∈ B
      · have hpB : p ∉ B := fun he => (mem_erase.1 (hT.sub B hB he)).1 rfl
        exact ⟨p, by simp [orient, h, hp, hpB]⟩
      · simpa [orient, h] using hT.ne B hB
    · intro A hA B hB
      obtain ⟨A, hA', rfl⟩ := mem_image.1 hA
      obtain ⟨B, hB', rfl⟩ := mem_image.1 hB
      exact orient_lam ((hT.sub A hA').trans (erase_subset _ _))
        ((hT.sub B hB').trans (erase_subset _ _)) (hT.lam A hA' B hB')
    · rw [card_image_of_injOn hinj, card_erase_of_mem hq, ← card_erase_of_mem hp, hc]
  have hinj : Set.InjOn (fun T : Finset (Finset ι) => T.image (orient S q))
      (ShapeCount.hierSet (S.erase p)) := by
    intro A hA B hB e
    have back (T : Finset (Finset ι)) (ht : T ∈ ShapeCount.hierSet (S.erase p)) :
        (T.image (orient S q)).image (orient S p) = T := by
      rw [image_image]
      exact image_congr (fun U hU => orient_inverse hp ((ShapeCount.mem_hierSet.1 ht).1.sub U hU))
        |>.trans image_id
    simpa only [back A hA, back B hB] using congrArg (fun X => X.image (orient S p)) e
  have himage : (ShapeCount.hierSet (S.erase p)).image (fun T => T.image (orient S q)) =
      ShapeCount.hierSet (S.erase q) := by
    apply eq_of_subset_of_card_le
    · rintro T hT
      obtain ⟨T, hT', rfl⟩ := mem_image.1 hT
      exact hm T hT'
    · rw [card_image_of_injOn hinj]
      exact (hierSet_card_eq (U := S.erase q) hne (by simp [card_erase_of_mem hp, card_erase_of_mem hq])).ge
  unfold hierSum
  rw [← himage, sum_image hinj]
  refine sum_congr rfl fun T hT => ?_
  have hsub := (ShapeCount.mem_hierSet.1 hT).1.sub
  rw [prod_image (fun A hA B hB e => by
    simpa only [orient_inverse hp (hsub A hA), orient_inverse hp (hsub B hB)] using
      congrArg (orient S p) e)]
  refine prod_congr rfl fun B hB => ?_
  by_cases hqB : q ∈ B
  · have hb := sum_sdiff (f := w) ((hsub B hB).trans (erase_subset p S))
    rw [hw] at hb
    simp only [orient, hqB, ite_true, eq_neg_of_add_eq_zero_left hb, profilePsi, norm_neg]
  · simp [orient, hqB]

abbrev parts (n : ℕ) :=
  (univ : Finset (Fin (n + 2))).powerset.filter
    (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)

abbrev Blocks (n : ℕ) := {A : Finset (Fin (n + 1)) // 2 ≤ A.card ∧ A ≠ univ}

abbrev Pieces (n : ℕ) :=
  Σ A : Blocks n, ↥(ShapeCount.hierSet A.1) × ↥(ShapeCount.hierSet (Auxiliary788.top A.1))

abbrev MarkedEdges (n : ℕ) :=
  Σ T : ↥(trivalentTrees n), {A : ↥T.1 // 2 ≤ A.1.card ∧ A.1 ≠ univ}

noncomputable def partEmbedding {ι : Type*} [DecidableEq ι] (I : Finset ι) (hI : 1 ≤ I.card) :
    Fin (I.card - 1 + 1) ↪ ι :=
  (I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def subTuple {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (I : Finset ι) (hI : 1 ≤ I.card) (w : ι → G) : Fin (I.card - 1 + 2) → G :=
  let g := w ∘ partEmbedding I hI
  Fin.cons (-∑ i, g i) g

theorem subTuple_sum {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (I : Finset ι) (hI : 1 ≤ I.card) (w : ι → G) : ∑ i, subTuple I hI w i = 0 := by
  simp [subTuple, Fin.sum_univ_succ]

private theorem subTuple_hierSum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (hI : 1 ≤ I.card) (w : ι → Freq) :
    treeSum (subTuple I hI w) = hierSum w I := by
  let e := partEmbedding I hI
  have hm : univ.map e = I := by
    ext i
    simp only [Finset.mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm j).2
    · intro hi
      exact ⟨I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm ⟨i, hi⟩, by simp [e, partEmbedding]⟩
  conv_rhs => rw [← hm, hierSum_map e w univ univ_nonempty]
  rw [hierSum, treeSum,
    ← binaryHierarchies_eq_hierSet]
  conv_rhs => rw [← Finset.sum_coe_sort]
  exact sum_congr rfl fun T _ => by
    conv_rhs => rw [← Finset.prod_coe_sort]
    rfl

private noncomputable def blocksEquiv (n : ℕ) : Blocks n ≃ ↥(parts n) := by
  let e : Fin (n + 1) ↪ Fin (n + 2) := Fin.succEmb _
  have hc (A : Finset (Fin (n + 1))) : (A.map e)ᶜ.card + A.card = n + 2 := by
    simpa using card_compl_add_card (A.map e)
  let f : Blocks n → ↥(parts n) := fun A =>
    ⟨(A.1.map e)ᶜ, by
      have hA := card_lt_card (ssubset_of_subset_of_ne (subset_univ A.1) A.2.2)
      rw [card_univ, Fintype.card_fin] at hA
      have := hc A.1
      simp only [parts, mem_filter, mem_powerset, subset_univ, true_and, compl_compl, card_map]
      refine ⟨?_, by omega, A.2.1⟩
      simp [e, Finset.mem_map]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro A B h
    exact Subtype.ext (map_injective e (compl_injective (congrArg Subtype.val h)))
  · intro I
    let A := univ.filter fun i : Fin (n + 1) => i.succ ∈ I.1ᶜ
    have hm : A.map e = I.1ᶜ := by
      ext i
      simp only [Finset.mem_map, A, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · induction i using Fin.cases with
        | zero => exact fun h => False.elim ((mem_compl.1 h) (mem_filter.1 I.2).2.1)
        | succ i => exact fun h => ⟨i, h, rfl⟩
    have hf := (mem_filter.1 I.2).2
    have ha : 2 ≤ A.card := by
      rw [← card_map (f := e), hm]
      exact hf.2.2
    have hn : A ≠ univ := by
      have h := hc A
      rw [hm, compl_compl] at h
      intro he
      rw [he, card_univ, Fintype.card_fin] at h
      omega
    exact ⟨⟨A, ha, hn⟩, Subtype.ext (by simp [f, hm])⟩

private theorem right_piece {n : ℕ} (w : Fin (n + 2) → Freq) (hw : ∑ i, w i = 0)
    (A : Blocks n) :
    hierSum w ((A.1.map (Fin.succEmb _))ᶜ) =
      ∑ T ∈ ShapeCount.hierSet (Auxiliary788.top A.1),
        ∏ B ∈ T, profilePsi (∑ i ∈ Auxiliary788.psi A.1 B, w i.succ) := by
  let I := (A.1.map (Fin.succEmb _))ᶜ
  let S := insert none (I.map Function.Embedding.some)
  let u : Option (Fin (n + 2)) → Freq := fun i => i.elim (∑ j ∈ A.1, w j.succ) w
  let e := (Fin.succEmb (n + 1)).optionMap
  have h₀ : (0 : Fin (n + 2)) ∈ I := by simp [I, Finset.mem_map]
  have hS₁ : S.erase none = I.map Function.Embedding.some := by simp [S, Finset.mem_map]
  have hS₂ : S.erase (some 0) = (Auxiliary788.top A.1).map e := by
    ext i
    cases i with
    | none => simp [S, e, Auxiliary788.top, Finset.mem_map]
    | some i =>
      induction i using Fin.cases with
      | zero => simp [S, e, Auxiliary788.top, Finset.mem_map]
      | succ i => simp [S, I, e, Auxiliary788.top, Finset.mem_map]
  have hs : ∑ j ∈ S, u j = 0 := by
    change (∑ j ∈ insert none (I.map Function.Embedding.some), u j) = 0
    rw [sum_insert (by simp [Finset.mem_map]), sum_map]
    simpa [I, u, sum_map] using (sum_add_sum_compl (A.1.map (Fin.succEmb _)) w).trans hw
  change hierSum (u ∘ Function.Embedding.some) I = _
  rw [← hierSum_map Function.Embedding.some u I ⟨0, h₀⟩, ← hS₁,
    ← hierSum_reroot u (p := none) (q := some 0) (by simp [S]) (by simp [S, h₀]) hs,
    hS₂, hierSum_map e u _ ⟨none, Auxiliary788.none_mem_top⟩]
  refine sum_congr rfl fun T hT => prod_congr rfl fun B hB => ?_
  have hBtop := (ShapeCount.mem_hierSet.1 hT).1.sub B hB
  let C := univ.filter fun i => some i ∈ B
  have hmap : C.map Function.Embedding.some = B.erase none := by
    ext i
    cases i <;> simp [C, Finset.mem_map]
  have hC : Disjoint C A.1 := disjoint_left.2 fun i hi hj =>
    (Auxiliary788.some_mem_top.1 (hBtop (mem_filter.1 hi).2)) hj
  have hsum : ∑ i ∈ B.erase none, (u ∘ e) i = ∑ i ∈ C, w i.succ := by
    rw [← hmap, sum_map]
    rfl
  by_cases h : none ∈ B
  · conv_lhs => rw [← insert_erase h, sum_insert (notMem_erase _ _), hsum]
    simp only [Auxiliary788.psi, h, ite_true]
    rw [sum_union hC, add_comm]
    rfl
  · simpa [orient, Auxiliary788.psi, h, C, erase_eq_of_notMem h] using congrArg profilePsi hsum

theorem forcing_identity {n : ℕ} (hn : 2 ≤ n) (w : Fin (n + 2) → Freq)
    (hw : ∑ i, w i = 0)
    (he : ∃ e : Pieces n ≃ MarkedEdges n, ∀ x : Pieces n,
      (e x).2.1.1 = x.1.1 ∧ (e x).1.1 = x.2.1.1 ∪ x.2.2.1.image (Auxiliary788.psi x.1.1)) :
    (∑ I : ↥(parts n),
      have hp := (mem_filter.1 I.2).2
      treeSum (subTuple I.1 (by have := hp.2.1; omega) w) *
        treeSum (subTuple I.1ᶜ (by have := hp.2.2; omega) w)) =
      (∏ i, profilePsi (w i)) * treeForcing w 1 := by
  obtain ⟨e, he⟩ := he
  let g := fun B : Finset (Fin (n + 1)) => profilePsi (∑ i ∈ B, w i.succ)
  let weight := fun y : MarkedEdges n => (∏ B ∈ y.1.1, g B) * g y.2.1.1
  let b := blocksEquiv n
  calc
    _ = ∑ A : Blocks n, hierSum w (b A).1 * hierSum w (b A).1ᶜ := by
      rw [← Equiv.sum_comp b]
      exact sum_congr rfl fun A _ => by simp only [subTuple_hierSum]
    _ = ∑ x : Pieces n, ((∏ B ∈ x.2.1.1, g B) *
        ∏ B ∈ x.2.2.1, g (Auxiliary788.psi x.1.1 B)) := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun A _ => ?_
      change hierSum w (A.1.map (Fin.succEmb _))ᶜ *
        hierSum w ((A.1.map (Fin.succEmb _))ᶜ)ᶜ = _
      rw [compl_compl, right_piece w hw A, hierSum_map _ _ _ (card_pos.1 (by have := A.2.1; omega)),
        Fintype.sum_prod_type]
      change (∑ T ∈ ShapeCount.hierSet (Auxiliary788.top A.1), ∏ B ∈ T, g (Auxiliary788.psi A.1 B)) *
        (∑ T ∈ ShapeCount.hierSet A.1, ∏ B ∈ T, g B) = _
      rw [← Finset.sum_coe_sort (ShapeCount.hierSet A.1) (fun T => ∏ B ∈ T, g B),
        ← Finset.sum_coe_sort (ShapeCount.hierSet (Auxiliary788.top A.1))
          (fun T => ∏ B ∈ T, g (Auxiliary788.psi A.1 B)), mul_comm, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ x : Pieces n, weight (e x) := by
      refine sum_congr rfl fun x _ => ?_
      have hx : x.1.1.Nonempty := card_pos.1 (by have := x.1.2.1; omega)
      have h1 := (ShapeCount.mem_hierSet.1 x.2.1.2).1
      have h2 := (ShapeCount.mem_hierSet.1 x.2.2.2).1
      change _ = (∏ B ∈ (e x).1.1, g B) * g (e x).2.1.1
      rw [(he x).1, (he x).2, ← prod_singleton (f := g) x.1.1, ← Auxiliary788.inter_eq hx h1 h2,
        prod_union_inter, prod_image ((Auxiliary788.psi_injOn hx).mono fun B hB => h2.sub B hB)]
    _ = ∑ y : MarkedEdges n, weight y := Equiv.sum_comp e weight
    _ = _ := by
      rw [Fintype.sum_sigma, treeForcing, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      simp only [weight, ← mul_sum, Real.sqrt_one, one_smul]
      have ht := prod_pendant (by omega) w hw T
      change (∏ B : ↥T.1, g B.1) = _ at ht
      rw [Finset.prod_coe_sort T.1 g] at ht
      rw [ht, mul_assoc]
      congr 1
      symm
      congr 1
      exact Finset.sum_subtype (internalEdges T)
        (p := fun A : ↥T.1 => 2 ≤ A.1.card ∧ A.1 ≠ univ)
        (fun A => by simp [internalEdges]) (fun A : ↥T.1 => g A.1)

theorem scaledMap_sum {ι : Type*} [Fintype ι] {ξ : ℝ}
    (w : ι → Freq) (hw : ∑ i, w i = 0) : ∑ i, F19.rescaledTorusFrequency ξ (w i) = 0 := by
  funext j
  have hj : ∑ i, w i j = 0 := by
    have := congrFun (congrArg (fun v : Freq => (v : Fin 6 → ℝ)) hw) j
    simpa [Finset.sum_apply] using this
  simp only [F19.rescaledTorusFrequency, Finset.sum_apply, Pi.zero_apply]
  rw [← QuotientAddGroup.mk_sum, ← Finset.sum_div, hj]
  simp

theorem scaledMap_norm {ξ : ℝ} (hξ : 0 < ξ) (w : Freq) (hw : ‖w‖ ≤ Real.pi * ξ) :
    torusFreqNorm (F19.rescaledTorusFrequency ξ w) = ‖w‖ / ξ := by
  have hπ : 0 < 2 * Real.pi * ξ := by positivity
  have hi (i : Fin 6) : ‖F19.rescaledTorusFrequency ξ w i‖ = |w i| / (2 * Real.pi * ξ) := by
    unfold F19.rescaledTorusFrequency
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).2, abs_div, abs_of_pos hπ]
    rw [abs_div, abs_of_pos hπ, abs_one, div_le_iff₀ hπ]
    have := (PiLp.norm_apply_le w i).trans hw
    rw [Real.norm_eq_abs] at this
    nlinarith
  unfold torusFreqNorm
  simp only [hi, div_pow, ← Finset.sum_div, sq_abs]
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_div (sum_nonneg fun i _ => sq_nonneg (w i)), Real.sqrt_sq hπ.le]
  field_simp

theorem norm_transform_le_zero {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0) :
    ‖markedTransform L b h hh‖ ≤ ‖markedTransform L b (n := n) 0 (by simp)‖ := by
  change ‖markedTransform L b h hh‖ ≤ ‖markedTransform L b (fun _ : Fin (n + 2) => 0) (by simp)‖
  rw [markedTransform_zero hb, ← volumeBiasedComplex_ofReal, markedTransform, volumeBiasedComplex,
    volumeBiasedComplex, norm_div, norm_div]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine (norm_integral_le_of_norm_le ?_ ?_).trans (le_abs_self _)
  · have hg := (integrable_toReal_of_lintegral_ne_top
      (μ := percolationMeasure L b)
      (f := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ^ (n + 1))
      (measurable_encard_cluster.pow_const _).aemeasurable (lintegral_encard_pow_lt_top hb _).ne)
      |>.div_const (zetaReal L b ^ n)
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, normalizedVolume, div_pow, ← mul_div_assoc, pow_succ'] using hg
  · filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
    have hfin := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 hω)
    let A := hfin.toFinset
    have hA : (↑A : Set (Fin 6 → ℤ)) = cluster ω 0 := hfin.coe_toFinset
    have hp : 0 ≤ normalizedVolume L b (cluster ω 0) := by
      exact div_nonneg ENNReal.toReal_nonneg (Auxiliary853.zetaReal_pos' hb).le
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      finLift, dite_eq_left hfin, markedClusterTest, norm_pow,
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [hA, Real.norm_of_nonneg hp, norm_prod]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg hp _) (prod_le_one₀
        (fun _ _ => norm_nonneg _) (fun _ _ => Auxiliary265.norm_fourierMark_le _ _))) ENNReal.toReal_nonneg

theorem weighted_compare {a b m η : ℝ} {τ q : ℝ → ℝ} {Y e : ℝ → ℂ}
    (hab : a ≤ b) (hm : 0 ≤ m) (hτ : ∀ x ∈ Set.Icc a b, HasDerivAt τ (q x) x)
    (hq : ∀ x ∈ Set.Icc a b, 0 ≤ q x) (hτb : ∀ x ∈ Set.Icc a b, τ x ≤ τ b)
    (hY : ∀ x ∈ Set.Icc a b, HasDerivAt Y (q x • (e x - m • Y x)) x)
    (he : ∀ x ∈ Set.Icc a b, ‖e x‖ ≤ η) :
    ‖Y b‖ ≤ Real.exp (m * (τ a - τ b)) * ‖Y a‖ + η * (τ b - τ a) := by
  let F := fun x => Real.exp (m * (τ x - τ b)) • Y x
  let B := fun x => ‖F a‖ + η * (τ x - τ a)
  have hF (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt F ((Real.exp (m * (τ x - τ b)) * q x) • e x) x := by
    refine ((((hτ x hx).sub_const _).const_mul m).exp.smul (hY x hx)).congr_deriv ?_
    simp only [smul_sub, ← mul_smul]
    rw [mul_comm (q x) m, sub_add_cancel]
  have hB (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt B (η * q x) x :=
    (((hτ x hx).sub_const _).const_mul η).const_add _
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hF x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
    (B := B) (by simp [B]) (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hB x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
    (by
      intro x hx
      have hx' : x ∈ Set.Icc a b := ⟨hx.1, hx.2.le⟩
      have h0 := hq x hx'
      have hle : Real.exp (m * (τ x - τ b)) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.2 (hτb x hx')))
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h0), mul_assoc, mul_comm η]
      exact (mul_le_of_le_one_left (mul_nonneg h0 (norm_nonneg _)) hle).trans
        (mul_le_mul_of_nonneg_left (he x hx') h0)) ⟨hab, le_rfl⟩
  simpa only [F, B, sub_self, mul_zero, Real.exp_zero, one_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)] using h

private noncomputable def frequencyMap (ξ : ℝ) : Freq →+ UnitAddTorus (Fin 6) where
  toFun := F19.rescaledTorusFrequency ξ
  map_zero' := by ext i; simp [F19.rescaledTorusFrequency]
  map_add' x y := by
    funext i
    simp only [F19.rescaledTorusFrequency, Pi.add_apply, PiLp.add_apply, add_div,
      QuotientAddGroup.mk_add]

theorem subTuple_frequency {n : ℕ} (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card)
    (w : Fin (n + 2) → Freq) (ξ : ℝ) :
    subTuple I hI (F19.rescaledTorusFrequency ξ ∘ w) =
      F19.rescaledTorusFrequency ξ ∘ subTuple I hI w := by
  funext i
  induction i using Fin.cases with
  | zero =>
    change -(∑ j, frequencyMap ξ (w (partEmbedding I hI j))) =
      frequencyMap ξ (-∑ j, w (partEmbedding I hI j))
    rw [map_neg, map_sum]
  | succ i => rfl

theorem subTuple_norm {n : ℕ} (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card)
    (w : Fin (n + 2) → Freq) {R : ℝ} (hR : 0 ≤ R) (hw : ∀ i, ‖w i‖ ≤ R) (i : Fin (I.card - 1 + 2)) :
    ‖subTuple I hI w i‖ ≤ (n + 2) * R := by
  have hc : (I.card : ℝ) ≤ n + 2 := by exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin _)
  cases i using Fin.cases with
  | zero =>
    simp only [subTuple, Fin.cons_zero, norm_neg]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => hw _).trans ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, Nat.sub_add_cancel hI, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hR
  | succ i =>
    exact (hw _).trans (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hR])

theorem scale_frequency {ξ ζ : ℝ} (hξ : 0 < ξ) (hζ : 0 < ζ) (w : Freq) :
    F19.rescaledTorusFrequency ζ ((ζ / ξ) • w) = F19.rescaledTorusFrequency ξ w := by
  funext i
  unfold F19.rescaledTorusFrequency
  congr 1
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hξ.ne', hζ.ne', Real.pi_ne_zero]

theorem chart {L : ℕ} {b t : ℝ≥0} {w : Freq} {R : ℝ}
    (ht : 0 < corrLength L t) (hξ : corrLength L b ≤ corrLength L t)
    (hR : ‖w‖ ≤ R) (hchart : R ≤ Real.pi * corrLength L t) :
    let h := F19.rescaledTorusFrequency (corrLength L t) w
    torusFreqNorm h * corrLength L b ≤ R ∧
      F22.psiAtFrequency L b h = profilePsi ((corrLength L b / corrLength L t) • w) := by
  have hρ : 0 ≤ corrLength L b / corrLength L t := div_nonneg (Real.sqrt_nonneg _) ht.le
  have hρ' := (div_le_one ht).2 hξ
  dsimp only
  have he : torusFreqNorm (F19.rescaledTorusFrequency (corrLength L t) w) * corrLength L b =
      (corrLength L b / corrLength L t) * ‖w‖ := by
    rw [scaledMap_norm ht w (hR.trans hchart)]
    ring
  rw [F22.psiAtFrequency, Auxiliary138.point_profile, he, profilePsi, norm_smul, Real.norm_of_nonneg hρ, one_div]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hρ').trans hR, rfl⟩

theorem product_error {u v U V : ℂ} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hu : ‖u - U‖ ≤ δ) (hv : ‖v - V‖ ≤ δ) (hU : ‖U‖ ≤ B) (hV : ‖V‖ ≤ B) :
    ‖u * v - U * V‖ ≤ δ * (2 * B + 1) := by
  have hv' : ‖v‖ ≤ B + 1 := by linarith [norm_sub_norm_le v V]
  rw [show u * v - U * V = (u - U) * v + U * (v - V) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hu hv' (norm_nonneg _) hδ)
    (mul_le_mul hU hv (norm_nonneg _) hB)).trans_eq (by ring)

end Z6.Auxiliary1353
