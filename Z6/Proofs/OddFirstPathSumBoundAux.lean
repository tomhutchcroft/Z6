module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.ShellSeedGrowthLowerBoundAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux2
import Z6.Foundations.Brackets

/-! # Tools for the odd-first path sum bound -/

public section

open MeasureTheory Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2202

/-- Monotonicity of the contact weight in both shapes. -/
theorem psb_mergeRate_mono (L : ℕ) {A A' B B' : Finset (Fin 6 → ℤ)} (hA : A ⊆ A')
    (hB : B ⊆ B') : mergeRate L (A : Set (Fin 6 → ℤ)) B ≤ mergeRate L (A' : Set (Fin 6 → ℤ)) B' := by
  unfold mergeRate
  calc _ ≤ ∑' a : (A : Set (Fin 6 → ℤ)), ∑' b : (B' : Set (Fin 6 → ℤ)),
          ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a)) :=
        tsum_le_tsum fun a => tsum_mono_subtype
          (fun b => ENNReal.ofReal (interaction L (b - (a : Fin 6 → ℤ)))) (Finset.coe_subset.2 hB)
    _ ≤ _ := tsum_mono_subtype (fun a => ∑' b : (B' : Set (Fin 6 → ℤ)),
          ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a))) (Finset.coe_subset.2 hA)

/-- Domain comparison: a contact-weighted increasing test summed over the clusters off `U` is
at most the same sum over the full-space clusters. -/
theorem psb_off {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U B : Finset (Fin 6 → ℤ)) (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hΦ : ∀ C C', C ⊆ C' → Φ C ≤ Φ C') :
    ∑' C, Auxiliary93.shapeProb L β U C * (mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C) ≤
      ∑' C, Auxiliary93.shapeProb L β ∅ C * (mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C) := by
  let G : Set (Fin 6 → ℤ) → ℝ≥0∞ := finLift Φ
  have hG0 : ∀ X : Set (Fin 6 → ℤ), ¬ X.Finite → G X = 0 := by
    intro X hX
    simp [G, finLift, hX]
  have hmonoG : ∀ X Y : Set (Fin 6 → ℤ), X ⊆ Y → Y.Finite → G X ≤ G Y := by
    intro X Y hXY hY
    have hX := hY.subset hXY
    rw [← hX.coe_toFinset, ← hY.coe_toFinset]
    simp only [G, finLift_coe]
    exact hΦ _ _ (Set.Finite.toFinset_subset_toFinset.mpr hXY)
  let c : (Fin 6 → ℤ) → ℝ≥0∞ := fun y =>
    ∑' b : (B : Set (Fin 6 → ℤ)), ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - y))
  have key : ∀ (V : Finset (Fin 6 → ℤ)) (ω : Bond → Bool),
      (∑' C : Finset (Fin 6 → ℤ), if (C : Set (Fin 6 → ℤ)) ∈ clustersOff V ω then
        mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C else 0) =
        ∑' y : {y : Fin 6 → ℤ // y ∉ V}, c y * G (cluster (closeAt V ω) y) := by
    intro V ω
    have h1 := Auxiliary45.tsum_clustersOff_eq_finset V ω (fun X => mergeRate L X B * G X)
      (fun X hX => by rw [hG0 X hX, mul_zero])
    have h2 : (∑' C : clustersOff V ω, mergeRate L C.1 B * G C.1) =
        ∑' C : clustersOff V ω, ∑' y : C.1, c y * G C.1 := by
      refine tsum_congr fun C => ?_
      rw [mergeRate, ENNReal.tsum_mul_right]
    rw [h2, Auxiliary49.tsum_clustersOff_vertices V ω (fun C y => c y * G C)] at h1
    rw [h1]
    refine tsum_congr fun C => ?_
    simp only [Set.indicator_apply, G, finLift_coe]
  rw [← Auxiliary93.shape_lintegral, ← Auxiliary93.shape_lintegral]
  apply lintegral_mono_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  rw [key, key]
  have he : (∑' y : {y : Fin 6 → ℤ // y ∉ (∅ : Finset (Fin 6 → ℤ))},
      c y * G (cluster (closeAt ∅ ω) y)) = ∑' y, c y * G (cluster ω y) := by
    have hc : closeAt ∅ ω = ω := by
      funext e
      simp [closeAt]
    rw [hc]
    exact (Equiv.subtypeUnivEquiv (fun y => Finset.notMem_empty y)).tsum_eq
      (fun y => c y * G (cluster ω y))
  rw [he]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun y : Fin 6 → ℤ => y ∉ U)) (fun y => c y * G (cluster ω y)))
  refine tsum_le_tsum fun y => ?_
  gcongr
  exact hmonoG _ _ (Auxiliary1007.cluster_closeAt_subset U ω y) (hω y)

/-- Comparison of tuple sums one coordinate at a time. -/
theorem psb_coord {v : ℕ} (j : Fin v) (F G : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
    (h : ∀ A, ∑' C, F (Function.update A j C) ≤ ∑' C, G (Function.update A j C)) :
    ∑' A, F A ≤ ∑' A, G A := by
  let e := Equiv.piSplitAt j (fun _ => Finset (Fin 6 → ℤ))
  have hs : ∀ H : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞, ∑' A, H A =
      ∑' f : ({k // k ≠ j} → Finset (Fin 6 → ℤ)), ∑' C,
        H (Function.update (e.symm (∅, f)) j C) := by
    intro H
    rw [← e.symm.tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun f => tsum_congr fun C => ?_
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk
      simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, Equiv.piSplitAt_symm_apply, hk]
  rw [hs F, hs G]
  exact tsum_le_tsum fun f => h _

/-- Replacing the off-domain law of one coordinate by its full-space law increases a tuple sum
whose weight is contact-weighted and increasing in that coordinate. -/
theorem psb_peel1 {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {v : ℕ}
    (j : Fin v) (R F : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
    (V : (Fin v → Finset (Fin 6 → ℤ)) → Finset (Fin 6 → ℤ))
    (hR : ∀ A, ∃ (B : Finset (Fin 6 → ℤ)) (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞),
      (∀ C C', C ⊆ C' → Φ C ≤ Φ C') ∧
      ∀ C, R (Function.update A j C) = mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C)
    (hF : ∀ A C, F (Function.update A j C) = F A)
    (hV : ∀ A C, V (Function.update A j C) = V A) :
    ∑' A, R A * (F A * Auxiliary93.shapeProb L β (V A) (A j)) ≤
      ∑' A, R A * (F A * Auxiliary93.shapeProb L β ∅ (A j)) := by
  apply psb_coord j
  intro A
  obtain ⟨B, Φ, hΦ, hRe⟩ := hR A
  simp only [hRe, hF, hV, Function.update_self]
  have hr : ∀ (C : Finset (Fin 6 → ℤ)) X, mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C * (F A * X) =
      F A * (X * (mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C)) := fun C X => by ring
  simp_rw [hr]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  exact mul_le_mul_right (psb_off hβ (V A) B Φ hΦ) _

/-- The sequential law of a tuple: each position is a cluster off the union of the positions of
smaller key. -/
noncomputable def psbSeq (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) (S : Finset (Fin v))
    (A : Fin v → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∏ k ∈ S, Auxiliary93.shapeProb L β ((S.filter fun k' => κ k' < κ k).biUnion A) (A k)

theorem psbSeq_def (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) (S : Finset (Fin v))
    (A : Fin v → Finset (Fin 6 → ℤ)) : psbSeq L β κ S A =
      ∏ k ∈ S, Auxiliary93.shapeProb L β ((S.filter fun k' => κ k' < κ k).biUnion A) (A k) := by
  rw [psbSeq]

theorem psbSeq_insert (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) {T : Finset (Fin v)} {m : Fin v}
    (hm : m ∉ T) (hκ : ∀ k ∈ T, κ k < κ m) (A : Fin v → Finset (Fin 6 → ℤ)) :
    psbSeq L β κ (insert m T) A = Auxiliary93.shapeProb L β (T.biUnion A) (A m) * psbSeq L β κ T A := by
  rw [psbSeq, Finset.prod_insert hm]
  congr 1
  · congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hk, h⟩
      · exact absurd h (lt_irrefl _)
      · exact hk
    · intro hk
      exact ⟨Or.inr hk, hκ k hk⟩
  · refine Finset.prod_congr rfl fun k hk => ?_
    congr 2
    rw [Finset.filter_insert, ite_eq_right (not_lt.2 (hκ k hk).le)]

theorem psbSeq_update (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) {S : Finset (Fin v)} {m : Fin v}
    (hm : m ∉ S) (A : Fin v → Finset (Fin 6 → ℤ)) (C : Finset (Fin 6 → ℤ)) :
    psbSeq L β κ S (Function.update A m C) = psbSeq L β κ S A := by
  have hS : ∀ T ⊆ S, T.biUnion (Function.update A m C) = T.biUnion A := by
    intro T hT
    refine Finset.biUnion_congr rfl fun k hk => ?_
    exact Function.update_of_ne (fun h => hm (by rw [← h]; exact hT hk)) _ _
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [hS _ (Finset.filter_subset _ _),
    Function.update_of_ne (fun h => hm (by rw [← h]; exact hk))]

/-- A tuple of distinct clusters of one configuration has at most its sequential law. -/
theorem psb_occurs_le_seq (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) (hκ : Function.Injective κ)
    (S : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) :
    percolationMeasure L β (Auxiliary1205.occurs S A) ≤ psbSeq L β κ S A := by
  induction S using Finset.induction_on_max_value κ with
  | empty => simp [psbSeq, prob_le_one]
  | insert m T hm hle ih =>
    have hlt : ∀ k ∈ T, κ k < κ m := fun k hk =>
      lt_of_le_of_ne (hle k hk) fun h => hm (by rw [← hκ h]; exact hk)
    rw [psbSeq_insert L β κ hm hlt]
    have h := Auxiliary1205.extend_prob L β T A m hm (A m)
    rw [Function.update_eq_self] at h
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_right ih _)

/-- Exposing one more cluster off the union of a tuple of distinct clusters. -/
theorem psb_occurs_insert (L : ℕ) (β : ℝ≥0) {v : ℕ} (S : Finset (Fin v))
    (A : Fin v → Finset (Fin 6 → ℤ)) (j : Fin v) (hj : j ∉ S) :
    percolationMeasure L β (Auxiliary1205.occurs S A) * Auxiliary93.shapeProb L β (S.biUnion A) (A j) ≤
      percolationMeasure L β (Auxiliary1205.occurs (insert j S) A) := by
  let U := S.biUnion A
  let touch : Set Bond := {e | ∃ x ∈ U, x ∈ e.1}
  have hind : percolationMeasure L β (Auxiliary1205.occurs S A ∩
      {ω | (A j : Set (Fin 6 → ℤ)) ∈ clustersOff U ω}) =
      percolationMeasure L β (Auxiliary1205.occurs S A) * Auxiliary93.shapeProb L β U (A j) := by
    apply Auxiliary218.indep_percolation L β (S := touch) (T := touchᶜ) disjoint_compl_right
      (Auxiliary1205.meas_occurs _ _) (Auxiliary45.measurableSet_mem_clustersOff U (A j))
    · intro ω η he
      have tr (ω η : Bond → Bool) (he : ∀ e ∈ touch, ω e = η e) :
          ω ∈ Auxiliary1205.occurs S A → η ∈ Auxiliary1205.occurs S A := by
        rintro ⟨h, hi⟩
        refine ⟨fun i im => ?_, hi⟩
        obtain ⟨x, hx⟩ := h i im
        have hm : x ∈ A i := by
          change x ∈ (A i : Set (Fin 6 → ℤ)); rw [← hx]; exact mem_cluster_self _ _
        exact ⟨x, (Auxiliary59.cluster_eq_of_agree_touching _ x hm ω η fun e ⟨y, hy, ye⟩ =>
          he e ⟨y, Finset.mem_biUnion.mpr ⟨i, im, hy⟩, ye⟩).mp hx⟩
      exact ⟨tr ω η he, tr η ω fun e h => (he e h).symm⟩
    · intro ω η he
      have eq : closeAt U ω = closeAt U η := by
        funext e; unfold closeAt; split
        · rfl
        · exact he e (by assumption)
      simp only [clustersOff, eq, Set.mem_ofPred_eq]
  rw [← hind]
  refine measure_mono ?_
  rintro ω ⟨⟨h, hin⟩, x, hxU, hx⟩
  have hd : ∀ y ∈ cluster ω x, y ∉ U := by
    intro y hy hyU
    obtain ⟨k, hk, hyk⟩ := Finset.mem_biUnion.mp hyU
    obtain ⟨z, hz⟩ := h k hk
    have he : cluster ω x = cluster ω z := (cluster_eq_of_mem hy).symm.trans
      (cluster_eq_of_mem (show y ∈ cluster ω z by rw [hz]; exact hyk))
    apply hxU
    refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
    change x ∈ (A k : Set (Fin 6 → ℤ))
    rw [← hz, ← he]
    exact mem_cluster_self _ _
  have hcl : cluster (closeAt U ω) x = cluster ω x := Auxiliary530.cluster_closeAt_eq_of_disjoint hd
  have hxj : x ∈ A j := by
    change x ∈ (A j : Set (Fin 6 → ℤ)); rw [hx, hcl]; exact mem_cluster_self _ _
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨x, by rw [hx, hcl]⟩
    · exact h k hk
  · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hj)]
    refine ⟨hin, ?_⟩
    rintro ⟨k, hk, hkj⟩
    exact hxU (Finset.mem_biUnion.mpr ⟨k, hk, hkj ▸ hxj⟩)

/-! ### Leaf peeling of a tree of independent full-space clusters -/

/-- The endpoint of larger key of a contact. -/
def psbFar {v s : ℕ} (κ : Fin v → ℕ) (u w : Fin s → Fin v) (e : Fin s) : Fin v :=
  if κ (u e) < κ (w e) then w e else u e

/-- The endpoint of smaller key of a contact. -/
def psbNear {v s : ℕ} (κ : Fin v → ℕ) (u w : Fin s → Fin v) (e : Fin s) : Fin v :=
  if κ (u e) < κ (w e) then u e else w e

section Tree

variable {v s : ℕ} (κ : Fin v → ℕ) (u w : Fin s → Fin v)

theorem psb_near_lt (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (e : Fin s) :
    κ (psbNear κ u w e) < κ (psbFar κ u w e) := by
  unfold psbNear psbFar
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.1 h) fun h' => hl e (hκ h').symm

theorem psb_near_ne_far (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (e : Fin s) :
    psbNear κ u w e ≠ psbFar κ u w e := fun h =>
  (psb_near_lt κ u w hκ hl e).ne (congrArg κ h)

theorem psb_ends_iff (e : Fin s) (k : Fin v) :
    (u e = k ∨ w e = k) ↔ (psbNear κ u w e = k ∨ psbFar κ u w e = k) := by
  unfold psbNear psbFar
  split_ifs <;> tauto

theorem psb_mergeRate_far (L : ℕ) (A : Fin v → Finset (Fin 6 → ℤ)) (e : Fin s) :
    mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e)) =
      mergeRate L (A (psbFar κ u w e) : Set (Fin 6 → ℤ)) (A (psbNear κ u w e)) := by
  unfold psbNear psbFar
  split_ifs
  · exact Auxiliary45.mergeRate_symm L _ _
  · rfl

/-- Every position other than the root is the far end of exactly one contact, and the root is
the far end of none. -/
theorem psb_parent (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (i : Fin v)
    (hroot : ∀ k, k ≠ i → κ i < κ k)
    (hpar : ∀ j, j ≠ i → ∃ e, (u e = j ∧ κ (w e) < κ j) ∨ (w e = j ∧ κ (u e) < κ j))
    (hv : v = s + 1) :
    (∀ e, psbFar κ u w e ≠ i) ∧
      ∀ j, j ≠ i → (Finset.univ.filter fun e => psbFar κ u w e = j).card = 1 := by
  have hfi : ∀ e, psbFar κ u w e ≠ i := by
    intro e h
    have h1 := psb_near_lt κ u w hκ hl e
    rw [h] at h1
    have h2 := hroot _ (fun h' => psb_near_ne_far κ u w hκ hl e (h'.trans h.symm))
    omega
  have hpos : ∀ j, j ≠ i → 1 ≤ (Finset.univ.filter fun e => psbFar κ u w e = j).card := by
    intro j hj
    obtain ⟨e, he⟩ := hpar j hj
    refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    unfold psbFar
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_right (by rw [h1]; omega), h1]
    · rw [ite_eq_left (by rw [h1]; exact h2), h1]
  refine ⟨hfi, ?_⟩
  let c : Fin v → ℕ := fun j => (Finset.univ.filter fun e => psbFar κ u w e = j).card
  have hsum : ∑ j, c j = s := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin v))) (f := psbFar κ u w) (fun _ _ => Finset.mem_univ _)
    simpa [c] using this.symm
  have hci : c i = 0 := by
    simp only [c, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun e _ => hfi e
  intro j hj
  by_contra hne
  have h2 : 2 ≤ c j := by have := hpos j hj; simp only [c] at hne ⊢; omega
  have hle : ∑ k ∈ (Finset.univ.erase i).erase j, 1 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, c k :=
    Finset.sum_le_sum fun k hk => hpos k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
  have hs1 : ∑ k, c k = c i + (c j + ∑ k ∈ (Finset.univ.erase i).erase j, c k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)]
  have hcard : ((Finset.univ.erase i).erase j).card = v - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hle
  omega

/-- The number of contacts at `k`, split into the contacts with near end `k` and those with far
end `k`. -/
theorem psb_deg_split (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (k : Fin v) :
    (Finset.univ.filter fun e => u e = k ∨ w e = k).card =
      (Finset.univ.filter fun e => psbNear κ u w e = k).card +
        (Finset.univ.filter fun e => psbFar κ u w e = k).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact psb_ends_iff κ u w e k
  · refine Finset.disjoint_filter.2 fun e _ h1 h2 => psb_near_ne_far κ u w hκ hl e (h1.trans h2.symm)

end Tree

/-- The even leaf bound in probability form: a cluster off `U` attached to `B` by its contact,
with an increasing translation-invariant test, costs at most `|B| 𝔼[|K|^k f(K)]`. -/
theorem psb_even_leaf {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U B : Finset (Fin 6 → ℤ)) (k : ℕ) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hmono : ∀ A A' : Finset (Fin 6 → ℤ), A ⊆ A' → f A ≤ f A')
    (hinv : ∀ (z : Fin 6 → ℤ) A, f (A.image (· + z)) = f A) :
    ∑' C : Finset (Fin 6 → ℤ), Auxiliary93.shapeProb L β U C *
        (mergeRate L C B * (C.card : ℝ≥0∞) ^ k * f C) ≤
      (B.card : ℝ≥0∞) * ∫⁻ ω, finLift (fun A => (A.card : ℝ≥0∞) ^ k * f A) (cluster ω 0)
        ∂percolationMeasure L β := by
  rw [← Auxiliary93.shape_lintegral, Auxiliary2113.lintegral_card_pow_eq hβ]
  exact Auxiliary2113.even_leaf_le_finset hβ U B k f hmono hinv

/-- The contact factor of a partially peeled tree: a contact inside `T` keeps its weight, a
contact whose far end is peeled leaves the volume of its near end. -/
noncomputable def psbRho {v s : ℕ} (L : ℕ) (κ : Fin v → ℕ) (u w : Fin s → Fin v)
    (T : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) (e : Fin s) : ℝ≥0∞ :=
  if psbFar κ u w e ∈ T then
    mergeRate L (A (psbFar κ u w e) : Set (Fin 6 → ℤ)) (A (psbNear κ u w e))
  else if psbNear κ u w e ∈ T then ((A (psbNear κ u w e)).card : ℝ≥0∞) else 1

/-- The tuple weight of a partially peeled tree with remaining positions `T`. -/
noncomputable def psbF {v s : ℕ} (L : ℕ) (β : ℝ≥0) (κ : Fin v → ℕ) (u w : Fin s → Fin v)
    (i : Fin v) (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (T : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  if (∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A i then
    (∏ e, psbRho L κ u w T A e) * (∏ k ∈ T, Auxiliary93.shapeProb L β ∅ (A k) *
      (((A k).card : ℝ≥0∞) ^ a k * h k (A k))) / ((A i).card : ℝ≥0∞)
  else 0

theorem psbRho_def {v s : ℕ} (L : ℕ) (κ : Fin v → ℕ) (u w : Fin s → Fin v)
    (T : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) (e : Fin s) :
    psbRho L κ u w T A e = if psbFar κ u w e ∈ T then
      mergeRate L (A (psbFar κ u w e) : Set (Fin 6 → ℤ)) (A (psbNear κ u w e))
    else if psbNear κ u w e ∈ T then ((A (psbNear κ u w e)).card : ℝ≥0∞) else 1 := by
  rw [psbRho]

theorem psbF_def {v s : ℕ} (L : ℕ) (β : ℝ≥0) (κ : Fin v → ℕ) (u w : Fin s → Fin v)
    (i : Fin v) (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (T : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) :
    psbF L β κ u w i a h T A = if (∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A i then
      (∏ e, psbRho L κ u w T A e) * (∏ k ∈ T, Auxiliary93.shapeProb L β ∅ (A k) *
        (((A k).card : ℝ≥0∞) ^ a k * h k (A k))) / ((A i).card : ℝ≥0∞)
    else 0 := by
  rw [psbF]

theorem psb_prod_ite_pow {ι : Type*} (t : Finset ι) (p : ι → Prop) [DecidablePred p]
    (c : ℝ≥0∞) : ∏ e ∈ t, (if p e then c else 1) = c ^ (t.filter p).card := by
  rw [← Finset.prod_filter, Finset.prod_const]

section Tree

variable {v s : ℕ} (κ : Fin v → ℕ) (u w : Fin s → Fin v)

/-- The root step of the peeling. -/
theorem psb_tree_base {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin v)
    (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hfi : ∀ e, psbFar κ u w e ≠ i)
    (hn : 1 ≤ a i + (Finset.univ.filter fun e => psbNear κ u w e = i).card) :
    ∑' A, psbF L β κ u w i a h {i} A =
      ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
        (a i + (Finset.univ.filter fun e => psbNear κ u w e = i).card - 1) * h i B)
        (cluster ω 0) ∂percolationMeasure L β := by
  set n := (Finset.univ.filter fun e => psbNear κ u w e = i).card with hn_def
  let g : Finset (Fin 6 → ℤ) → (Fin v → Finset (Fin 6 → ℤ)) :=
    fun C => Function.update (fun _ => ∅) i C
  have hg : Function.Injective g := fun C C' hC => by
    simpa [g] using congrFun hC i
  have hsupp : Function.support (psbF L β κ u w i a h {i}) ⊆ Set.range g := by
    intro A hA
    refine ⟨A i, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; simp [g]
    · have hc : (∀ k ∉ ({i} : Finset (Fin v)), A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A i := by
        by_contra hc
        exact hA (by simp only [psbF, hc, ite_false])
      show Function.update (fun _ : Fin v => (∅ : Finset (Fin 6 → ℤ))) i (A i) k = A k
      rw [Function.update_of_ne hk, hc.1 k (by simpa using hk)]
  rw [← hg.tsum_eq hsupp, lintegral_comp_cluster_eq_tsum hβ]
  refine tsum_congr fun C => ?_
  have hrho : ∀ e, psbRho L κ u w {i} (g C) e =
      if psbNear κ u w e = i then (C.card : ℝ≥0∞) else 1 := by
    intro e
    simp only [psbRho, Finset.mem_singleton, hfi e, ite_false, g]
    split_ifs with h1
    · rw [h1, Function.update_self]
    · rfl
  rw [Auxiliary93.rootProb_eq, finLift_coe]
  by_cases h0 : (0 : Fin 6 → ℤ) ∈ C
  · have hcond : (∀ k ∉ ({i} : Finset (Fin v)), g C k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ g C i := by
      refine ⟨fun k hk => ?_, by simpa [g] using h0⟩
      rw [Finset.mem_singleton] at hk
      simp [g, hk]
    rw [psbF, ite_eq_left hcond, ite_eq_left h0, Finset.prod_singleton]
    rw [Finset.prod_congr rfl fun e _ => hrho e, psb_prod_ite_pow]
    have hgi : g C i = C := by simp [g]
    rw [hgi, ← hn_def]
    have hc0 : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨0, h0⟩).ne'
    have hpow : (C.card : ℝ≥0∞) ^ n * (C.card : ℝ≥0∞) ^ a i =
        (C.card : ℝ≥0∞) * (C.card : ℝ≥0∞) ^ (a i + n - 1) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    rw [div_eq_mul_inv]
    calc (C.card : ℝ≥0∞) ^ n * (Auxiliary93.shapeProb L β ∅ C * ((C.card : ℝ≥0∞) ^ a i * h i C)) *
          (C.card : ℝ≥0∞)⁻¹ =
        Auxiliary93.shapeProb L β ∅ C * ((C.card : ℝ≥0∞) ^ n * (C.card : ℝ≥0∞) ^ a i) * h i C *
          (C.card : ℝ≥0∞)⁻¹ := by ring
      _ = _ := by
        rw [hpow]
        rw [show Auxiliary93.shapeProb L β ∅ C * ((C.card : ℝ≥0∞) * (C.card : ℝ≥0∞) ^ (a i + n - 1)) *
            h i C * (C.card : ℝ≥0∞)⁻¹ = Auxiliary93.shapeProb L β ∅ C *
            ((C.card : ℝ≥0∞) ^ (a i + n - 1) * h i C) * ((C.card : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹)
          by ring, ENNReal.mul_inv_cancel hc0 (by finiteness), mul_one]
  · have hcond : ¬ ((∀ k ∉ ({i} : Finset (Fin v)), g C k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ g C i) := by
      rintro ⟨-, h1⟩
      exact h0 (by simpa [g] using h1)
    rw [psbF, ite_eq_right hcond, ite_eq_right h0, zero_mul]

/-- The leaf step of the peeling: the far end `ℓ` of largest key, a leaf of the remaining tree,
is summed out against its parent contact. -/
theorem psb_tree_step {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (i : Fin v)
    (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞) (T : Finset (Fin v))
    (hgood : ∀ e, psbFar κ u w e ∈ T → psbNear κ u w e ∈ T) (ℓ : Fin v) (hℓT : ℓ ∈ T)
    (hℓi : ℓ ≠ i) (hmax : ∀ k ∈ T, κ k ≤ κ ℓ) (eℓ : Fin s) (heℓ : psbFar κ u w eℓ = ℓ)
    (huniq : ∀ e, psbFar κ u w e = ℓ → e = eℓ)
    (hmono : ∀ C C', C ⊆ C' → h ℓ C ≤ h ℓ C')
    (hinv : ∀ (z : Fin 6 → ℤ) C, h ℓ (C.image (· + z)) = h ℓ C) :
    ∑' A, psbF L β κ u w i a h T A ≤
      (∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
        (a ℓ + (Finset.univ.filter fun e => psbNear κ u w e = ℓ).card) * h ℓ B)
        (cluster ω 0) ∂percolationMeasure L β) *
      ∑' A, psbF L β κ u w i a h (T.erase ℓ) A := by
  set nc := (Finset.univ.filter fun e => psbNear κ u w e = ℓ).card with hnc
  set M := ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^ (a ℓ + nc) * h ℓ B)
    (cluster ω 0) ∂percolationMeasure L β with hM
  set n := psbNear κ u w eℓ with hn
  have hnT : n ∈ T := hgood eℓ (heℓ ▸ hℓT)
  have hnℓ : n ≠ ℓ := heℓ ▸ psb_near_ne_far κ u w hκ hl eℓ
  have hℓ' : ℓ ∉ T.erase ℓ := Finset.notMem_erase ℓ T
  rw [← ENNReal.tsum_mul_left]
  apply psb_coord ℓ
  intro A
  have hR : ∑' C, M * psbF L β κ u w i a h (T.erase ℓ) (Function.update A ℓ C) =
      M * psbF L β κ u w i a h (T.erase ℓ) (Function.update A ℓ ∅) := by
    rw [ENNReal.tsum_mul_left]
    congr 1
    refine tsum_eq_single ∅ fun C hC => ?_
    rw [psbF, ite_eq_right]
    rintro ⟨h1, -⟩
    exact hC (by simpa using h1 ℓ hℓ')
  rw [hR]
  have hAi : ∀ C, Function.update A ℓ C i = A i := fun C => Function.update_of_ne hℓi.symm _ _
  have hc1 : ∀ C, ((∀ k ∉ T, Function.update A ℓ C k = ∅) ∧
      (0 : Fin 6 → ℤ) ∈ Function.update A ℓ C i) ↔
      ((∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A i) := by
    intro C
    rw [hAi]
    refine and_congr_left fun _ => forall_congr' fun k => forall_congr' fun hk => ?_
    rw [Function.update_of_ne (fun h' => hk (by rw [h']; exact hℓT))]
  have hc2 : ((∀ k ∉ T.erase ℓ, Function.update A ℓ ∅ k = ∅) ∧
      (0 : Fin 6 → ℤ) ∈ Function.update A ℓ ∅ i) ↔
      ((∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A i) := by
    rw [hAi]
    refine and_congr_left fun _ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
    · have := h k (fun h' => hk (Finset.mem_of_mem_erase h'))
      rwa [Function.update_of_ne (fun h' => hk (by rw [h']; exact hℓT))] at this
    · by_cases hkℓ : k = ℓ
      · subst hkℓ; exact Function.update_self _ _ _
      · rw [Function.update_of_ne hkℓ]
        exact h k fun h' => hk (Finset.mem_erase.2 ⟨hkℓ, h'⟩)
  by_cases hX : (∀ k ∉ T, A k = ∅) ∧ (0 : Fin 6 → ℤ) ∈ A i
  swap
  · have h0 : ∀ C, psbF L β κ u w i a h T (Function.update A ℓ C) = 0 := fun C => by
      rw [psbF, ite_eq_right ((hc1 C).not.2 hX)]
    simp [h0]
  let π : (Fin v → Finset (Fin 6 → ℤ)) → Fin v → ℝ≥0∞ := fun B k =>
    Auxiliary93.shapeProb L β ∅ (B k) * (((B k).card : ℝ≥0∞) ^ a k * h k (B k))
  let Q := ∏ e ∈ Finset.univ.erase eℓ, psbRho L κ u w (T.erase ℓ) (Function.update A ℓ ∅) e
  let Pr := ∏ k ∈ T.erase ℓ, π A k
  have hedge : ∀ C e, e ≠ eℓ → psbRho L κ u w T (Function.update A ℓ C) e =
      (if psbNear κ u w e = ℓ then (C.card : ℝ≥0∞) else 1) *
        psbRho L κ u w (T.erase ℓ) (Function.update A ℓ ∅) e := by
    intro C e he
    have hfar : psbFar κ u w e ≠ ℓ := fun h => he (huniq e h)
    by_cases hne : psbNear κ u w e = ℓ
    · have hf : psbFar κ u w e ∉ T := fun hf => by
        have h1 := hmax _ hf
        have h2 := psb_near_lt κ u w hκ hl e
        rw [hne] at h2
        omega
      have hf' : psbFar κ u w e ∉ T.erase ℓ := fun h => hf (Finset.mem_of_mem_erase h)
      simp only [psbRho, hf, hf', hne, hℓT, hℓ', ite_true, ite_false, Function.update_self,
        mul_one]
    · simp only [psbRho, hne, ite_false, one_mul, Finset.mem_erase, ne_eq, hfar,
        not_false_eq_true, true_and, Function.update_of_ne hfar, Function.update_of_ne hne]
  have hcard : ((Finset.univ.erase eℓ).filter fun e => psbNear κ u w e = ℓ).card = nc := by
    rw [hnc, Finset.filter_erase, Finset.erase_eq_of_notMem]
    simpa using hnℓ
  have hρ1 : ∀ C, ∏ e, psbRho L κ u w T (Function.update A ℓ C) e =
      mergeRate L (C : Set (Fin 6 → ℤ)) (A n) * ((C.card : ℝ≥0∞) ^ nc * Q) := by
    intro C
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ eℓ)]
    congr 1
    · simp only [psbRho, heℓ, hℓT, ite_true, Function.update_self, ← hn,
        Function.update_of_ne hnℓ]
    · rw [Finset.prod_congr rfl (fun e he => hedge C e (Finset.ne_of_mem_erase he)),
        Finset.prod_mul_distrib, psb_prod_ite_pow, hcard]
  have hρ2 : ∏ e, psbRho L κ u w (T.erase ℓ) (Function.update A ℓ ∅) e =
      ((A n).card : ℝ≥0∞) * Q := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ eℓ)]
    congr 1
    have hn' : n ∈ T.erase ℓ := Finset.mem_erase.2 ⟨hnℓ, hnT⟩
    simp only [psbRho, heℓ, hℓ', ite_false, ← hn, hn', ite_true, Function.update_of_ne hnℓ]
  have hπ : ∀ C, ∏ k ∈ T, π (Function.update A ℓ C) k = π (Function.update A ℓ C) ℓ * Pr := by
    intro C
    rw [← Finset.mul_prod_erase _ _ hℓT]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [π, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hπ' : ∏ k ∈ T.erase ℓ, π (Function.update A ℓ ∅) k = Pr := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [π, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hT1 : ∀ C, psbF L β κ u w i a h T (Function.update A ℓ C) =
      Auxiliary93.shapeProb L β ∅ C * (mergeRate L (C : Set (Fin 6 → ℤ)) (A n) *
        (C.card : ℝ≥0∞) ^ (a ℓ + nc) * h ℓ C) * (Q * Pr / ((A i).card : ℝ≥0∞)) := by
    intro C
    rw [psbF, ite_eq_left ((hc1 C).2 hX), hρ1, hπ, hAi]
    simp only [π, Function.update_self, div_eq_mul_inv, pow_add]
    ring
  have hT2 : psbF L β κ u w i a h (T.erase ℓ) (Function.update A ℓ ∅) =
      ((A n).card : ℝ≥0∞) * (Q * Pr / ((A i).card : ℝ≥0∞)) := by
    rw [psbF, ite_eq_left (hc2.2 hX), hρ2, hπ', hAi]
    simp only [div_eq_mul_inv]
    ring
  simp_rw [hT1]
  rw [hT2, ENNReal.tsum_mul_right]
  calc _ ≤ ((A n).card : ℝ≥0∞) * M * (Q * Pr / ((A i).card : ℝ≥0∞)) :=
        mul_le_mul_left (psb_even_leaf hβ ∅ (A n) (a ℓ + nc) (h ℓ) hmono hinv) _
    _ = _ := by ring

/-- The leaf peeling of a tree of independent full-space clusters rooted at `i`: the tuple sum
is at most the product of the full-space moments `𝔼[|K|^(k_j - 1) h_j(K)]`, `k_j` the number of
contacts and marks at `j`. -/
theorem psb_tree {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (i : Fin v)
    (hroot : ∀ k, k ≠ i → κ i < κ k)
    (hpar : ∀ j, j ≠ i → ∃ e, (u e = j ∧ κ (w e) < κ j) ∨ (w e = j ∧ κ (u e) < κ j))
    (hv : v = s + 1) (a : Fin v → ℕ) (h : Fin v → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hmono : ∀ k, k ≠ i → ∀ C C', C ⊆ C' → h k C ≤ h k C')
    (hinv : ∀ k, k ≠ i → ∀ (z : Fin 6 → ℤ) C, h k (C.image (· + z)) = h k C)
    (hn : 1 ≤ (Finset.univ.filter fun e => u e = i ∨ w e = i).card + a i) :
    ∑' A, psbF L β κ u w i a h Finset.univ A ≤
      ∏ k, ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
        ((Finset.univ.filter fun e => u e = k ∨ w e = k).card + a k - 1) * h k B)
        (cluster ω 0) ∂percolationMeasure L β := by
  obtain ⟨hfi, hone⟩ := psb_parent κ u w hκ hl i hroot hpar hv
  set Mk : Fin v → ℝ≥0∞ := fun k => ∫⁻ ω, finLift (fun B => (B.card : ℝ≥0∞) ^
    ((Finset.univ.filter fun e => u e = k ∨ w e = k).card + a k - 1) * h k B)
    (cluster ω 0) ∂percolationMeasure L β with hMk
  have claim : ∀ N : ℕ, ∀ T : Finset (Fin v), T.card ≤ N → i ∈ T →
      (∀ e, psbFar κ u w e ∈ T → psbNear κ u w e ∈ T) →
      ∑' A, psbF L β κ u w i a h T A ≤ ∏ k ∈ T, Mk k := by
    intro N
    induction N with
    | zero =>
      intro T hT hiT _
      exact absurd (Finset.card_pos.2 ⟨i, hiT⟩) (by omega)
    | succ N ih =>
      intro T hT hiT hgood
      by_cases hTi : T = {i}
      · subst hTi
        have hsplit := psb_deg_split κ u w hκ hl i
        have hz : (Finset.univ.filter fun e => psbFar κ u w e = i).card = 0 := by
          simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun e _ => hfi e
        rw [hz, add_zero] at hsplit
        rw [Finset.prod_singleton, psb_tree_base κ u w hβ i a h hfi (by omega), hMk]
        simp only [hsplit]
        rw [add_comm (a i)]
      obtain ⟨ℓ, hℓT, hmax⟩ := Finset.exists_max_image T κ ⟨i, hiT⟩
      have hℓi : ℓ ≠ i := by
        rintro rfl
        obtain ⟨k, hkT, hki⟩ : ∃ k ∈ T, k ≠ ℓ := by
          by_contra hc
          simp only [not_exists, not_and, not_not] at hc
          exact hTi (Finset.eq_singleton_iff_unique_mem.2 ⟨hiT, hc⟩)
        have := hmax k hkT
        have := hroot k hki
        omega
      obtain ⟨eℓ, heq⟩ := Finset.card_eq_one.1 (hone ℓ hℓi)
      have heℓ : psbFar κ u w eℓ = ℓ := by
        have := Finset.mem_singleton_self eℓ
        rw [← heq, Finset.mem_filter] at this
        exact this.2
      have huniq : ∀ e, psbFar κ u w e = ℓ → e = eℓ := fun e he => by
        have : e ∈ Finset.univ.filter fun e => psbFar κ u w e = ℓ :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
        rwa [heq, Finset.mem_singleton] at this
      have hstep := psb_tree_step κ u w hβ hκ hl i a h T hgood ℓ hℓT hℓi hmax eℓ heℓ huniq
        (hmono ℓ hℓi) (hinv ℓ hℓi)
      have hgood' : ∀ e, psbFar κ u w e ∈ T.erase ℓ → psbNear κ u w e ∈ T.erase ℓ := by
        intro e he
        refine Finset.mem_erase.2 ⟨fun hne => ?_, hgood e (Finset.mem_of_mem_erase he)⟩
        have h1 := hmax _ (Finset.mem_of_mem_erase he)
        have h2 := psb_near_lt κ u w hκ hl e
        rw [hne] at h2
        omega
      have hih := ih (T.erase ℓ) (by rw [Finset.card_erase_of_mem hℓT]; omega)
        (Finset.mem_erase.2 ⟨hℓi.symm, hiT⟩) hgood'
      rw [← Finset.mul_prod_erase _ _ hℓT]
      refine hstep.trans (mul_le_mul' (le_of_eq ?_) hih)
      have hsplit := psb_deg_split κ u w hκ hl ℓ
      rw [Finset.card_eq_one.2 ⟨eℓ, heq⟩] at hsplit
      rw [hMk]
      simp only [hsplit]
      congr 1
      funext ω
      congr 1
      funext B
      congr 2
      omega
  exact claim v Finset.univ (by simp) (Finset.mem_univ i) (fun _ _ => Finset.mem_univ _)

end Tree

end Auxiliary2202
end Z6
