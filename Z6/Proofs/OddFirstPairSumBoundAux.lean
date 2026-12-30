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

/-! # Tools for the odd-first pair sum bound -/

public section

open MeasureTheory Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2232

/-- Monotonicity of the contact weight in both shapes. -/
theorem prb_mergeRate_mono (L : ℕ) {A A' B B' : Finset (Fin 6 → ℤ)} (hA : A ⊆ A')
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
theorem prb_off {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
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
theorem prb_coord {v : ℕ} (j : Fin v) (F G : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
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
theorem prb_peel1 {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {v : ℕ}
    (j : Fin v) (R F : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
    (V : (Fin v → Finset (Fin 6 → ℤ)) → Finset (Fin 6 → ℤ))
    (hR : ∀ A, ∃ (B : Finset (Fin 6 → ℤ)) (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞),
      (∀ C C', C ⊆ C' → Φ C ≤ Φ C') ∧
      ∀ C, R (Function.update A j C) = mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C)
    (hF : ∀ A C, F (Function.update A j C) = F A)
    (hV : ∀ A C, V (Function.update A j C) = V A) :
    ∑' A, R A * (F A * Auxiliary93.shapeProb L β (V A) (A j)) ≤
      ∑' A, R A * (F A * Auxiliary93.shapeProb L β ∅ (A j)) := by
  apply prb_coord j
  intro A
  obtain ⟨B, Φ, hΦ, hRe⟩ := hR A
  simp only [hRe, hF, hV, Function.update_self]
  have hr : ∀ (C : Finset (Fin 6 → ℤ)) X, mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C * (F A * X) =
      F A * (X * (mergeRate L (C : Set (Fin 6 → ℤ)) B * Φ C)) := fun C X => by ring
  simp_rw [hr]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  exact mul_le_mul_right (prb_off hβ (V A) B Φ hΦ) _

/-- The sequential law of a tuple: each position is a cluster off the union of the positions of
smaller key. -/
noncomputable def prbSeq (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) (S : Finset (Fin v))
    (A : Fin v → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∏ k ∈ S, Auxiliary93.shapeProb L β ((S.filter fun k' => κ k' < κ k).biUnion A) (A k)

theorem prbSeq_def (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) (S : Finset (Fin v))
    (A : Fin v → Finset (Fin 6 → ℤ)) : prbSeq L β κ S A =
      ∏ k ∈ S, Auxiliary93.shapeProb L β ((S.filter fun k' => κ k' < κ k).biUnion A) (A k) := by
  rw [prbSeq]

theorem prbSeq_insert (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) {T : Finset (Fin v)} {m : Fin v}
    (hm : m ∉ T) (hκ : ∀ k ∈ T, κ k < κ m) (A : Fin v → Finset (Fin 6 → ℤ)) :
    prbSeq L β κ (insert m T) A = Auxiliary93.shapeProb L β (T.biUnion A) (A m) * prbSeq L β κ T A := by
  rw [prbSeq, Finset.prod_insert hm]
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

theorem prbSeq_update (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) {S : Finset (Fin v)} {m : Fin v}
    (hm : m ∉ S) (A : Fin v → Finset (Fin 6 → ℤ)) (C : Finset (Fin 6 → ℤ)) :
    prbSeq L β κ S (Function.update A m C) = prbSeq L β κ S A := by
  have hS : ∀ T ⊆ S, T.biUnion (Function.update A m C) = T.biUnion A := by
    intro T hT
    refine Finset.biUnion_congr rfl fun k hk => ?_
    exact Function.update_of_ne (fun h => hm (by rw [← h]; exact hT hk)) _ _
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [hS _ (Finset.filter_subset _ _),
    Function.update_of_ne (fun h => hm (by rw [← h]; exact hk))]

/-- A tuple of distinct clusters of one configuration has at most its sequential law. -/
theorem prb_occurs_le_seq (L : ℕ) (β : ℝ≥0) {v : ℕ} (κ : Fin v → ℕ) (hκ : Function.Injective κ)
    (S : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ)) :
    percolationMeasure L β (Auxiliary1205.occurs S A) ≤ prbSeq L β κ S A := by
  induction S using Finset.induction_on_max_value κ with
  | empty => simp [prbSeq, prob_le_one]
  | insert m T hm hle ih =>
    have hlt : ∀ k ∈ T, κ k < κ m := fun k hk =>
      lt_of_le_of_ne (hle k hk) fun h => hm (by rw [← hκ h]; exact hk)
    rw [prbSeq_insert L β κ hm hlt]
    have h := Auxiliary1205.extend_prob L β T A m hm (A m)
    rw [Function.update_eq_self] at h
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_right ih _)

/-- Exposing one more cluster off the union of a tuple of distinct clusters. -/
theorem prb_occurs_insert (L : ℕ) (β : ℝ≥0) {v : ℕ} (S : Finset (Fin v))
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
def prbFar {v s : ℕ} (κ : Fin v → ℕ) (u w : Fin s → Fin v) (e : Fin s) : Fin v :=
  if κ (u e) < κ (w e) then w e else u e

/-- The endpoint of smaller key of a contact. -/
def prbNear {v s : ℕ} (κ : Fin v → ℕ) (u w : Fin s → Fin v) (e : Fin s) : Fin v :=
  if κ (u e) < κ (w e) then u e else w e

section Tree

variable {v s : ℕ} (κ : Fin v → ℕ) (u w : Fin s → Fin v)

theorem prb_near_lt (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (e : Fin s) :
    κ (prbNear κ u w e) < κ (prbFar κ u w e) := by
  unfold prbNear prbFar
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.1 h) fun h' => hl e (hκ h').symm

theorem prb_near_ne_far (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (e : Fin s) :
    prbNear κ u w e ≠ prbFar κ u w e := fun h =>
  (prb_near_lt κ u w hκ hl e).ne (congrArg κ h)

theorem prb_ends_iff (e : Fin s) (k : Fin v) :
    (u e = k ∨ w e = k) ↔ (prbNear κ u w e = k ∨ prbFar κ u w e = k) := by
  unfold prbNear prbFar
  split_ifs <;> tauto

theorem prb_mergeRate_far (L : ℕ) (A : Fin v → Finset (Fin 6 → ℤ)) (e : Fin s) :
    mergeRate L (A (u e) : Set (Fin 6 → ℤ)) (A (w e)) =
      mergeRate L (A (prbFar κ u w e) : Set (Fin 6 → ℤ)) (A (prbNear κ u w e)) := by
  unfold prbNear prbFar
  split_ifs
  · exact Auxiliary45.mergeRate_symm L _ _
  · rfl

/-- Every position other than the root is the far end of exactly one contact, and the root is
the far end of none. -/
theorem prb_parent (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (i : Fin v)
    (hroot : ∀ k, k ≠ i → κ i < κ k)
    (hpar : ∀ j, j ≠ i → ∃ e, (u e = j ∧ κ (w e) < κ j) ∨ (w e = j ∧ κ (u e) < κ j))
    (hv : v = s + 1) :
    (∀ e, prbFar κ u w e ≠ i) ∧
      ∀ j, j ≠ i → (Finset.univ.filter fun e => prbFar κ u w e = j).card = 1 := by
  have hfi : ∀ e, prbFar κ u w e ≠ i := by
    intro e h
    have h1 := prb_near_lt κ u w hκ hl e
    rw [h] at h1
    have h2 := hroot _ (fun h' => prb_near_ne_far κ u w hκ hl e (h'.trans h.symm))
    omega
  have hpos : ∀ j, j ≠ i → 1 ≤ (Finset.univ.filter fun e => prbFar κ u w e = j).card := by
    intro j hj
    obtain ⟨e, he⟩ := hpar j hj
    refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    unfold prbFar
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_right (by rw [h1]; omega), h1]
    · rw [ite_eq_left (by rw [h1]; exact h2), h1]
  refine ⟨hfi, ?_⟩
  let c : Fin v → ℕ := fun j => (Finset.univ.filter fun e => prbFar κ u w e = j).card
  have hsum : ∑ j, c j = s := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin v))) (f := prbFar κ u w) (fun _ _ => Finset.mem_univ _)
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
theorem prb_deg_split (hκ : Function.Injective κ) (hl : ∀ e, u e ≠ w e) (k : Fin v) :
    (Finset.univ.filter fun e => u e = k ∨ w e = k).card =
      (Finset.univ.filter fun e => prbNear κ u w e = k).card +
        (Finset.univ.filter fun e => prbFar κ u w e = k).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact prb_ends_iff κ u w e k
  · refine Finset.disjoint_filter.2 fun e _ h1 h2 => prb_near_ne_far κ u w hκ hl e (h1.trans h2.symm)

end Tree

/-- The even leaf bound in probability form: a cluster off `U` attached to `B` by its contact,
with an increasing translation-invariant test, costs at most `|B| 𝔼[|K|^k f(K)]`. -/
theorem prb_even_leaf {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U B : Finset (Fin 6 → ℤ)) (k : ℕ) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hmono : ∀ A A' : Finset (Fin 6 → ℤ), A ⊆ A' → f A ≤ f A')
    (hinv : ∀ (z : Fin 6 → ℤ) A, f (A.image (· + z)) = f A) :
    ∑' C : Finset (Fin 6 → ℤ), Auxiliary93.shapeProb L β U C *
        (mergeRate L C B * (C.card : ℝ≥0∞) ^ k * f C) ≤
      (B.card : ℝ≥0∞) * ∫⁻ ω, finLift (fun A => (A.card : ℝ≥0∞) ^ k * f A) (cluster ω 0)
        ∂percolationMeasure L β := by
  rw [← Auxiliary93.shape_lintegral, Auxiliary2113.lintegral_card_pow_eq hβ]
  exact Auxiliary2113.even_leaf_le_finset hβ U B k f hmono hinv

theorem prb_occurs_update {v : ℕ} (S : Finset (Fin v)) (A : Fin v → Finset (Fin 6 → ℤ))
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

theorem prb_occurs_shift (L : ℕ) (β : ℝ≥0) {v : ℕ} (S : Finset (Fin v))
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
theorem prb_reroot {v : ℕ} (F : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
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
def prbReach {v s : ℕ} (u w : Fin s → Fin v) (i : Fin v) : ℕ → Fin v → Prop
  | 0, j => j = i
  | n + 1, j => prbReach u w i n j ∨
      ∃ e, (u e = j ∧ prbReach u w i n (w e)) ∨ (w e = j ∧ prbReach u w i n (u e))

/-- A breadth-first key of a connected contact graph rooted at `i`. -/
theorem prb_key {v s : ℕ} (u w : Fin s → Fin v) (i : Fin v)
    (hc : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) :
    ∃ κ : Fin v → ℕ, Function.Injective κ ∧ (∀ k, k ≠ i → κ i < κ k) ∧
      ∀ j, j ≠ i → ∃ e, (u e = j ∧ κ (w e) < κ j) ∨ (w e = j ∧ κ (u e) < κ j) := by
  have hex : ∀ j, ∃ n, prbReach u w i n j := by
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
    have hspec : prbReach u w i (m + 1) j := hm ▸ Nat.find_spec (hex j)
    have hmin : ¬ prbReach u w i m j := Nat.find_min (hex j) (by simp only [d] at hm; omega)
    rcases hspec with h | ⟨e, he⟩
    · exact absurd h hmin
    · have hlt : ∀ k, prbReach u w i m k → d k * v + k.val < d j * v + j.val := by
        intro k hk
        have h1 : d k ≤ m := Nat.find_min' _ hk
        have h2 : d k * v ≤ m * v := Nat.mul_le_mul_right v h1
        have h3 := k.isLt
        rw [hm, add_mul, one_mul]
        omega
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, Or.inl ⟨h1, hlt _ h2⟩⟩
      · exact ⟨e, Or.inr ⟨h1, hlt _ h2⟩⟩

end Auxiliary2232
end Z6
