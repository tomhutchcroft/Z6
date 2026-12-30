module

public import Mathlib
public import Z6.Defs.Sec6
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-!
# Rerooting and domination of marked cycle remainders

Mass transport moves the root to a marked position before applying the positive bounds. At a
doubled position the cardinality in the denominator of the quadratic residual cancels one of the
two marks there.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary155

abbrev Site := Fin 6 → ℤ
abbrev Tuple (r : ℕ) := Fin r → Finset Site

private def tupleEvent {r : ℕ} (A : Tuple r) : Set (Bond → Bool) :=
  {ω | (∀ j, (A j : Set Site) ∈ clusters ω) ∧
    Function.Injective (fun j => (A j : Set Site))}

private theorem measurable_tupleEvent {r : ℕ} (A : Tuple r) :
    MeasurableSet (tupleEvent A) := by
  have h (B : Finset Site) :
      {ω : Bond → Bool | (B : Set Site) ∈ clusters ω} =
        ⋃ x : Site, {ω | cluster ω x = (B : Set Site)} := by
    ext ω
    simp only [clusters, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
  rw [show tupleEvent A =
      (⋂ j, {ω : Bond → Bool | (A j : Set Site) ∈ clusters ω}) ∩
        {ω | Function.Injective (fun j => (A j : Set Site))} by
    ext ω
    simp [tupleEvent]]
  exact (MeasurableSet.iInter fun j => by
    rw [h]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _).inter
    (MeasurableSet.const _)

private noncomputable def siteWeight (B : Finset Site) (x : Site) : ℝ≥0∞ :=
  if x ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0

private theorem tsum_siteWeight (B : Finset Site) (hB : B.Nonempty) :
    ∑' x, siteWeight B x = 1 := by
  rw [show siteWeight B = (B : Set Site).indicator (fun _ => (B.card : ℝ≥0∞)⁻¹) by
      funext x
      simp [siteWeight, Set.indicator_apply],
    ← tsum_subtype, ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.mul_inv_cancel]
  · exact_mod_cast hB.card_ne_zero
  · exact ENNReal.natCast_ne_top _

noncomputable def mass {r : ℕ} (L : ℕ) (β : ℝ≥0)
    (j : Fin r) (W : Tuple r → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A, percolationMeasure L β (tupleEvent A) * (siteWeight (A j) 0 * W A)

private theorem lintegral_tuple_sum {r : ℕ} (L : ℕ) (β : ℝ≥0)
    (W : Tuple r → ℝ≥0∞) :
    (∫⁻ ω, ∑' A, (tupleEvent A).indicator (fun _ => W A) ω ∂percolationMeasure L β) =
      ∑' A, percolationMeasure L β (tupleEvent A) * W A := by
  rw [lintegral_tsum fun A => (measurable_const.indicator (measurable_tupleEvent A)).aemeasurable]
  exact tsum_congr fun A => by rw [lintegral_indicator_const (measurable_tupleEvent A), mul_comm]

theorem mass_eq_rootBracket {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0)
    (W : Tuple r → ℝ≥0∞) :
    mass L β 0 W = rootBracket L β (fun ω K =>
      ∑' A : {A : Tuple r // (fun j => (A j : Set Site)) ∈ cycleTuples r ω K}, W A.val) := by
  rw [mass, ← lintegral_tuple_sum, rootBracket]
  apply lintegral_congr
  intro ω
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  let S : Set (Tuple r) := {A | (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)}
  change _ = ∑' A : S, W A.val * _
  rw [tsum_subtype S (fun A : Tuple r => W A * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)]
  apply tsum_congr
  intro A
  have hm : ω ∈ tupleEvent A ∧ 0 ∈ A 0 ↔ A ∈ S := by
    constructor
    · rintro ⟨h, h0⟩
      obtain ⟨x, hx⟩ := h.1 0
      have h0' : (0 : Site) ∈ cluster ω x := hx ▸ (Finset.mem_coe.mpr h0)
      exact ⟨h.1, h.2, hx.symm.trans (cluster_eq_of_mem h0').symm⟩
    · rintro ⟨h, hinj, h0⟩
      change (A 0 : Set Site) = cluster ω 0 at h0
      exact ⟨⟨h, hinj⟩, Finset.mem_coe.mp (h0.symm ▸ mem_cluster_self ω 0)⟩
  by_cases hA : ω ∈ tupleEvent A
  · by_cases h0 : (0 : Site) ∈ A 0
    · have he := hm.mp ⟨hA, h0⟩
      have hc : (A 0 : Set Site) = cluster ω 0 := he.2.2
      simp only [Set.indicator_of_mem hA, Set.indicator_of_mem he, siteWeight, h0, ite_true,
        ← hc, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, mul_comm]
    · rw [Set.indicator_of_mem hA, Set.indicator_of_notMem (fun h => h0 (hm.mpr h).2)]
      simp [siteWeight, h0]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (fun h => hA (hm.mpr h).1)]

private def shiftTuple {r : ℕ} (z : Site) : Equiv.Perm (Tuple r) :=
  Equiv.piCongrRight fun _ => (Equiv.addRight z).finsetCongr

private theorem shiftTuple_apply {r : ℕ} (z : Site) (A : Tuple r) (j : Fin r) :
    shiftTuple z A j = (A j).image (· + z) := by
  simp [shiftTuple, Equiv.finsetCongr, Finset.map_eq_image]

private theorem mem_tupleEvent_shift {r : ℕ} (ω : Bond → Bool) (z : Site) (A : Tuple r) :
    shiftConfig z ω ∈ tupleEvent (shiftTuple z A) ↔ ω ∈ tupleEvent A := by
  have hInject := (add_left_injective z : Function.Injective (fun x : Site => x + z)).image_injective
  have h (B : Set Site) : (· + z) '' B ∈ clusters (shiftConfig z ω) ↔ B ∈ clusters ω := by
    change (∃ x, cluster (shiftConfig z ω) x = (· + z) '' B) ↔ ∃ x, cluster ω x = B
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (Equiv.addRight z).surjective x
      exact ⟨y, hInject (by simpa only [Equiv.coe_addRight, cluster_shiftConfig] using hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x + z, by rw [cluster_shiftConfig, hx]⟩
  simp only [tupleEvent, Set.mem_ofPred_eq, shiftTuple_apply, Finset.coe_image, h]
  exact and_congr_right fun _ => hInject.of_comp_iff _

private theorem siteWeight_shift (B : Finset Site) (x z : Site) :
    siteWeight (B.image (· + z)) (x + z) = siteWeight B x := by
  have hm : x + z ∈ B.image (· + z) ↔ x ∈ B := by simp
  simp only [siteWeight, Finset.card_image_of_injective B (add_left_injective z), hm]

private theorem mass_reroot {r : ℕ} (L : ℕ) (β : ℝ≥0) (i j : Fin r)
    (W : Tuple r → ℝ≥0∞) (hW : ∀ z A, W (shiftTuple z A) = W A) :
    mass L β i W = mass L β j W := by
  let tr (x y : Site) (ω : Bond → Bool) := ∑' A : Tuple r,
    (tupleEvent A).indicator (fun _ => siteWeight (A i) x * siteWeight (A j) y * W A) ω
  have hm (x y : Site) : Measurable (tr x y) :=
    Measurable.tsum fun A => measurable_const.indicator (measurable_tupleEvent A)
  have hs (x y z : Site) (ω : Bond → Bool) :
      tr (x + z) (y + z) (shiftConfig z ω) = tr x y ω := by
    unfold tr
    rw [← (shiftTuple z).tsum_eq]
    apply tsum_congr
    intro A
    simp only [Set.indicator_apply, mem_tupleEvent_shift, hW, shiftTuple_apply, siteWeight_shift]
  have htransport : (∫⁻ ω, ∑' y, tr 0 y ω ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, tr x 0 ω ∂percolationMeasure L β := by
    rw [lintegral_tsum (fun y => (hm 0 y).aemeasurable),
      lintegral_tsum (fun x => (hm x 0).aemeasurable),
      ← (Equiv.neg Site).tsum_eq (fun x => ∫⁻ ω, tr x 0 ω ∂percolationMeasure L β)]
    refine tsum_congr fun y => ?_
    calc
      _ = ∫⁻ ω, tr (-y) 0 (shiftConfig (-y) ω) ∂percolationMeasure L β := by
        apply lintegral_congr
        intro ω
        simpa only [zero_add, add_neg_cancel, Equiv.neg_apply] using (hs 0 y (-y) ω).symm
      _ = _ := (measurePreserving_shiftConfig L β (-y)).lintegral_comp_emb
        (shiftConfig (-y)).measurableEmbedding _
  have hnonempty (A : Tuple r) (ω : Bond → Bool) (hA : ω ∈ tupleEvent A) (k : Fin r) :
      (A k).Nonempty := by
    obtain ⟨x, hx⟩ := hA.1 k
    exact ⟨x, Finset.mem_coe.mp (hx.symm ▸ mem_cluster_self ω x)⟩
  have hrow (ω : Bond → Bool) :
      (∑' y, tr 0 y ω) =
        ∑' A, (tupleEvent A).indicator (fun _ => siteWeight (A i) 0 * W A) ω := by
    unfold tr
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    by_cases hA : ω ∈ tupleEvent A
    · simp only [Set.indicator_of_mem hA, mul_right_comm (siteWeight (A i) 0),
        ENNReal.tsum_mul_left, tsum_siteWeight _ (hnonempty A ω hA j), mul_one]
    · simp [Set.indicator_of_notMem hA]
  have hcol (ω : Bond → Bool) :
      (∑' x, tr x 0 ω) =
        ∑' A, (tupleEvent A).indicator (fun _ => siteWeight (A j) 0 * W A) ω := by
    unfold tr
    rw [tsum_comm]
    refine tsum_congr fun A => ?_
    by_cases hA : ω ∈ tupleEvent A
    · simp only [Set.indicator_of_mem hA, mul_assoc, ENNReal.tsum_mul_right,
        tsum_siteWeight _ (hnonempty A ω hA i), one_mul]
    · simp [Set.indicator_of_notMem hA]
  simpa only [hrow, hcol, lintegral_tuple_sum, mass] using htransport

private theorem mass_add {r : ℕ} (L : ℕ) (β : ℝ≥0) (j : Fin r)
    (W V : Tuple r → ℝ≥0∞) :
    mass L β j (fun A => W A + V A) = mass L β j W + mass L β j V := by
  simp only [mass, mul_add, tsum_add]

private theorem mass_mul {r : ℕ} (L : ℕ) (β : ℝ≥0) (j : Fin r)
    (w : ℝ≥0∞) (W : Tuple r → ℝ≥0∞) :
    mass L β j (fun A => w * W A) = w * mass L β j W := by
  simp only [mass, mul_left_comm (siteWeight _ _), mul_left_comm _ w, ENNReal.tsum_mul_left]

private theorem mass_sum {α : Type*} {r : ℕ} (L : ℕ) (β : ℝ≥0) (j : Fin r)
    (S : Finset α) (W : α → Tuple r → ℝ≥0∞) :
    mass L β j (fun A => ∑ k ∈ S, W k A) = ∑ k ∈ S, mass L β j (W k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | insert k S hk ih => simp only [Finset.sum_insert hk, mass_add, ih]

private def rotate {r : ℕ} [NeZero r] (j : Fin r) : Equiv.Perm (Fin r) := Equiv.addRight j

private theorem mass_rotate {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0) (j : Fin r)
    (W V : Tuple r → ℝ≥0∞) (hW : ∀ z A, W (shiftTuple z A) = W A)
    (hV : ∀ A, V (A ∘ rotate j) = W A) :
    mass L β 0 W = mass L β 0 V := by
  rw [mass_reroot L β 0 j W hW, mass, mass]
  let e : Equiv.Perm (Tuple r) := (rotate j).symm.arrowCongr (Equiv.refl _)
  have he (A : Tuple r) : e A = A ∘ rotate j := by
    funext k
    simp [e, Equiv.arrowCongr_apply]
  have hEvent (A : Tuple r) : tupleEvent (A ∘ rotate j) = tupleEvent A := by
    ext ω
    change ((∀ k, (A (rotate j k) : Set Site) ∈ clusters ω) ∧
      Function.Injective ((fun k => (A k : Set Site)) ∘ rotate j)) ↔
      (∀ k, (A k : Set Site) ∈ clusters ω) ∧ Function.Injective (fun k => (A k : Set Site))
    constructor
    · rintro ⟨h, h'⟩
      constructor
      · intro k
        obtain ⟨l, rfl⟩ := (rotate j).surjective k
        exact h l
      · intro k l hkl
        obtain ⟨k', rfl⟩ := (rotate j).surjective k
        obtain ⟨l', rfl⟩ := (rotate j).surjective l
        exact congrArg (rotate j) (h' hkl)
    · rintro ⟨h, h'⟩
      exact ⟨fun k => h (rotate j k), h'.comp (rotate j).injective⟩
  rw [← e.tsum_eq (fun A => percolationMeasure L β (tupleEvent A) * (siteWeight (A 0) 0 * V A))]
  refine tsum_congr fun A => ?_
  rw [he, hEvent, hV]
  simp [Function.comp_apply, rotate]

@[expose] noncomputable def markedWeight {r : ℕ} (L : ℕ) (a : Fin r → ℕ) (A : Tuple r) : ℝ≥0∞ :=
  cycleWeight L (fun j => (A j : Set Site)) * (∏ j, ((A j).card : ℝ≥0∞) ^ a j)

theorem markedWeight_toReal {r : ℕ} (L : ℕ) (a : Fin r → ℕ) (A : Tuple r) :
    (markedWeight L a A).toReal = (cycleWeight L (fun j => (A j : Set Site))).toReal *
      (∏ j, ((A j).card : ℝ) ^ a j) := by
  simp [markedWeight, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow]

private theorem markedWeight_rotate {r : ℕ} [NeZero r] (j : Fin r)
    (L : ℕ) (a : Fin r → ℕ) (A : Tuple r) :
    markedWeight L (a ∘ rotate j) (A ∘ rotate j) = markedWeight L a A := by
  unfold markedWeight cycleWeight
  congr 1
  · have h (k : Fin r) : rotate j (finRotate r k) = finRotate r (rotate j k) := by
      simp only [finRotate_apply, rotate, Equiv.coe_addRight]
      abel
    simpa only [Function.comp_apply, h] using
      Equiv.prod_comp (rotate j) (fun k => mergeRate L (A k) (A (finRotate r k)))
  · exact Equiv.prod_comp (rotate j) (fun k => ((A k).card : ℝ≥0∞) ^ a k)

private theorem markedWeight_shift {r : ℕ} (L : ℕ) (a : Fin r → ℕ) (A : Tuple r) (z : Site) :
    markedWeight L a (shiftTuple z A) = markedWeight L a A := by
  simp only [markedWeight, cycleWeight, shiftTuple_apply, Finset.coe_image,
    Auxiliary45.mergeRate_shift, Finset.card_image_of_injective _ (add_left_injective z)]

private theorem union_rotate {r : ℕ} [NeZero r] (j : Fin r) (A : Tuple r) :
    otherClustersUnion (A ∘ rotate j) 0 = otherClustersUnion A j := by
  classical
  ext x
  simp only [otherClustersUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  have h0 : rotate j 0 = j := by simp [rotate]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨rotate j k, fun h => hk ((rotate j).injective (h.trans h0.symm)), hx⟩
  · rintro ⟨k, hk, hx⟩
    obtain ⟨l, rfl⟩ := (rotate j).surjective k
    exact ⟨l, fun h => hk (h ▸ h0), hx⟩

private theorem union_shift {r : ℕ} (A : Tuple r) (j : Fin r) (z : Site) :
    otherClustersUnion (shiftTuple z A) j = (otherClustersUnion A j).image (· + z) := by
  classical
  ext x
  simp only [otherClustersUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, shiftTuple_apply, Finset.mem_image]
  aesop

private theorem attachRate_shift (L : ℕ) (β : ℝ≥0) (m : ℕ) (A : Finset Site) (z : Site) :
    attachRate L β m (A.image (· + z)) = attachRate L β m A := by
  have hm (x : Site) : x + z ∈ A.image (· + z) ↔ x ∈ A := by simp
  let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A)
    (q := fun x => x ∉ A.image (· + z)) (fun x => (not_congr (hm x)).symm)
  have h : attachMoment L β (A.image (· + z)) m = attachMoment L β A m := by
    unfold attachMoment
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    change ENNReal.ofReal (attachWeight L (A.image (· + z)) ((x : Site) + z)) *
      offMoment L β (A.image (· + z)) m ((x : Site) + z) = _
    rw [Auxiliary276.attachWeight_image, Auxiliary276.offMoment_image]
  simp only [attachRate, h, Finset.card_image_of_injective _ (add_left_injective z)]

private theorem contactLoss_shift (L : ℕ) (β : ℝ≥0) (m : ℕ) (A B : Finset Site) (z : Site) :
    contactLoss L β m (A.image (· + z)) (B.image (· + z)) = contactLoss L β m A B := by
  unfold contactLoss contactLossNum
  rw [Finset.card_image_of_injective _ (add_left_injective z)]
  congr 1
  rw [← (Equiv.addRight z).tsum_eq]
  exact tsum_congr fun x => by
    simp only [Equiv.coe_addRight, Auxiliary276.attachWeight_image, ← Finset.image_union, Auxiliary276.offMoment_image]

private theorem contactLoss_nonneg {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) (A B : Finset Site) :
    0 ≤ contactLoss L β m A B := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := flowG_nonneg hb
  have hχ := (chiReal_pos hb).le
  have hζ : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal hb)
  apply div_nonneg _ (by positivity)
  unfold contactLossNum
  apply tsum_nonneg
  intro x
  have hmono : offMoment L β (A ∪ B) m x ≤ offMoment L β A m x := by
    apply lintegral_mono
    intro ω
    have hs : clusterOff (A ∪ B) ω x ⊆ clusterOff A ω x := by
      intro y hy
      refine ⟨fun hx => hy.1 (Finset.mem_union_left B hx), ?_⟩
      apply isUpperSet_connection x y _ hy.2
      intro e
      by_cases he : ∃ a ∈ A, a ∈ e.1
      · have he' : ∃ a ∈ A ∪ B, a ∈ e.1 := by
          obtain ⟨a, ha, h⟩ := he
          exact ⟨a, Finset.mem_union_left B ha, h⟩
        simp only [closeAt, he, he', ite_true, le_refl]
      · change closeAt (A ∪ B) ω e ≤ closeAt A ω e
        simp only [closeAt, he, ite_false]
        split
        · exact Bool.false_le _
        · exact le_rfl
    exact pow_le_pow_left' (ENat.toENNReal_le.mpr (Set.encard_mono hs)) m
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _)
    (sub_nonneg.mpr (ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hβ A m x).ne hmono))

@[expose] noncomputable def residualBound (L : ℕ) (β : ℝ≥0) (m : ℕ) (A B : Finset Site) : ℝ :=
  |attachRate L β m A - volumeBiasedReal L β (finLift (attachRate L β m))| + contactLoss L β m A B

private theorem abs_contactResidual_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) (A B : Finset Site) :
    |contactResidual L β m A B| ≤ residualBound L β m A B := by
  unfold contactResidual residualBound
  rw [sub_eq_add_neg]
  exact (abs_add_le ..).trans_eq (by rw [abs_neg, abs_of_nonneg (contactLoss_nonneg hβ m A B)])

@[expose] noncomputable def residualTerm {r : ℕ} (L : ℕ) (β : ℝ≥0) (a : Fin r → ℕ)
    (m : ℕ) (j : Fin r) (A : Tuple r) : ℝ≥0∞ :=
  markedWeight L a A * ENNReal.ofReal (residualBound L β m (A j) (otherClustersUnion A j))

@[expose] noncomputable def chordTerm {r : ℕ} (L : ℕ) (a : Fin r → ℕ)
    (j k : Fin r) (A : Tuple r) : ℝ≥0∞ :=
  markedWeight L a A * mergeRate L (A j) (A k)

private theorem residualTerm_rotate {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0) (a : Fin r → ℕ)
    (m : ℕ) (j : Fin r) :
    mass L β 0 (residualTerm L β a m j) =
      mass L β 0 (residualTerm L β (a ∘ rotate j) m 0) := by
  apply mass_rotate L β j
  · intro z A
    simp only [residualTerm, markedWeight_shift, union_shift, shiftTuple_apply,
      residualBound, attachRate_shift, contactLoss_shift]
  · intro A
    rw [residualTerm, markedWeight_rotate, union_rotate, residualTerm]
    simp [Function.comp_apply, rotate]

private theorem chordTerm_rotate {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0) (a : Fin r → ℕ)
    (i j k : Fin r) :
    mass L β 0 (chordTerm L a j k) =
      mass L β 0 (chordTerm L (a ∘ rotate i) ((rotate i).symm j) ((rotate i).symm k)) := by
  apply mass_rotate L β i
  · intro z A
    simp only [chordTerm, markedWeight_shift, shiftTuple_apply, Finset.coe_image, Auxiliary45.mergeRate_shift]
  · intro A
    simp only [chordTerm, markedWeight_rotate, Function.comp_apply, Equiv.apply_symm_apply]

@[expose] def spread {r : ℕ} (l : List (Fin r)) : Prop :=
  ∃ i ∈ l, ∃ j ∈ l, i ≠ j

private theorem exists_other_mark {r : ℕ} {l : List (Fin r)} (h : spread l) (j : Fin r) :
    ∃ i ∈ l, i ≠ j := by
  obtain ⟨i, hi, k, hk, hik⟩ := h
  by_cases hij : i = j
  · exact ⟨k, hk, fun hkj => hik (hij.trans hkj.symm)⟩
  · exact ⟨i, hi, hij⟩

@[expose] noncomputable def markScale (L : ℕ) (β : ℝ≥0) (n : ℕ) : ℝ :=
  if n = 3 then zetaReal L β else 1

private theorem root_marks {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0) {l : List (Fin r)}
    (hl : l.length = 2 ∨ l.length = 3) (hs : spread l) {j : Fin r} (hj : j ∈ l) :
    ∃ (i : Fin r), i ≠ 0 ∧ ∃ extra : Option (Fin r),
      markVector l ∘ rotate j = extra.elim (markVector [0, i]) (fun k => markVector [0, i, k]) ∧
      (if extra.isSome then zetaReal L β else 1) = markScale L β l.length := by
  classical
  obtain ⟨k, hk, hkj⟩ := exists_other_mark hs j
  have hp := List.perm_cons_erase hj
  have hk' : k ∈ l.erase j := by simpa [hkj] using hp.mem_iff.mp hk
  let t := (l.erase j).erase k
  have ht : l.Perm (j :: k :: t) := hp.trans (.cons j (List.perm_cons_erase hk'))
  have hlen : l.length = t.length + 2 := ht.length_eq
  let e := rotate j
  have he0 : e 0 = j := by simp [e, rotate]
  have hj0 : e.symm j = 0 := e.symm_apply_eq.mpr he0.symm
  have hk0 : e.symm k ≠ 0 := fun h => hkj ((e.symm_apply_eq.mp h).trans he0)
  have hmap : markVector l ∘ e = markVector ((j :: k :: t).map e.symm) := by
    funext u
    have hc := (ht.map e.symm).count_eq u
    have he := List.count_map_of_injective l e.symm e.symm.injective (e u)
    rw [e.symm_apply_apply] at he
    exact he.symm.trans hc
  rcases hl with hn | hn
  · have hnil : t = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨e.symm k, hk0, none, by simpa [hnil, hj0] using hmap, by simp [markScale, hn]⟩
  · obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp (show t.length = 1 by omega)
    exact ⟨e.symm k, hk0, some (e.symm v), by simpa [hv, hj0] using hmap, by simp [markScale, hn]⟩

private theorem count_cons_erase {r : ℕ} {l : List (Fin r)} {j : Fin r}
    (hj : j ∈ l) (k : Fin r) :
    markVector l k = markVector (l.erase j) k + if k = j then 1 else 0 := by
  have h := (List.perm_cons_erase hj).count_eq k
  by_cases hkj : k = j
  · simpa [markVector, List.count_cons, hkj] using h
  · simpa only [markVector, List.count_cons_of_ne (Ne.symm hkj), hkj, ite_false,
      add_zero] using h

private theorem erase_double {r : ℕ} {l : List (Fin r)}
    (hl : l.length = 2 ∨ l.length = 3) (hs : spread l) {j : Fin r} (hj : markVector l j = 2) :
    l.length = 3 ∧ (l.erase j).length = 2 ∧ spread (l.erase j) ∧ j ∈ l.erase j := by
  have hjmem : j ∈ l := List.count_pos_iff.mp (by change 0 < markVector l j; omega)
  have hcount := count_cons_erase hjmem j
  simp only [ite_true] at hcount
  have hj' : j ∈ l.erase j := List.count_pos_iff.mp (by
    change 0 < markVector (l.erase j) j
    omega)
  obtain ⟨k, hk, hkj⟩ := exists_other_mark hs j
  have hk' : k ∈ l.erase j := by
    simpa [hkj] using (List.perm_cons_erase hjmem).mem_iff.mp hk
  have hn := (List.perm_cons_erase hjmem).length_eq
  have hn' := (List.perm_cons_erase hj').length_eq
  have hk'' : k ∈ (l.erase j).erase j := by
    simpa [hkj] using (List.perm_cons_erase hj').mem_iff.mp hk'
  have := List.length_pos_of_mem hk''
  simp only [List.length_cons] at hn hn'
  exact ⟨by omega, by omega, ⟨k, hk', j, hj', hkj⟩, hj'⟩

private theorem markedWeight_erase {r : ℕ} (L : ℕ) {l : List (Fin r)} {j : Fin r}
    (hj : j ∈ l) (A : Tuple r) :
    markedWeight L (markVector l) A =
      ((A j).card : ℝ≥0∞) * markedWeight L (markVector (l.erase j)) A := by
  unfold markedWeight
  simp_rw [count_cons_erase hj, pow_add, Finset.prod_mul_distrib]
  rw [show (∏ k : Fin r, ((A k).card : ℝ≥0∞) ^ (if k = j then 1 else 0)) = (A j).card by
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp]
  ac_rfl

@[expose] noncomputable def signedTerm {r : ℕ} (L : ℕ) (β : ℝ≥0) (a : Fin r → ℕ)
    (A : Tuple r) : ℝ :=
  (markedWeight L a A).toReal *
    (flowG L β * chiReal L β * (∑ j,
      ((a j : ℝ) * contactResidual L β 1 (A j) (otherClustersUnion A j) +
        if a j = 2 then zetaReal L β / (A j).card * contactResidual L β 2 (A j)
          (otherClustersUnion A j) else 0)) -
      ∑ j : Fin r, ∑ k : Fin r, if j < k then (mergeRate L (A j) (A k)).toReal else 0)

private theorem abs_rootBracket_le_mass {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0)
    (F : Tuple r → ℝ) (W : Tuple r → ℝ≥0∞) (hW : mass L β 0 W < ⊤)
    (hFW : ∀ A, (∀ j, (A j).Nonempty) → ‖F A‖ₑ ≤ W A)
    (hint : Integrable (fun ω =>
      (∑' A : {A : Tuple r // (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)},
        F A.val) / ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β)) :
    |rootBracketReal L β (fun ω K =>
      ∑' A : {A : Tuple r // (fun j => (A j : Set Site)) ∈ cycleTuples r ω K}, F A.val)| ≤
      (mass L β 0 W).toReal := by
  have h := norm_integral_le_integral_norm (μ := percolationMeasure L β) (fun ω =>
    (∑' A : {A : Tuple r // (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)},
      F A.val) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
  rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable, Real.norm_eq_abs] at h
  refine h.trans (ENNReal.toReal_mono hW.ne ?_)
  rw [mass_eq_rootBracket, rootBracket]
  apply lintegral_mono
  intro ω
  dsimp only
  simp only [div_eq_mul_inv, eNorm_mul]
  apply mul_le_mul'
  · refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun A => hFW A.val ?_)
    intro j
    obtain ⟨x, hx⟩ := A.property.1 j
    change cluster ω x = (A.val j : Set Site) at hx
    exact ⟨x, Finset.mem_coe.mp (hx ▸ mem_cluster_self ω x)⟩
  · rw [← ENNReal.toReal_inv, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le

private noncomputable def linearEnvelope {r : ℕ} (L : ℕ) (β : ℝ≥0) (l : List (Fin r))
    (j : Fin r) (A : Tuple r) : ℝ≥0∞ :=
  (markVector l j : ℝ≥0∞) * residualTerm L β (markVector l) 1 j A

private noncomputable def squareEnvelope {r : ℕ} (L : ℕ) (β : ℝ≥0) (l : List (Fin r))
    (j : Fin r) (A : Tuple r) : ℝ≥0∞ :=
  if markVector l j = 2 then
    ENNReal.ofReal (zetaReal L β) * residualTerm L β (markVector (l.erase j)) 2 j A
  else 0

private noncomputable def chordEnvelope {r : ℕ} (L : ℕ) (a : Fin r → ℕ)
    (j k : Fin r) (A : Tuple r) : ℝ≥0∞ :=
  if j < k then chordTerm L a j k A else 0

private noncomputable def envelope {r : ℕ} (L : ℕ) (β : ℝ≥0) (l : List (Fin r))
    (A : Tuple r) : ℝ≥0∞ :=
  ENNReal.ofReal (flowG L β * chiReal L β) *
      (∑ j, (linearEnvelope L β l j A + squareEnvelope L β l j A)) +
    ∑ j, ∑ k, chordEnvelope L (markVector l) j k A

private theorem signedTerm_le {r : ℕ} {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hclock : 0 ≤ flowG L β * chiReal L β)
    (hζ : 0 ≤ zetaReal L β) (l : List (Fin r)) (A : Tuple r) (hA : ∀ j, (A j).Nonempty) :
    ‖signedTerm L β (markVector l) A‖ₑ ≤ envelope L β l A := by
  let a := markVector l
  let w := (markedWeight L a A).toReal
  let g := flowG L β * chiReal L β
  let x (j : Fin r) := (a j : ℝ) * contactResidual L β 1 (A j) (otherClustersUnion A j)
  let y (j : Fin r) := if a j = 2 then zetaReal L β / (A j).card *
    contactResidual L β 2 (A j) (otherClustersUnion A j) else 0
  let z (j k : Fin r) := if j < k then (mergeRate L (A j) (A k)).toReal else 0
  change ‖w * (g * (∑ j, (x j + y j)) - ∑ j, ∑ k, z j k)‖ₑ ≤ _
  rw [show w * (g * (∑ j, (x j + y j)) - ∑ j, ∑ k, z j k) =
      g * (∑ j, (w * x j + w * y j)) - ∑ j, ∑ k, w * z j k by
    rw [mul_sub, mul_left_comm w g]
    simp only [Finset.mul_sum, mul_add]]
  apply eNorm_sub_le.trans
  unfold envelope
  refine add_le_add ?_ ?_
  · rw [eNorm_mul, Real.eNorm_eq_ofReal hclock]
    refine mul_le_mul_right ((eNorm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)) _
    refine (eNorm_add_le ..).trans (add_le_add ?_ ?_)
    · simp only [x, eNorm_mul, Real.eNorm_eq_ofReal (show 0 ≤ w from ENNReal.toReal_nonneg),
        Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Real.eNorm_eq_ofReal_abs,
        linearEnvelope, residualTerm]
      rw [← mul_assoc, mul_comm (ENNReal.ofReal w), mul_assoc]
      exact mul_le_mul_right (mul_le_mul' ENNReal.ofReal_toReal_le
        (ENNReal.ofReal_le_ofReal (abs_contactResidual_le hβ 1 _ _))) _
    · by_cases hj : a j = 2
      · have hm : j ∈ l := List.count_pos_iff.mp (by change 0 < a j; omega)
        have hcard : (0 : ℝ) < (A j).card := by exact_mod_cast (hA j).card_pos
        have hw : w = (A j).card * (markedWeight L (markVector (l.erase j)) A).toReal := by
          simp only [w, a, markedWeight_erase L hm, ENNReal.toReal_mul, ENNReal.toReal_natCast]
        rw [show w * y j = zetaReal L β *
            ((markedWeight L (markVector (l.erase j)) A).toReal *
              contactResidual L β 2 (A j) (otherClustersUnion A j)) by
          simp only [y, hj, ite_true, hw]
          field_simp]
        simp only [squareEnvelope, show markVector l j = 2 from hj, ite_true, residualTerm,
          eNorm_mul, Real.eNorm_eq_ofReal hζ, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          Real.eNorm_eq_ofReal_abs]
        gcongr
        · exact ENNReal.ofReal_toReal_le
        · exact abs_contactResidual_le hβ 2 _ _
      · simp [y, hj, squareEnvelope, a] at *
  · refine (eNorm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
      (eNorm_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_))
    by_cases hjk : j < k
    · simp only [z, w, hjk, ite_true, eNorm_mul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        chordEnvelope, chordTerm]
      exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    · simp [z, chordEnvelope, hjk]

@[expose] noncomputable def cycleRemainder {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0)
    (a : Fin r → ℕ) : ℝ :=
  rootBracketReal L β fun ω K =>
    ∑' A : {A : Tuple r // (fun j => (A j : Set Site)) ∈ cycleTuples r ω K},
      signedTerm L β a A.val

@[expose] def seedMarks {r : ℕ} [NeZero r] (i : Fin r) (extra : Option (Fin r)) : Fin r → ℕ :=
  extra.elim (markVector [0, i]) (fun k => markVector [0, i, k])

@[expose] noncomputable def seedNorm (L : ℕ) (β : ℝ≥0) (r : ℕ) (extra : Option (Fin r)) : ℝ :=
  cycleUnitU L β r * (if extra.isSome then zetaReal L β else 1)

theorem signed_remainder_bound {r : ℕ} [NeZero r] {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β * chiReal L β)
    (hU : 0 < cycleUnitU L β r) (hζ : 0 < zetaReal L β) {B : ℝ} (hB : 0 ≤ B)
    (hres : ∀ (i : Fin r), i ≠ 0 → ∀ extra m, m = 1 ∨ m = 2 →
      mass L β 0 (residualTerm L β (seedMarks i extra) m 0) ≤
        ENNReal.ofReal (seedNorm L β r extra * B))
    (hchord : ∀ (i : Fin r), i ≠ 0 → ∀ extra (j k : Fin r), j ≠ k →
      mass L β 0 (chordTerm L (seedMarks i extra) j k) ≤
        ENNReal.ofReal (flowG L β * chiReal L β * seedNorm L β r extra * B))
    (l : List (Fin r)) (hl : l.length = 2 ∨ l.length = 3) (hs : spread l)
    (hint : Integrable (fun ω =>
      (∑' A : {A : Tuple r // (fun j => (A j : Set Site)) ∈ cycleTuples r ω (cluster ω 0)},
        signedTerm L β (markVector l) A.val) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β)) :
    |cycleRemainder L β (markVector l)| /
        (flowG L β * chiReal L β * cycleUnitU L β r * markScale L β l.length) ≤
      ((l.length : ℝ) + r + (r : ℝ) * r) * B := by
  let g := flowG L β * chiReal L β
  let U := cycleUnitU L β r
  let v := markScale L β l.length
  let N := ENNReal.ofReal (U * v * B)
  let G := ENNReal.ofReal g
  have hv : 0 < v := by unfold v markScale; split <;> positivity
  have hroot (p : List (Fin r)) (hp : p.length = 2 ∨ p.length = 3) (hsp : spread p)
      (j : Fin r) (hj : j ∈ p) (m : ℕ) (hm : m = 1 ∨ m = 2) :
      mass L β 0 (residualTerm L β (markVector p) m j) ≤
        ENNReal.ofReal (U * markScale L β p.length * B) := by
    obtain ⟨i, hi, extra, ha, hs'⟩ := root_marks L β hp hsp hj
    rw [residualTerm_rotate, ha]
    simpa only [seedNorm, seedMarks, hs', U] using hres i hi extra m hm
  have hlin (j : Fin r) : mass L β 0 (linearEnvelope L β l j) ≤
      (markVector l j : ℝ≥0∞) * N := by
    unfold linearEnvelope
    rw [mass_mul]
    by_cases hj : j ∈ l
    · exact mul_le_mul_right (hroot l hl hs j hj 1 (Or.inl rfl)) _
    · have hzero : markVector l j = 0 := List.count_eq_zero.mpr hj
      simp [hzero]
  have hsq (j : Fin r) : mass L β 0 (squareEnvelope L β l j) ≤ N := by
    unfold squareEnvelope
    by_cases hj : markVector l j = 2
    · obtain ⟨h3, h2, hs', hj'⟩ := erase_double hl hs hj
      simp only [hj, ite_true, mass_mul]
      have h := hroot (l.erase j) (Or.inl h2) hs' j hj' 2 (Or.inr rfl)
      calc
        _ ≤ ENNReal.ofReal (zetaReal L β) * ENNReal.ofReal (U * B) := by
          simpa [markScale, h2] using mul_le_mul_right h (ENNReal.ofReal (zetaReal L β))
        _ = N := by
          rw [← ENNReal.ofReal_mul hζ.le]
          unfold N v markScale
          rw [ite_eq_left h3]
          congr 1
          ring
    · simp [hj, mass]
  have hch (j k : Fin r) : mass L β 0 (chordEnvelope L (markVector l) j k) ≤ G * N := by
    unfold chordEnvelope
    by_cases hjk : j < k
    · have hs'' := hs
      obtain ⟨u, hu, -, -, -⟩ := hs''
      obtain ⟨i, hi, extra, ha, hs'⟩ := root_marks L β hl hs hu
      simp only [hjk, ite_true, chordTerm_rotate L β (markVector l) u, ha]
      have h := hchord i hi extra ((rotate u).symm j) ((rotate u).symm k)
        (fun he => hjk.ne ((rotate u).symm.injective he))
      unfold G N
      rw [← ENNReal.ofReal_mul hg.le]
      simpa only [seedNorm, seedMarks, hs', g, U, v, mul_assoc] using h
    · simp [hjk, mass]
  have hM : mass L β 0 (envelope L β l) ≤
      ENNReal.ofReal (((l.length : ℝ) + r + (r : ℝ) * r) * (g * U * v * B)) := calc
    _ ≤ G * (∑ j : Fin r, ((markVector l j : ℝ≥0∞) * N + N)) +
      ∑ _j : Fin r, ∑ _k : Fin r, G * N := by
        unfold envelope
        simp only [mass_add, mass_mul, mass_sum]
        exact add_le_add (mul_le_mul_right (Finset.sum_le_sum fun j _ => add_le_add (hlin j) (hsq j)) _)
          (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hch j k)
    _ = _ := by
      have hh : (∑ _j : Fin r, ∑ _k : Fin r, G * N) = (r : ℝ≥0∞) * r * G * N := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hh]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, sum_markVector,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show G * ((l.length : ℝ≥0∞) * N + (r : ℝ≥0∞) * N) +
          (r : ℝ≥0∞) * r * G * N =
          ((l.length : ℝ≥0∞) + r + (r : ℝ≥0∞) * r) * (G * N) by ring]
      rw [← ENNReal.ofReal_natCast l.length, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg r), ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (l.length : ℝ) + r + (r : ℝ) * r)]
      congr 1
      ring
  have hMfin := hM.trans_lt ENNReal.ofReal_lt_top
  have h := abs_rootBracket_le_mass L β (signedTerm L β (markVector l)) (envelope L β l) hMfin
    (signedTerm_le hβ hg.le hζ.le l) hint
  have hval := h.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hM)
  change |cycleRemainder L β (markVector l)| / (g * U * v) ≤ _
  apply (div_le_iff₀ (by positivity : 0 < g * U * v)).2
  exact hval.trans (by
    change ((l.length : ℝ) + r + (r : ℝ) * r) * (g * U * v * B) ≤ _
    exact le_of_eq (by ring))

theorem mass_le_of_div_le {x : ℝ≥0∞} (hx : x < ⊤) {d b : ℝ}
    (hd : 0 < d) (h : x.toReal / d ≤ b) : x ≤ ENNReal.ofReal (d * b) := by
  rw [← ENNReal.ofReal_toReal hx.ne]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp h

@[expose] def SeedControl (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (B : ℝ) : Prop :=
  (∀ (i : Fin r), i ≠ 0 → ∀ extra m, m = 1 ∨ m = 2 →
    mass L β 0 (residualTerm L β (seedMarks i extra) m 0) ≤
      ENNReal.ofReal (seedNorm L β r extra * B)) ∧
  (∀ (i : Fin r), i ≠ 0 → ∀ extra (j k : Fin r), j ≠ k →
    mass L β 0 (chordTerm L (seedMarks i extra) j k) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * seedNorm L β r extra * B))

theorem spread_of_image {r : ℕ} (m : Fin 3 → Fin r)
    (hm : 2 ≤ (Finset.univ.image m).card) : spread (List.ofFn m) := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ.image m).card by omega)
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi hj
  exact ⟨i, List.mem_ofFn.mpr hi, j, List.mem_ofFn.mpr hj, hij⟩

end Auxiliary155

end Z6
