module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Foundations.RootedLaw
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.TwoPoint
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Proofs.AttachmentRateVolumeShellTail
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux2

/-!
# Scalar and volume loss contractions

We condition on the root cluster to separate the second cluster, then reroot the two attachment
sites for both losses.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary508

abbrev Site := Fin 6 → ℤ
open Auxiliary523 (conv_eq conv_assoc conv_mono tsum_conv)
open Classical

private abbrev Kernel := Site → ℝ≥0∞
private noncomputable abbrev J (L : ℕ) : Kernel := fun z => ENNReal.ofReal (interaction L z)

private theorem conv_comm (f g : Kernel) : f ⋆ᵣ₊ g = g ⋆ᵣ₊ f :=
  DiscreteConvolution.addRingConvolution_comm f g

private theorem ofReal_attachWeight (L : ℕ) (A : Finset Site) (x : Site) :
    ENNReal.ofReal (attachWeight L A x) = ∑ a ∈ A, J L (x - a) :=
  ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)

private noncomputable def contacts (L : ℕ) (A : Finset Site) (b : Kernel) : ℝ≥0∞ :=
  ∑' x : Site, ∑' y : Site,
    ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) * b (y - x)

private theorem contact_pair (L : ℕ) (b : Kernel) (a w : Site) :
    (∑' x : Site, ∑' y : Site, J L (x - a) * J L (y - w) * b (y - x)) =
      ((J L ⋆ᵣ₊ J L) ⋆ᵣ₊ b) (w - a) := by
  have hs : ∀ x : Site,
      (∑' y : Site, J L (y - w) * b (y - x)) = (b ⋆ᵣ₊ J L) (w - x) := by
    intro x
    rw [conv_eq, ← (Equiv.subRight x).symm.tsum_eq (fun y => J L (y - w) * b (y - x))]
    refine tsum_congr fun y => ?_
    simp only [Equiv.subRight_symm_apply, J, add_sub_cancel_right]
    rw [show w - x - y = -(y + x - w) by abel, Bridge.interaction_neg, mul_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, hs]
  have h := (Equiv.subRight a).tsum_eq
    (fun t => J L t * (b ⋆ᵣ₊ J L) (w - a - t))
  calc
    (∑' x : Site, J L (x - a) * (b ⋆ᵣ₊ J L) (w - x)) =
        (J L ⋆ᵣ₊ (b ⋆ᵣ₊ J L)) (w - a) := by
      rw [conv_eq, ← h]
      refine tsum_congr fun x => ?_
      simp only [Equiv.subRight_apply, show w - a - (x - a) = w - x by abel]
    _ = _ := by rw [conv_comm b (J L), ← conv_assoc]

private theorem contacts_eq (L : ℕ) (A : Finset Site) (b : Kernel) :
    contacts L A b = pairEnergySum ((J L ⋆ᵣ₊ J L) ⋆ᵣ₊ b) A := by
  unfold contacts pairEnergySum
  simp_rw [ofReal_attachWeight, Finset.sum_mul, Finset.mul_sum,
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.sum_mul, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_congr rfl fun w _ => contact_pair L b a w

private noncomputable def marked (L : ℕ) (β : ℝ≥0) (k : ℕ) (z : Site) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | z ∈ cluster ω 0}, ((cluster ω 0).encard : ℝ≥0∞) ^ k
    ∂percolationMeasure L β

private theorem marked_zero (L : ℕ) (β : ℝ≥0) : marked L β 0 = twoPoint L β := by
  funext z
  simp [marked, twoPoint]

private theorem marked_one (L : ℕ) (β : ℝ≥0) : marked L β 1 = volumeMarkedTwoPoint L β := by
  funext z
  simp [marked, volumeMarkedTwoPoint]

private theorem reroot_pairs {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (c : Kernel) :
    (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ k *
        (∑' w : cluster ω 0, ∑' a : cluster ω 0, c (w.val - a.val)) /
          ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) =
      (marked L β k ⋆ᵣ₊ c) 0 := by
  let F : Set Site × Site → ℝ≥0∞ := fun (A, w) =>
    ((A.encard : ℝ≥0∞) ^ k / (A.encard : ℝ≥0∞)) * ∑' a : A, c (w - a.val)
  have hF (A : Set Site) (w x : Site) : F ((· + x) '' A, w + x) = F (A, w) := by
    dsimp [F]
    rw [(add_left_injective x).encard_image A]
    congr 1
    rw [tsum_subtype ((· + x) '' A) (fun a => c (w + x - a)),
      tsum_subtype A (fun a => c (w - a)),
      ← (Equiv.addRight x).tsum_eq (((· + x) '' A).indicator (fun a => c (w + x - a)))]
    refine tsum_congr fun a => ?_
    simp [Set.indicator_apply, Set.image_add_right, add_sub_add_right_eq_sub]
  have hleft (ω : Bond → Bool) :
      (((cluster ω 0).encard : ℝ≥0∞) ^ k *
        (∑' w : cluster ω 0, ∑' a : cluster ω 0, c (w.val - a.val)) /
          ((cluster ω 0).encard : ℝ≥0∞)) =
      ∑' w : cluster ω 0, F (cluster ω 0, w) := by
    simp only [F, ENNReal.tsum_mul_left, div_eq_mul_inv]
    ac_rfl
  simp_rw [hleft]
  rw [lintegral_tsum_cluster_of_invariant hβ F hF]
  have hright : ∀ᵐ ω ∂percolationMeasure L β,
      ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0, 0) =
        ∑' a : Site, {η | a ∈ cluster η 0}.indicator
          (fun η => ((cluster η 0).encard : ℝ≥0∞) ^ k * c (0 - a)) ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have h0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    dsimp [F]
    rw [← mul_assoc, mul_comm ((cluster ω 0).encard : ℝ≥0∞), ENNReal.div_mul_cancel h0 hω,
      ← ENNReal.tsum_mul_left, tsum_subtype (cluster ω 0)
        (fun a => ((cluster ω 0).encard : ℝ≥0∞) ^ k * c (0 - a))]
    refine tsum_congr fun a => ?_
    simp [Set.indicator_apply]
  rw [lintegral_congr_ae hright, lintegral_tsum, conv_eq]
  · refine tsum_congr fun a => ?_
    rw [lintegral_indicator (measurableSet_mem_cluster a),
      lintegral_mul_const _ (measurable_encard_cluster.pow_const k), marked]
  · exact fun a => (((measurable_encard_cluster.pow_const k).mul measurable_const).indicator
      (measurableSet_mem_cluster a)).aemeasurable

private theorem contract_contacts {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (b : Kernel) :
    (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ k * finLift (fun A => contacts L A b) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) =
      ((J L ⋆ᵣ₊ J L) ⋆ᵣ₊ (marked L β k ⋆ᵣ₊ b)) 0 := by
  have heq : ∀ᵐ ω ∂percolationMeasure L β,
      finLift (fun A => contacts L A b) (cluster ω 0) =
        ∑' w : cluster ω 0, ∑' a : cluster ω 0, ((J L ⋆ᵣ₊ J L) ⋆ᵣ₊ b) (w.val - a.val) := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro h
      exact hω (by rw [h]; rfl)
    generalize cluster ω 0 = A at hf ⊢
    rw [← hf.coe_toFinset, finLift_coe, contacts_eq, pairEnergySum, tsum_comm]
    let c := (J L ⋆ᵣ₊ J L) ⋆ᵣ₊ b
    change (∑ a ∈ hf.toFinset, ∑ w ∈ hf.toFinset, c (w - a)) =
      ∑' a : (hf.toFinset : Set Site), ∑' w : (hf.toFinset : Set Site), c (w.val - a.val)
    rw [Finset.tsum_subtype' hf.toFinset (fun a =>
      ∑' w : (hf.toFinset : Set Site), c (w.val - a))]
    exact Finset.sum_congr rfl fun a _ => (Finset.tsum_subtype' hf.toFinset
      (fun w => c (w - a))).symm
  rw [lintegral_congr_ae (heq.mono fun ω h => by rw [h]), reroot_pairs hβ,
    ← conv_assoc, conv_comm (marked L β k) (J L ⋆ᵣ₊ J L), conv_assoc]

private noncomputable def exteriorContacts (L : ℕ) (A : Finset Site)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' x : {x : Site // x ∉ A}, ∑' y : Site,
    (ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y)) *
      {η | y ∈ cluster η x}.indicator (fun η => ((cluster η x).encard : ℝ≥0∞)) ω

private theorem measurable_exteriorContacts (L : ℕ) (A : Finset Site) :
    Measurable (exteriorContacts L A) := by
  exact Measurable.tsum fun x => Measurable.tsum fun y => measurable_const.mul
    ((Auxiliary474.measurable_encard_at x).indicator (Auxiliary474.measurableSet_mem_cluster_at x y))

private theorem exteriorContacts_eq (L : ℕ) (A : Finset Site) (ω : Bond → Bool) :
    (∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 ^ 2) =
      exteriorContacts L A (closeAt A ω) := by
  calc
    _ = ∑' B : clustersOff A ω, ∑' x : B.1,
        ENNReal.ofReal (attachWeight L A x) * ((B.1.encard : ℝ≥0∞) * mergeRate L A B.1) := by
      refine tsum_congr fun B => ?_
      rw [ENNReal.tsum_mul_right, ← Auxiliary49.mergeRate_finite_left, pow_two]
      ac_rfl
    _ = _ := by
      rw [Auxiliary49.tsum_clustersOff_vertices A ω (fun B x =>
        ENNReal.ofReal (attachWeight L A x) * ((B.encard : ℝ≥0∞) * mergeRate L A B))]
      refine tsum_congr fun x => ?_
      let B := cluster (closeAt A ω) x
      change ENNReal.ofReal (attachWeight L A x) *
        ((B.encard : ℝ≥0∞) * mergeRate L A B) = _
      rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
        tsum_subtype B (fun y => ENNReal.ofReal (attachWeight L A x) *
          ((B.encard : ℝ≥0∞) * ENNReal.ofReal (attachWeight L A y)))]
      exact tsum_congr fun y => by
        by_cases hy : y ∈ cluster (closeAt A ω) x <;>
          simp [B, hy, mul_left_comm, mul_comm, mul_assoc]

private theorem exteriorContacts_integral_le (L : ℕ) (β : ℝ≥0) (A : Finset Site) :
    (∫⁻ ω, exteriorContacts L A (closeAt A ω) ∂percolationMeasure L β) ≤
      contacts L A (volumeMarkedTwoPoint L β) := by
  have hm (x y : Site) :
      Measurable ({η | y ∈ cluster η x}.indicator
        (fun η => ((cluster η x).encard : ℝ≥0∞))) :=
    (Auxiliary474.measurable_encard_at x).indicator (Auxiliary474.measurableSet_mem_cluster_at x y)
  have hmono (ω : Bond → Bool) (x : {x : Site // x ∉ A}) (y : Site) :
      {η | y ∈ cluster η x}.indicator (fun η => ((cluster η x).encard : ℝ≥0∞)) (closeAt A ω) ≤
        {η | y ∈ cluster η x}.indicator (fun η => ((cluster η x).encard : ℝ≥0∞)) ω := by
    have hs := Auxiliary47.clusterOff_subset_cluster A ω x.val
    rw [clusterOff_of_notMem x.2] at hs
    by_cases hy : y ∈ cluster (closeAt A ω) x
    · simpa [Set.indicator_apply, hy, hs hy] using ENat.toENNReal_mono (Set.encard_mono hs)
    · simp [Set.indicator_apply, hy]
  calc
    _ ≤ ∫⁻ ω, exteriorContacts L A ω ∂percolationMeasure L β :=
      lintegral_mono fun ω => tsum_le_tsum fun x => tsum_le_tsum fun y =>
        mul_le_mul_right (hmono ω x y) _
    _ = ∑' x : {x : Site // x ∉ A}, ∑' y : Site,
          (ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y)) *
            volumeMarkedTwoPoint L β (y - x.val) := by
      unfold exteriorContacts
      have hM (x : {x : Site // x ∉ A}) (y : Site) :
          Measurable fun ω => (ENNReal.ofReal (attachWeight L A x) *
            ENNReal.ofReal (attachWeight L A y)) *
              {η | y ∈ cluster η x}.indicator (fun η => ((cluster η x).encard : ℝ≥0∞)) ω :=
        measurable_const.mul (hm x y)
      rw [lintegral_tsum fun x => (Measurable.tsum (hM x)).aemeasurable]
      refine tsum_congr fun x => ?_
      rw [lintegral_tsum (fun y => (hM x y).aemeasurable)]
      refine tsum_congr fun y => ?_
      rw [lintegral_const_mul _ (hm x y), lintegral_indicator
        (Auxiliary474.measurableSet_mem_cluster_at x y), Auxiliary474.lintegral_marked_at]
    _ ≤ _ := tsum_comp_le_tsum_of_injective Subtype.val_injective (fun x : Site =>
      ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
        ENNReal.ofReal (attachWeight L A y) * volumeMarkedTwoPoint L β (y - x))

private theorem exteriorContacts_event_le (L : ℕ) (β : ℝ≥0) (A : Finset Site) :
    (∫⁻ ω in {ω | cluster ω 0 = (A : Set Site)}, exteriorContacts L A (closeAt A ω)
      ∂percolationMeasure L β) ≤
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        contacts L A (volumeMarkedTwoPoint L β) := by
  rw [← lintegral_indicator (measurableSet_cluster_eq 0 (A : Set Site))]
  have heq (ω : Bond → Bool) :
      {η | cluster η 0 = (A : Set Site)}.indicator (fun η => exteriorContacts L A (closeAt A η)) ω =
        exteriorContacts L A (closeAt A ω) *
          {η | cluster η 0 = (A : Set Site)}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases h : cluster ω 0 = (A : Set Site) <;> simp [h]
  simp_rw [heq]
  rw [Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0
    (fun _ hE => cluster_conditioning_indep L β A 0 hE)
    (exteriorContacts L A) (measurable_exteriorContacts L A), mul_comm]
  exact mul_le_mul_right (exteriorContacts_integral_le L β A) _

private theorem repeat_contact_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) ^ k * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 ^ 2) ≤
      ((J L ⋆ᵣ₊ J L) ⋆ᵣ₊ (marked L β k ⋆ᵣ₊ volumeMarkedTwoPoint L β)) 0 := by
  let F (ω : Bond → Bool) (A : Set Site) :=
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) ^ k * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 ^ 2) /
        (A.encard : ℝ≥0∞)
  let W (A : Set Site) := (A.encard : ℝ≥0∞) ^ k / (A.encard : ℝ≥0∞)
  let Q (A : Finset Site) (ω : Bond → Bool) := W (A : Set Site) * exteriorContacts L A (closeAt A ω)
  let G (A : Set Site) := (A.encard : ℝ≥0∞) ^ k *
    finLift (fun A => contacts L A (volumeMarkedTwoPoint L β)) A / (A.encard : ℝ≥0∞)
  have hpoint (A : Finset Site) (ω : Bond → Bool) (hA : cluster ω 0 = (A : Set Site)) :
      F ω (A : Set Site) = Q A ω := by
    unfold F Q W
    simp only [mul_assoc, ENNReal.tsum_mul_left]
    change ((A : Set Site).encard : ℝ≥0∞) ^ k *
      (∑' B : ({B : Set Site | B ∈ clusters ω ∧ B ≠ (A : Set Site)} : Set (Set Site)),
        (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 ^ 2) / ((A : Set Site).encard : ℝ≥0∞) = _
    rw [← Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA, exteriorContacts_eq]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hae := ae_eq_tsum_indicator_cluster hβ F
  change (∫⁻ ω, F ω (cluster ω 0) ∂percolationMeasure L β) ≤ _
  rw [lintegral_congr_ae hae, ← contract_contacts hβ, lintegral_comp_cluster_eq_tsum hβ G]
  have heq (ω : Bond → Bool) :
      (∑' A : Finset Site, {η | cluster η 0 = (A : Set Site)}.indicator
        (fun η => F η (A : Set Site)) ω) =
      ∑' A : Finset Site, {η | cluster η 0 = (A : Set Site)}.indicator (Q A) ω := by
    refine tsum_congr fun A => ?_
    by_cases hA : cluster ω 0 = (A : Set Site) <;>
      simp [hA, hpoint]
  simp_rw [heq]
  have hQ (A : Finset Site) : Measurable (Q A) :=
    measurable_const.mul ((measurable_exteriorContacts L A).comp (measurable_closeAt A))
  rw [lintegral_tsum (fun A => ((hQ A).indicator (measurableSet_cluster_eq 0 _)).aemeasurable)]
  exact tsum_le_tsum fun A => by
    rw [lintegral_indicator (measurableSet_cluster_eq 0 _)]
    have hM : Measurable (fun ω => exteriorContacts L A (closeAt A ω)) :=
      (measurable_exteriorContacts L A).comp (measurable_closeAt A)
    unfold Q G
    rw [lintegral_const_mul _ hM,
      finLift_coe]
    refine (mul_le_mul_right (exteriorContacts_event_le L β A) _).trans_eq ?_
    unfold W
    simp only [div_eq_mul_inv]
    ac_rfl

private theorem ofReal_tsum_le {ι : Type*} (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∑' x, f x) ≤ ∑' x, ENNReal.ofReal (f x) := by
  by_cases hs : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf hs).le
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
    exact bot_le

private theorem boundary_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (l : ℕ) (hl : 1 ≤ l)
    (b : Kernel) (hb : ∀ x y : Site, b (y - x) < ⊤ ∧
      offDeficit L β A 1 l x y ≤ (b (y - x)).toReal) :
    ENNReal.ofReal (boundaryDeficit L β A 1 l) ≤ contacts L A b := by
  let w := attachWeight L A
  let f (x y : {x : Site // x ∉ A}) := w x * w y * offDeficit L β A 1 l x y
  have hf (x y : {x : Site // x ∉ A}) : 0 ≤ f x y :=
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y))
      (Auxiliary47.offDeficit_nonneg hβ A 1 l le_rfl hl x y)
  unfold boundaryDeficit
  change ENNReal.ofReal (∑' x, ∑' y, f x y) ≤ _
  refine (ofReal_tsum_le _ (fun x => tsum_nonneg (hf x))).trans ?_
  calc
    _ ≤ ∑' x : {x : Site // x ∉ A}, ∑' y : Site,
        ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * b (y - x.val) := by
      refine tsum_le_tsum fun x => (ofReal_tsum_le _ (hf x)).trans ?_
      refine (tsum_le_tsum fun y : {y : Site // y ∉ A} => ?_).trans
        (tsum_comp_le_tsum_of_injective Subtype.val_injective (fun y : Site =>
          ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * b (y - x.val)))
      have hxy : ENNReal.ofReal (offDeficit L β A 1 l x y) ≤ b (y.val - x.val) := by
        rw [← ENNReal.ofReal_toReal (hb x y).1.ne]
        exact ENNReal.ofReal_le_ofReal (hb x y).2
      rw [show f x y = w x * w y * offDeficit L β A 1 l x y from rfl,
        ENNReal.ofReal_mul' (Auxiliary47.offDeficit_nonneg hβ A 1 l le_rfl hl x y),
        ENNReal.ofReal_mul' (attachWeight_nonneg L A y)]
      exact mul_le_mul_right hxy _
    _ ≤ _ := tsum_comp_le_tsum_of_injective Subtype.val_injective (fun x : Site =>
      ∑' y : Site, ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * b (y - x))

private theorem deficit_estimate {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k l : ℕ) (hl : 1 ≤ l) (b : Kernel)
    (hb : ∀ (A : Finset Site) (x y : Site), b (y - x) < ⊤ ∧
      offDeficit L β A 1 l x y ≤ (b (y - x)).toReal)
    (hfin : ((J L ⋆ᵣ₊ J L) ⋆ᵣ₊ (marked L β k ⋆ᵣ₊ b)) 0 < ⊤) :
    let D := finLift fun A => (A.card : ℝ) ^ k * boundaryDeficit L β A 1 l
    Integrable (fun ω => D (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      clusterAverageReal L β D ≤ (((J L ⋆ᵣ₊ J L) ⋆ᵣ₊ (marked L β k ⋆ᵣ₊ b)) 0).toReal := by
  intro D
  let F (A : Set Site) := D A / (A.encard : ℝ≥0∞).toReal
  have hD (A : Finset Site) : 0 ≤ boundaryDeficit L β A 1 l :=
    Auxiliary47.boundaryDeficit_nonneg_of_off L β (Auxiliary47.offDeficit_nonneg hβ) A 1 l le_rfl hl
  have hF (A : Set Site) : 0 ≤ F A := by
    apply div_nonneg _ ENNReal.toReal_nonneg
    unfold D finLift
    split_ifs with h
    · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hD h.toFinset)
    · exact le_rfl
  have hm := aemeasurable_comp_cluster' hβ (fun A => ENNReal.ofReal (F A))
  have hle : (∫⁻ ω, ENNReal.ofReal (F (cluster ω 0)) ∂percolationMeasure L β) ≤
      ((J L ⋆ᵣ₊ J L) ⋆ᵣ₊ (marked L β k ⋆ᵣ₊ b)) 0 := by
    rw [← contract_contacts hβ]
    apply lintegral_mono_ae
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hc : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro h
      exact hω (by rw [h]; rfl)
    have hn := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have he : (0 : ℝ) < ((cluster ω 0).encard : ℝ≥0∞).toReal :=
      ENNReal.toReal_pos hn hω
    unfold F D
    rw [ENNReal.ofReal_div_of_pos he, ENNReal.ofReal_toReal hω, ← hc.coe_toFinset,
      finLift_coe, finLift_coe, ENNReal.ofReal_mul' (hD _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact ENNReal.div_le_div_right (mul_le_mul_right (boundary_le hβ _ l hl b (hb _)) _) _
  constructor
  · have hi := integrable_toReal_of_lintegral_ne_top hm (ne_top_of_le_ne_top hfin.ne hle)
    simpa only [ENNReal.toReal_ofReal (hF _)] using hi
  · change (∫ ω, F (cluster ω 0) ∂percolationMeasure L β) ≤ _
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hF (cluster ω 0))]
    · exact ENNReal.toReal_mono hfin.ne hle
    · have hmeas := hm.ennreal_toReal.aestronglyMeasurable
      simpa only [ENNReal.toReal_ofReal (hF _)] using hmeas

private theorem conv_scale_right (f g : Kernel) (t : ℝ≥0∞) :
    f ⋆ᵣ₊ (fun z => t * g z) = fun z => t * (f ⋆ᵣ₊ g) z := by
  funext z
  rw [conv_eq, conv_eq, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => by ac_rfl

private theorem conv_scale_left (f g : Kernel) (t : ℝ≥0∞) :
    (fun z => t * f z) ⋆ᵣ₊ g = fun z => t * (f ⋆ᵣ₊ g) z := by
  rw [conv_comm, conv_scale_right, conv_comm g f]

private theorem conv_add_right (f g g' : Kernel) :
    f ⋆ᵣ₊ (fun z => g z + g' z) = fun z => (f ⋆ᵣ₊ g) z + (f ⋆ᵣ₊ g') z := by
  funext z
  simp only [conv_eq, mul_add]
  exact CompleteLattice.summable.tsum_add CompleteLattice.summable

private theorem mass_conv_lt_top (f g : Kernel) (hf : (∑' z, f z) < ⊤)
    (hg : (∑' z, g z) < ⊤) : (∑' z, (f ⋆ᵣ₊ g) z) < ⊤ := by
  rw [tsum_conv]
  exact ENNReal.mul_lt_top hf hg

end Auxiliary508

open Auxiliary508
open Auxiliary523 (conv_assoc conv_mono)

set_option linter.unusedVariables false in
theorem entry_scalar_volume_loss_tree_contractions_of_inputs
    (h_entry_two_root_deficit_bounds :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ),
      let χ := susceptibility L β
      let h := volumeMarkedTwoPoint L β
      let hτ := h ⋆ᵣ₊ twoPoint L β
      let b₁ := χ * hτ (v - u)
      let b₂ := 2 * χ * (h ⋆ᵣ₊ h) (v - u) + volumeMoment L β 2 * hτ (v - u)
      b₁ < ⊤ ∧ b₂ < ⊤ ∧
      offDeficit L β U 1 1 u v ≤ b₁.toReal ∧ offDeficit L β U 1 2 u v ≤ b₂.toReal)
    (h_entry_marked_two_point_tree_bounds :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let χ := susceptibility L β
      ∀ z, volumeMarkedTwoPoint L β z ≤ χ * τ2 z ∧
        volumeSquaredMarkedTwoPoint L β z ≤ χ ^ 3 * τ2 z + 2 * χ ^ 2 * (τ ⋆ᵣ₊ τ2) z)
    {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
      let J := fun z => ENNReal.ofReal (interaction L z)
      let J2 := J ⋆ᵣ₊ J
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let χ := susceptibility L β
      let h := volumeMarkedTwoPoint L β
      let h₂ := volumeSquaredMarkedTwoPoint L β
      let hτ := h ⋆ᵣ₊ τ
      let qBound := (J2 ⋆ᵣ₊ (τ ⋆ᵣ₊ (fun z => χ * hτ z))) 0
      let q₂Bound := (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ (fun z => χ * hτ z))) 0 +
        (J2 ⋆ᵣ₊ (τ ⋆ᵣ₊ (fun z => 2 * χ * (h ⋆ᵣ₊ h) z + volumeMoment L β 2 * hτ z))) 0
      let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2
      let q₂ := clusterAverageReal L β D₂
      let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
      let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
      lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      qBound < ⊤ ∧ q₂Bound < ⊤ ∧ interactionSquareDiagram L β < ⊤ ∧
      (J2 ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0 < ⊤ ∧
      lossP L β ≤ (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ h)) 0 ∧ lossP2 L β ≤ (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ h₂)) 0 ∧
      lossQ L β ≤ qBound.toReal ∧ q₂ ≤ q₂Bound.toReal ∧
      scalarLoss ≤ (3 * susceptibility L β ^ 2 * interactionSquareDiagram L β).toReal ∧
      volumeLoss ≤ (9 * susceptibility L β ^ 4 * interactionSquareDiagram L β +
        24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal := by
  intro J J2 τ τ2 τ3 χ h h₂ hτ qBound q₂Bound D₂ q₂ scalarLoss volumeLoss
  let D (f g : Kernel) := (J2 ⋆ᵣ₊ (f ⋆ᵣ₊ g)) 0
  let S := interactionSquareDiagram L β
  let T := D τ2 τ3
  let b₁ : Kernel := fun z => χ * hτ z
  let b₂ : Kernel := fun z => 2 * χ * (h ⋆ᵣ₊ h) z + volumeMoment L β 2 * hτ z
  have hS : D τ2 τ2 = S := rfl
  have hS' : D τ τ3 = S := by
    unfold D τ3
    rw [← conv_assoc τ τ τ2]
    exact hS
  have hT' : D τ (τ2 ⋆ᵣ₊ τ2) = T := by
    change (J2 ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2))) 0 = (J2 ⋆ᵣ₊ (τ2 ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2))) 0
    rw [← conv_assoc τ τ2 τ2, Auxiliary508.conv_comm (τ ⋆ᵣ₊ τ2) τ2]
  have hχ : χ < ⊤ := susceptibility_lt_top hβ
  have hJ : (∑' z, J z) < ⊤ :=
    (Auxiliary631.tsum_ofReal_interaction_le_one L).trans_lt ENNReal.one_lt_top
  have hmassτ : (∑' z, τ z) < ⊤ := (tsum_twoPoint L β).trans_lt hχ
  have hτ2 : (∑' z, τ2 z) < ⊤ := mass_conv_lt_top _ _ hmassτ hmassτ
  have hτ3 : (∑' z, τ3 z) < ⊤ := mass_conv_lt_top _ _ hmassτ hτ2
  have hmass (f g : Kernel) (hf : (∑' z, f z) < ⊤) (hg : (∑' z, g z) < ⊤) :
      D f g < ⊤ :=
    (le_tsum (fun z => (J2 ⋆ᵣ₊ (f ⋆ᵣ₊ g)) z) 0).trans_lt
      (mass_conv_lt_top _ _ (mass_conv_lt_top _ _ hJ hJ) (mass_conv_lt_top _ _ hf hg))
  have sFin : S < ⊤ := hmass τ2 τ2 hτ2 hτ2
  have tFin : T < ⊤ := hmass τ2 τ3 hτ2 hτ3
  have hh (z : Site) : h z ≤ χ * τ2 z := (h_entry_marked_two_point_tree_bounds L β hβ z).1
  have hh₂ (z : Site) : h₂ z ≤ χ ^ 3 * τ2 z + 2 * χ ^ 2 * τ3 z :=
    (h_entry_marked_two_point_tree_bounds L β hβ z).2
  have hm : volumeMoment L β 2 ≤ χ ^ 3 :=
    (volumeMoment_two L β).trans_le (Auxiliary293.volumeSecondMoment_le_cube L β)
  have hhτ (z : Site) : hτ z ≤ χ * τ3 z := by
    refine (conv_mono hh (fun _ => le_rfl : ∀ z, τ z ≤ τ z) z).trans_eq ?_
    rw [conv_scale_left, Auxiliary508.conv_comm τ2 τ]
  have hb₁ (z : Site) : b₁ z ≤ χ ^ 2 * τ3 z := by
    calc
      b₁ z ≤ χ * (χ * τ3 z) := mul_le_mul_right (hhτ z) _
      _ = _ := by ring
  have hb₂ (z : Site) : b₂ z ≤ (2 * χ ^ 3) * (τ2 ⋆ᵣ₊ τ2) z + χ ^ 4 * τ3 z := by
    have hh' := conv_mono hh hh z
    rw [conv_scale_left, conv_scale_right] at hh'
    calc
      b₂ z ≤ 2 * χ * (χ * (χ * (τ2 ⋆ᵣ₊ τ2) z)) + χ ^ 3 * (χ * τ3 z) :=
        add_le_add (mul_le_mul_right hh' _) (mul_le_mul' hm (hhτ z))
      _ = _ := by ring
  have dmono {f g f' g' : Kernel} (hf : ∀ z, f z ≤ f' z) (hg : ∀ z, g z ≤ g' z) :
      D f g ≤ D f' g' := conv_mono (fun _ => le_rfl) (conv_mono hf hg) _
  have dscaleL (f g : Kernel) (c : ℝ≥0∞) :
      D (fun z => c * f z) g = c * D f g := by
    unfold D
    rw [conv_scale_left, conv_scale_right]
  have dscaleR (f g : Kernel) (c : ℝ≥0∞) :
      D f (fun z => c * g z) = c * D f g := by
    unfold D
    rw [conv_scale_right, conv_scale_right]
  have daddR (f g g' : Kernel) :
      D f (fun z => g z + g' z) = D f g + D f g' := by
    unfold D
    rw [conv_add_right, conv_add_right]
  have dP : D h h ≤ χ ^ 2 * S := by
    refine (dmono hh hh).trans_eq ?_
    simp only [dscaleL, dscaleR, hS]
    ring
  have dP₂ : D h h₂ ≤ χ ^ 4 * S + 2 * χ ^ 3 * T := by
    refine (dmono hh hh₂).trans_eq ?_
    simp only [dscaleL, daddR, dscaleR, hS]
    change χ * (χ ^ 3 * S + 2 * χ ^ 2 * T) = _
    ring
  have dQ : qBound ≤ χ ^ 2 * S := by
    refine (dmono (fun _ => le_rfl : ∀ z, τ z ≤ τ z) hb₁).trans_eq ?_
    rw [dscaleR, hS']
  have dQ₁' : D h b₁ ≤ χ ^ 3 * T := by
    refine (dmono hh hb₁).trans_eq ?_
    rw [dscaleL, dscaleR]
    change χ * (χ ^ 2 * T) = _
    ring
  have dQ₂' : D τ b₂ ≤ χ ^ 4 * S + 2 * χ ^ 3 * T := by
    refine (dmono (fun _ => le_rfl : ∀ z, τ z ≤ τ z) hb₂).trans_eq ?_
    rw [daddR, dscaleR, dscaleR, hS', hT']
    ac_rfl
  have dQ₂ : q₂Bound ≤ χ ^ 4 * S + 3 * χ ^ 3 * T :=
    (add_le_add dQ₁' dQ₂').trans_eq (by ring)
  have hP : lossP L β ≤ D h h := by
    simpa only [lossP, pow_one, marked_one] using repeat_contact_le hβ 1
  have hP₂ : lossP2 L β ≤ D h h₂ := by
    have hp : lossP2 L β ≤ D h₂ h := repeat_contact_le hβ 2
    unfold D at hp ⊢
    rwa [Auxiliary508.conv_comm h₂ h] at hp
  have hscalar : χ ^ 2 * S < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hχ) sFin
  have hvol (c : ℝ≥0∞) (hc : c < ⊤) : χ ^ 4 * S + c * χ ^ 3 * T < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.pow_lt_top hχ) sFin,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hc (ENNReal.pow_lt_top hχ)) tFin⟩
  have hqFin : qBound < ⊤ := dQ.trans_lt hscalar
  have hq₂Fin : q₂Bound < ⊤ := dQ₂.trans_lt (hvol 3 (by simp))
  have hb₁' (A : Finset Site) (x y : Site) : b₁ (y - x) < ⊤ ∧
      offDeficit L β A 1 1 x y ≤ (b₁ (y - x)).toReal := by
    obtain ⟨hfin, _, hle, _⟩ := h_entry_two_root_deficit_bounds L β hβ A x y
    exact ⟨hfin, hle⟩
  have hb₂' (A : Finset Site) (x y : Site) : b₂ (y - x) < ⊤ ∧
      offDeficit L β A 1 2 x y ≤ (b₂ (y - x)).toReal := by
    obtain ⟨_, hfin, _, hle⟩ := h_entry_two_root_deficit_bounds L β hβ A x y
    exact ⟨hfin, hle⟩
  obtain ⟨hqI, hq⟩ := deficit_estimate hβ 0 1 le_rfl b₁ hb₁' (by rwa [marked_zero])
  have hqI₁ : D h b₁ < ⊤ := dQ₁'.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hχ) tFin)
  have hqI₂ : D τ b₂ < ⊤ := dQ₂'.trans_lt (hvol 2 (by simp))
  obtain ⟨hI₁, hQ₁⟩ := deficit_estimate hβ 1 1 le_rfl b₁ hb₁' (by rwa [marked_one])
  obtain ⟨hI₂, hQ₂⟩ := deficit_estimate hβ 0 2 (by decide) b₂ hb₂' (by rwa [marked_zero])
  let F (l : ℕ) (k : ℕ) (ω : Bond → Bool) :=
    finLift (fun A => (A.card : ℝ) ^ k * boundaryDeficit L β A 1 l) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal
  have hsplit (ω : Bond → Bool) :
      D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal = F 1 1 ω + F 2 0 ω := by
    unfold D₂ F finLift
    split_ifs <;> simp [add_div]
  have hq₂I : Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) := by
    simp_rw [hsplit]
    exact hI₁.add hI₂
  have hq₂ : q₂ ≤ q₂Bound.toReal := by
    have h1 : (∫ ω, F 1 1 ω ∂percolationMeasure L β) ≤ (D h b₁).toReal := by
      simpa only [marked_one, clusterAverageReal, F, D, h] using hQ₁
    have h2 : (∫ ω, F 2 0 ω ∂percolationMeasure L β) ≤ (D τ b₂).toReal := by
      simpa only [marked_zero, clusterAverageReal, F, D, τ] using hQ₂
    change _ ≤ (D h b₁ + D τ b₂).toReal
    simp_rw [q₂, clusterAverageReal, hsplit]
    rw [integral_add (f := F 1 1) (g := F 2 0) hI₁ hI₂, ENNReal.toReal_add hqI₁.ne hqI₂.ne]
    exact add_le_add h1 h2
  have hqI' : Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) := by
    simpa only [pow_zero, one_mul] using hqI
  have hq' : lossQ L β ≤ qBound.toReal := by
    simpa only [lossQ, pow_zero, one_mul, marked_zero] using hq
  refine ⟨(hP.trans dP).trans_lt hscalar, (hP₂.trans dP₂).trans_lt (hvol 2 (by simp)),
    hqI', hq₂I, hqFin, hq₂Fin, sFin, tFin, hP, hP₂, hq', hq₂, ?_, ?_⟩
  · have hpR := ENNReal.toReal_mono hscalar.ne (hP.trans dP)
    have hqR := hq'.trans (ENNReal.toReal_mono hscalar.ne dQ)
    calc
      scalarLoss ≤ (χ ^ 2 * S).toReal + 2 * (χ ^ 2 * S).toReal := by
        exact add_le_add hpR (mul_le_mul_of_nonneg_left hqR (by positivity))
      _ = _ := by simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat]; ring
  · have hpR := ENNReal.toReal_mono (hvol 2 (by simp)).ne (hP₂.trans dP₂)
    have hqR := hq₂.trans (ENNReal.toReal_mono (hvol 3 (by simp)).ne dQ₂)
    have hs : χ ^ 4 * S < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hχ) sFin
    have ht (c : ℝ≥0∞) (hc : c < ⊤) : c * χ ^ 3 * T < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hc (ENNReal.pow_lt_top hχ)) tFin
    calc
      volumeLoss ≤ 3 * (χ ^ 4 * S + 2 * χ ^ 3 * T).toReal +
          6 * (χ ^ 4 * S + 3 * χ ^ 3 * T).toReal :=
        add_le_add (mul_le_mul_of_nonneg_left hpR (by positivity))
          (mul_le_mul_of_nonneg_left hqR (by positivity))
      _ = (9 * (χ ^ 4 * S) + 24 * χ ^ 3 * T).toReal := by
        rw [ENNReal.toReal_add hs.ne (ht 2 (by simp)).ne,
          ENNReal.toReal_add hs.ne (ht 3 (by simp)).ne,
          ENNReal.toReal_add (ENNReal.mul_lt_top (by simp) hs).ne (ht 24 (by simp)).ne]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
        ring
      _ = _ := by
        change (9 * (χ ^ 4 * S) + 24 * χ ^ 3 * T).toReal =
          (9 * χ ^ 4 * S + 24 * χ ^ 3 * T).toReal
        rw [mul_assoc 9]

end Z6
