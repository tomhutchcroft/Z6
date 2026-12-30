module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Foundations.Brackets
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierResidualEstimatesAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Statements.Susceptibility
import Z6.Bridge.Law
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux

/-!
# Exterior weighted sums of the resolved one-contact law

Conditioning on the root cluster, the exterior clusters are the clusters off it; their weighted
two-point sums are bounded by the full two-point function.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary583

theorem tsum_interaction_ofReal_le_one {L : ℕ} (hL : 1 ≤ L) (x : Site) :
    ∑' c : Site, ENNReal.ofReal (interaction L (c - x)) ≤ 1 := by
  have hs : Summable fun c : Site => interaction L (c + -x) := Auxiliary269.summable_interaction_add L (-x)
  have hnn : ∀ c : Site, 0 ≤ interaction L (c + -x) := fun c => Bridge.interaction_nonneg L _
  have h := ENNReal.ofReal_tsum_of_nonneg hnn hs
  rw [Auxiliary269.tsum_interaction_add hL (-x)] at h
  simp only [sub_eq_add_neg]
  rw [← h]
  simp

theorem exterior_weight_eq (L : ℕ) (A : Finset Site) (W : Site → ℝ≥0∞) (x : Site)
    (ω : Bond → Bool) :
    (∑' B : clustersOff A ω, ∑' (c : B.1) (y : B.1),
        ENNReal.ofReal (interaction L (c.val - x)) * W (y.val - c.val)) =
      ∑' c : {c : Site // c ∉ A}, ∑' y : Site,
        if y ∈ cluster (closeAt A ω) c.val then
          ENNReal.ofReal (interaction L (c.val - x)) * W (y - c.val) else 0 := by
  rw [Auxiliary49.tsum_clustersOff_vertices A ω (fun B c =>
    ∑' (y : B), ENNReal.ofReal (interaction L (c - x)) * W (y.val - c))]
  refine tsum_congr fun c => ?_
  exact tsum_sub (cluster (closeAt A ω) c.val)
    (fun y => ENNReal.ofReal (interaction L (c.val - x)) * W (y - c.val))

theorem measurableSet_closeAt_mem (A : Finset Site) (c y : Site) :
    MeasurableSet {ω : Bond → Bool | y ∈ cluster (closeAt A ω) c} :=
  (measurable_closeAt A) (measurableSet_mem c y)

theorem measurable_exterior_weight (L : ℕ) (A : Finset Site) (W : Site → ℝ≥0∞) (x : Site) :
    Measurable fun ω : Bond → Bool => ∑' B : clustersOff A ω, ∑' (c : B.1) (y : B.1),
        ENNReal.ofReal (interaction L (c.val - x)) * W (y.val - c.val) := by
  have : (fun ω : Bond → Bool => ∑' B : clustersOff A ω, ∑' (c : B.1) (y : B.1),
        ENNReal.ofReal (interaction L (c.val - x)) * W (y.val - c.val)) = fun ω =>
      ∑' c : {c : Site // c ∉ A}, ∑' y : Site,
        if y ∈ cluster (closeAt A ω) c.val then
          ENNReal.ofReal (interaction L (c.val - x)) * W (y - c.val) else 0 :=
    funext fun ω => exterior_weight_eq L A W x ω
  rw [this]
  exact Measurable.tsum fun c => Measurable.tsum fun y =>
    Measurable.ite (measurableSet_closeAt_mem A c.val y) measurable_const measurable_const

theorem exterior_weight_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (A : Finset Site) (W : Site → ℝ≥0∞)
    (x : Site) :
    ∫⁻ ω, ∑' B : clustersOff A ω, ∑' (c : B.1) (y : B.1),
        ENNReal.ofReal (interaction L (c.val - x)) * W (y.val - c.val) ∂percolationMeasure L β ≤
      ∑' z, twoPoint L β z * W z := by
  set μ := percolationMeasure L β
  have h1 := fun ω => exterior_weight_eq L A W x ω
  have hm := measurableSet_closeAt_mem A
  calc ∫⁻ ω, ∑' B : clustersOff A ω, ∑' (c : B.1) (y : B.1),
        ENNReal.ofReal (interaction L (c.val - x)) * W (y.val - c.val) ∂μ
      = ∫⁻ ω, ∑' c : {c : Site // c ∉ A}, ∑' y : Site,
        if y ∈ cluster (closeAt A ω) c.val then
          ENNReal.ofReal (interaction L (c.val - x)) * W (y - c.val) else 0 ∂μ :=
        lintegral_congr h1
    _ = ∑' c : {c : Site // c ∉ A}, ∑' y : Site, ∫⁻ ω,
        (if y ∈ cluster (closeAt A ω) c.val then
          ENNReal.ofReal (interaction L (c.val - x)) * W (y - c.val) else 0) ∂μ := by
        rw [lintegral_tsum]
        · refine tsum_congr fun c => ?_
          rw [lintegral_tsum]
          intro y
          exact (Measurable.ite (hm c.val y) measurable_const measurable_const).aemeasurable
        · intro c
          exact (Measurable.tsum fun y => Measurable.ite (hm c.val y) measurable_const
            measurable_const).aemeasurable
    _ ≤ ∑' c : {c : Site // c ∉ A}, ∑' y : Site,
        ENNReal.ofReal (interaction L (c.val - x)) * (W (y - c.val) * twoPoint L β (y - c.val)) := by
        refine tsum_le_tsum fun c => tsum_le_tsum fun y => ?_
        have hind : (fun ω : Bond → Bool => if y ∈ cluster (closeAt A ω) c.val then
            ENNReal.ofReal (interaction L (c.val - x)) * W (y - c.val) else 0) =
            Set.indicator {ω : Bond → Bool | y ∈ cluster (closeAt A ω) c.val}
              (fun _ => ENNReal.ofReal (interaction L (c.val - x)) * W (y - c.val)) := by
          funext ω
          simp [Set.indicator_apply]
        rw [hind, lintegral_indicator_const (hm c.val y)]
        have hsub : μ {ω : Bond → Bool | y ∈ cluster (closeAt A ω) c.val} ≤
            twoPoint L β (y - c.val) := by
          rw [← Auxiliary13.percolationMeasure_mem_cluster L β c.val y]
          exact measure_mono fun ω hω => cluster_mono (Auxiliary13.closeAt_le A ω) c.val hω
        calc _ = ENNReal.ofReal (interaction L (c.val - x)) * (W (y - c.val) *
              μ {ω : Bond → Bool | y ∈ cluster (closeAt A ω) c.val}) := by ring
          _ ≤ _ := by gcongr
    _ ≤ ∑' c : Site, ∑' y : Site,
        ENNReal.ofReal (interaction L (c - x)) * (W (y - c) * twoPoint L β (y - c)) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun c : Site => ∑' y : Site,
            ENNReal.ofReal (interaction L (c - x)) * (W (y - c) * twoPoint L β (y - c)))
    _ = ∑' c : Site, ENNReal.ofReal (interaction L (c - x)) * ∑' z, twoPoint L β z * W z := by
        refine tsum_congr fun c => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        refine Eq.trans (tsum_congr fun y => mul_comm (W (y - c)) (twoPoint L β (y - c))) ?_
        exact (Equiv.subRight c).tsum_eq (fun z => twoPoint L β z * W z)
    _ = (∑' c : Site, ENNReal.ofReal (interaction L (c - x))) * ∑' z, twoPoint L β z * W z :=
        ENNReal.tsum_mul_right
    _ ≤ 1 * ∑' z, twoPoint L β z * W z := by
        gcongr
        exact tsum_interaction_ofReal_le_one hL x
    _ = _ := one_mul _

/-- The exterior weighted sum for one root site `x`. -/
noncomputable def extPhi (L : ℕ) (A : Finset Site) (W : Site → ℝ≥0∞) (x : Site)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : clustersOff A ω, ∑' (c : B.1) (y : B.1),
    ENNReal.ofReal (interaction L (c.val - x)) * W (y.val - c.val)

theorem extPhi_comm (L : ℕ) (A : Finset Site) (W : Site → ℝ≥0∞) (ω : Bond → Bool) :
    (∑' B : clustersOff A ω, ∑' (_b : (A : Set Site)) (x : (A : Set Site)) (c : B.1) (y : B.1),
        ENNReal.ofReal (interaction L (c.val - x.val)) * W (y.val - c.val)) =
      ∑' (_b : (A : Set Site)) (x : (A : Set Site)), extPhi L A W x.val ω := by
  rw [tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_comm]
  rfl

theorem exterior_pair_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (A : Finset Site) (W : Site → ℝ≥0∞) :
    ∫⁻ ω, ∑' B : clustersOff A ω, ∑' (_b : (A : Set Site)) (x : (A : Set Site))
        (c : B.1) (y : B.1),
        ENNReal.ofReal (interaction L (c.val - x.val)) * W (y.val - c.val)
        ∂percolationMeasure L β ≤
      ((A : Set Site).encard : ℝ≥0∞) *
        (((A : Set Site).encard : ℝ≥0∞) * ∑' z, twoPoint L β z * W z) := by
  have hmeas : ∀ x, Measurable (extPhi L A W x) := fun x => measurable_exterior_weight L A W x
  have hint : ∀ x, ∫⁻ ω, extPhi L A W x ω ∂percolationMeasure L β ≤
      ∑' z, twoPoint L β z * W z := fun x => exterior_weight_le hL A W x
  have hsum : Measurable fun ω => ∑' (x : (A : Set Site)), extPhi L A W x.val ω :=
    Measurable.tsum fun x => hmeas x.val
  calc _ = ∫⁻ ω, ∑' (b : (A : Set Site)), ∑' (x : (A : Set Site)), extPhi L A W x.val ω
          ∂percolationMeasure L β := lintegral_congr (extPhi_comm L A W)
    _ = ∑' (b : (A : Set Site)), ∫⁻ ω, ∑' (x : (A : Set Site)), extPhi L A W x.val ω
          ∂percolationMeasure L β :=
        lintegral_tsum fun _ => hsum.aemeasurable
    _ = ∑' (b : (A : Set Site)), ∑' (x : (A : Set Site)), ∫⁻ ω, extPhi L A W x.val ω
          ∂percolationMeasure L β :=
        tsum_congr fun _ => lintegral_tsum fun x => (hmeas x.val).aemeasurable
    _ ≤ ∑' (b : (A : Set Site)), ∑' (x : (A : Set Site)), ∑' z, twoPoint L β z * W z :=
        tsum_le_tsum fun _ => tsum_le_tsum fun x => hint x.val
    _ = _ := by rw [ENNReal.tsum_set_const, ENNReal.tsum_set_const]

theorem rootBracket_weight_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (W : Site → ℝ≥0∞) :
    rootBracket L β (fun ω A => numQ L (fun _ _ _ c y => W (y - c)) ω A) ≤
      susceptibility L β * ∑' z, twoPoint L β z * W z := by
  set Tw : ℝ≥0∞ := ∑' z, twoPoint L β z * W z with hTw
  let inner : Set Site → Set Site → ℝ≥0∞ := fun A B =>
    ∑' (_b : A) (x : A) (c : B) (y : B),
      ENNReal.ofReal (interaction L (c.val - x.val)) * W (y.val - c.val)
  let P : Set Site → Set Site → ℝ≥0∞ := fun A B =>
    if B.Finite then (A.encard : ℝ≥0∞)⁻¹ * inner A B else 0
  have h1 : rootBracket L β (fun ω A => numQ L (fun _ _ _ c y => W (y - c)) ω A) =
      ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        P (cluster ω 0) B.1 ∂percolationMeasure L β := by
    unfold rootBracket
    refine lintegral_congr_ae ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    unfold numQ
    rw [div_eq_mul_inv, mul_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun B => ?_
    obtain ⟨B, ⟨x, rfl⟩, hne⟩ := B
    simp only [P, inner, (hω x), ite_true]
  have hm : ∀ A : Finset Site, Measurable fun ω : Bond → Bool =>
      ∑' B : clustersOff A ω, P (A : Set Site) B.1 := fun A =>
    Auxiliary45.measurable_tsum_clustersOff A (P (A : Set Site)) (fun B hB => by simp [P, hB])
  rw [h1, Auxiliary875.exterior_condition hβ P hm]
  have hterm : ∀ A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
      ∫⁻ ω, ∑' B : clustersOff A ω, P (A : Set Site) B.1 ∂percolationMeasure L β ≤
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        (((A : Set Site).encard : ℝ≥0∞) * Tw) := by
    intro A
    by_cases hA : A.Nonempty
    · refine mul_le_mul_right ?_ _
      have h0 : ((A : Set Site).encard : ℝ≥0∞) ≠ 0 := by
        simpa using hA.ne_empty
      have ht : ((A : Set Site).encard : ℝ≥0∞) ≠ ⊤ := by
        exact_mod_cast Set.encard_ne_top_iff.mpr A.finite_toSet
      calc ∫⁻ ω, ∑' B : clustersOff A ω, P (A : Set Site) B.1 ∂percolationMeasure L β
          ≤ ∫⁻ ω, ((A : Set Site).encard : ℝ≥0∞)⁻¹ * ∑' B : clustersOff A ω,
              inner (A : Set Site) B.1 ∂percolationMeasure L β := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_le_tsum fun B => ?_
            by_cases hB : B.1.Finite
            · simp [P, hB]
            · simp [P, hB]
        _ = ((A : Set Site).encard : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑' B : clustersOff A ω,
              inner (A : Set Site) B.1 ∂percolationMeasure L β :=
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h0)
        _ ≤ ((A : Set Site).encard : ℝ≥0∞)⁻¹ * (((A : Set Site).encard : ℝ≥0∞) *
              (((A : Set Site).encard : ℝ≥0∞) * Tw)) :=
            mul_le_mul_right (exterior_pair_le hL A W) _
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
    · have : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst this
      have hz : percolationMeasure L β {ω | cluster ω 0 = ((∅ : Finset Site) : Set Site)} = 0 := by
        have : {ω : Bond → Bool | cluster ω 0 = ((∅ : Finset Site) : Set Site)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have := mem_cluster_self ω 0
          rw [h] at this
          simp at this
        rw [this, measure_empty]
      rw [hz]
      simp
  calc _ ≤ ∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        (((A : Set Site).encard : ℝ≥0∞) * Tw) := tsum_le_tsum hterm
    _ = (∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        ((A : Set Site).encard : ℝ≥0∞)) * Tw := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun A => ?_
        ring
    _ = susceptibility L β * Tw := by
        rw [susceptibility, lintegral_comp_cluster_eq_tsum hβ (fun A => (A.encard : ℝ≥0∞))]

end Auxiliary583
end Z6

end
