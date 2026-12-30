module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.NormalizedRemovalPivotalMomentsOnHistoryAux

/-!
# Pivotal moments in removal measures on a general history

The fixed lower bound for G permits direct interpolation with the coarse normalized loss bound,
without requiring any stopped interval.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2991.NormalizedRemovalPivotalMomentsOnHistory

private abbrev Site := Fin 6 → ℤ

private theorem offDeficit_translate (L : ℕ) (β : ℝ≥0) (A : Finset Site) (i j z : Site) :
    offDeficit L β (A.image (· + z)) 1 1 (i + z) (j + z) = offDeficit L β A 1 1 i j := by
  unfold offDeficit
  rw [Auxiliary227.offMoment_image, Auxiliary227.offMoment_image]
  congr 2
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
      (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Auxiliary227.clusterOff_shiftConfig,
    (add_left_injective z).encard_image]
  have hf : Function.Injective (fun x : Site => x + z) := add_left_injective z
  exact if_congr (not_congr hf.image_injective.eq_iff) rfl rfl

private noncomputable def removalRow (L : ℕ) (β : ℝ≥0) (A : Finset Site) (a : Site) : ℝ≥0∞ :=
  ∑ c ∈ A, ∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
    ENNReal.ofReal (interaction L ((i : Site) - a) * interaction L ((j : Site) - c) *
      offDeficit L β A 1 1 i j)

private theorem removalRow_translate (L : ℕ) (β : ℝ≥0) (A : Finset Site) (a z : Site) :
    removalRow L β (A.image (· + z)) (a + z) = removalRow L β A a := by
  classical
  let e : {x : Site // x ∉ A} ≃ {x : Site // x ∉ A.image (· + z)} :=
    (Equiv.addRight z).subtypeEquiv fun x => by
      apply not_congr
      exact ⟨Finset.mem_image_of_mem _, fun hx => by
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
        exact add_right_cancel hxy ▸ hy⟩
  unfold removalRow
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun j => ?_
  change ENNReal.ofReal (interaction L ((i.1 + z) - (a + z)) *
    interaction L ((j.1 + z) - (c + z)) *
      offDeficit L β (A.image (· + z)) 1 1 (i.1 + z) (j.1 + z)) = _
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, offDeficit_translate]

private theorem root_weight_sum (L : ℕ) (A : Finset Site) (x : Site) :
    (∑' a : ↥A, ENNReal.ofReal (interaction L (x - a))) =
      ENNReal.ofReal (attachWeight L A x) := by
  rw [Finset.tsum_subtype A (fun a => ENNReal.ofReal (interaction L (x - a))), attachWeight,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]

private theorem sum_removalRows {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∑ a ∈ A, removalRow L β A a) = ENNReal.ofReal (boundaryDeficit L β A 1 1) := by
  let I := {i : Site // i ∉ A}
  have hsplit (a c : Site) (i j : I) :
      ENNReal.ofReal (interaction L ((i : Site) - a) * interaction L ((j : Site) - c) *
          offDeficit L β A 1 1 i j) =
        ENNReal.ofReal (interaction L ((i : Site) - a)) *
          (ENNReal.ofReal (interaction L ((j : Site) - c)) *
            ENNReal.ofReal (offDeficit L β A 1 1 i j)) := by
    rw [mul_assoc, ENNReal.ofReal_mul (Bridge.interaction_nonneg L _),
      ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
  have hrow (a : Site) :
      removalRow L β A a =
        ∑' i : I, ENNReal.ofReal (interaction L ((i : Site) - a)) *
          ∑' j : I, ENNReal.ofReal (attachWeight L A j) *
            ENNReal.ofReal (offDeficit L β A 1 1 i j) := by
    unfold removalRow
    rw [← Finset.tsum_subtype A]
    simp_rw [hsplit]
    rw [tsum_comm]
    refine tsum_congr fun i => ?_
    simp_rw [ENNReal.tsum_mul_left]
    congr 1
    rw [tsum_comm]
    refine tsum_congr fun j => ?_
    rw [ENNReal.tsum_mul_right, root_weight_sum]
  simp_rw [hrow]
  rw [← Finset.tsum_subtype A, tsum_comm]
  have hcombine (i : I) :
      (∑' a : ↥A, ENNReal.ofReal (interaction L ((i : Site) - a)) *
        ∑' j : I, ENNReal.ofReal (attachWeight L A j) *
          ENNReal.ofReal (offDeficit L β A 1 1 i j)) =
      ∑' j : I, ENNReal.ofReal
        (attachWeight L A i * attachWeight L A j * offDeficit L β A 1 1 i j) := by
    rw [ENNReal.tsum_mul_right, root_weight_sum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (attachWeight_nonneg L A i),
      ENNReal.ofReal_mul (attachWeight_nonneg L A j)]
  simp_rw [hcombine, boundaryDeficit]
  let S := Auxiliary47.attachCandidatesOff L A
  let f (i j : I) := attachWeight L A i * attachWeight L A j * offDeficit L β A 1 1 i j
  have hz₁ (i : I) (hi : i ∉ S) (j : I) : f i j = 0 := by
    simp [f, Auxiliary47.attachWeight_zero_of_notMem_off L A i hi]
  have hz₂ (j : I) (hj : j ∉ S) (i : I) : f i j = 0 := by
    simp [f, Auxiliary47.attachWeight_zero_of_notMem_off L A j hj]
  have hf (i j : I) : 0 ≤ f i j :=
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A i) (attachWeight_nonneg L A j))
      (Auxiliary47.offDeficit_nonneg hβ A 1 1 le_rfl le_rfl i j)
  change (∑' i : I, ∑' j : I, ENNReal.ofReal (f i j)) =
    ENNReal.ofReal (∑' i : I, ∑' j : I, f i j)
  rw [Auxiliary47.double_tsum_eq_finite S f hz₁ hz₂,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hf i j)]
  rw [tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hf i j), tsum_eq_sum (s := S)]
    intro j hj
    simp [hz₂ j hj]
  · intro i hi
    simp [hz₁ i hi]

private theorem removal_deficit_mass {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, finLift (fun A => removalRow L β A 0) (cluster ω 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (lossQ L β) := by
  let f (a : Site) (K : Set Site) :=
    finLift (fun A => removalRow L β A a) K / (K.encard : ℝ≥0∞)
  have hf (x a : Site) : Measurable fun ω => f a (cluster ω x) :=
    ((Auxiliary59.measurable_finLift_ennreal _).comp (Bridge.measurable_cluster x)).div
      (Auxiliary2965.measurable_size x)
  have hshift (a z : Site) (K : Set Site) : f (a + z) ((· + z) '' K) = f a K := by
    unfold f
    rw [(add_left_injective z).encard_image]
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      rw [← Finset.coe_image, finLift_coe, finLift_coe, removalRow_translate]
    · have hK' : ¬ ((· + z) '' K).Finite := fun h =>
        hK ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
      simp only [finLift, hK, hK', dite_false]
  -- Transport the root over its cluster with the inverse-volume weight.
  have htransport := Auxiliary2965.reroot_rows L β (fun _ a K => f a K) hf (fun _ => hshift)
  have hright :
      (∫⁻ ω, Auxiliary2965.size (cluster ω 0) * f 0 (cluster ω 0) ∂percolationMeasure L β) =
        ∫⁻ ω, finLift (fun A => removalRow L β A 0) (cluster ω 0) ∂percolationMeasure L β := by
    apply lintegral_congr_ae
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hzero := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    unfold f Auxiliary2965.size
    rw [mul_comm, ENNReal.div_mul_cancel hzero hfin]
  let g (K : Set Site) := finLift (fun A => boundaryDeficit L β A 1 1) K /
    (K.encard : ℝ≥0∞).toReal
  let h (K : Set Site) := finLift (fun A => ENNReal.ofReal (boundaryDeficit L β A 1 1)) K /
    (K.encard : ℝ≥0∞)
  have hleft :
      (∫⁻ ω, ∑' a : Site, (if a ∈ cluster ω 0 then f a (cluster ω 0) else 0)
        ∂percolationMeasure L β) =
      ∫⁻ ω, h (cluster ω 0) ∂percolationMeasure L β := by
    apply lintegral_congr_ae
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    rw [← hA]
    change (∑' a : Site, (A : Set Site).indicator (fun a => f a A) a) = _
    rw [← tsum_subtype]
    change (∑' a : ↥A, f a A) = _
    rw [Finset.tsum_subtype A (fun a => f a A)]
    simp only [f, h, finLift_coe, div_eq_mul_inv, ← Finset.sum_mul, sum_removalRows hβ]
  have hpoint :
      ∀ᵐ ω ∂percolationMeasure L β, h (cluster ω 0) = ENNReal.ofReal (g (cluster ω 0)) := by
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    have hc : 0 < (A.card : ℝ) := by
      have hmem := mem_cluster_self ω 0
      rw [← hA] at hmem
      exact_mod_cast Finset.card_pos.2 ⟨0, hmem⟩
    rw [← hA]
    simp only [g, h, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast]
  have hnonneg (K : Set Site) : 0 ≤ g K := by
    apply div_nonneg _ ENNReal.toReal_nonneg
    unfold finLift
    split_ifs with hK
    · exact Auxiliary47.boundaryDeficit_nonneg_of_off L β
        (fun U k l hk hl i j => Auxiliary47.offDeficit_nonneg hβ U k l hk hl i j)
        hK.toFinset 1 1 le_rfl le_rfl
    · exact le_rfl
  have hgi : Integrable (fun ω => g (cluster ω 0)) (percolationMeasure L β) := by
    have hm : Measurable fun ω => h (cluster ω 0) :=
      ((Auxiliary59.measurable_finLift_ennreal _).comp (Bridge.measurable_cluster 0)).div
        measurable_encard_cluster
    refine ⟨(hm.ennreal_toReal.aemeasurable.congr (hpoint.mono fun ω hω => by
      change (h (cluster ω 0)).toReal = _
      rw [hω, ENNReal.toReal_ofReal (hnonneg _)])).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let χ := (susceptibility L β).toReal
    have hle : (∫⁻ ω, ‖g (cluster ω 0)‖ₑ ∂percolationMeasure L β) ≤
        ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 * ENNReal.ofReal (χ ^ 2)
          ∂percolationMeasure L β := by
      apply lintegral_mono_ae
      filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
      obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
      have hcard : (1 : ℝ) ≤ A.card := by
        have hmem := mem_cluster_self ω 0
        rw [← hA] at hmem
        exact_mod_cast Finset.one_le_card.mpr ⟨0, hmem⟩
      rw [← hA, Real.eNorm_eq_ofReal (hnonneg _)]
      simp only [g, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine (div_le_self ?_ hcard).trans (Auxiliary47.boundaryDeficit_one_le_card_sq hL hβ A)
      exact Auxiliary47.boundaryDeficit_nonneg_of_off L β
        (fun U k l hk hl i j => Auxiliary47.offDeficit_nonneg hβ U k l hk hl i j) A 1 1 le_rfl le_rfl
    rw [lintegral_mul_const _ (measurable_encard_cluster.pow_const 2)] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (volumeMoment_lt_top hβ 2) ENNReal.ofReal_lt_top)
  rw [← hright, ← htransport, hleft, lintegral_congr_ae hpoint]
  exact (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun ω => hnonneg _)).symm

private theorem removal_contact_mass {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    rootBracket L β (fun _ C => finLift (fun C : Finset Site =>
      (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
        ∑' u : Fin 2 → (A : Set Site),
          (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
            ∑' _w : (A : Set Site), (1 : ℝ≥0∞)
        ∂percolationMeasure L β) C) = lossP L β := by
  let Φ (B C : Set Site) : ℝ≥0∞ :=
    if B.Finite then (B.encard : ℝ≥0∞) * mergeRate L C B ^ 2 else 0
  have hΦ : ∀ B C, ¬B.Finite → Φ B C = 0 := fun _ _ hB => ite_eq_right hB
  rw [lossP]
  simp_rw [pow_two, ← mul_assoc]
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun C B => mergeRate L C B)]
  have hcut :
      (∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
            mergeRate L (cluster ω 0) B.1 ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        Φ B.1 (cluster ω 0) ∂percolationMeasure L β := by
    apply lintegral_congr_ae
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    refine tsum_congr fun B => ?_
    obtain ⟨x, hx⟩ := B.2.1
    simp only [Φ, ite_eq_left (hx ▸ hω x), pow_two, mul_assoc]
  -- Condition on the root cluster and evaluate the two contacts in its exterior.
  rw [hcut, Auxiliary227.lintegral_pairs_eq_tsum hβ Φ hΦ]
  let F (C : Finset Site) : ℝ≥0∞ :=
    ∫⁻ ω, ∑' B : clustersOff C ω, Φ B.1 C ∂percolationMeasure L β
  have hsum (C : Finset Site) :
      (∫⁻ ω, ∑' A : clustersOff C ω, ∑' u : Fin 2 → (A : Set Site),
        (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
          ∑' _w : (A : Set Site), (1 : ℝ≥0∞) ∂percolationMeasure L β) = F C := by
    unfold F
    apply lintegral_congr_ae
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    refine tsum_congr fun A => ?_
    obtain ⟨x, hx, hA⟩ := A.2
    have hfin : A.1.Finite := hA ▸ (hω x).subset (cluster_mono (Auxiliary227.closeAt_le C ω) x)
    let w (a : A.1) := ENNReal.ofReal (attachWeight L C a)
    have hw : (∑' u : Fin 2 → A.1, ∏ i, w (u i)) = (∑' a, w a) ^ 2 := by
      rw [← (finTwoArrowEquiv A.1).symm.tsum_eq, tsum_prod']
      simp only [Fin.prod_univ_two]
      change (∑' a : A.1, ∑' b : A.1, w a * w b) = _
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pow_two]
    rw [ENNReal.tsum_set_const, mul_one, ENNReal.tsum_mul_right]
    change ((∑' u : Fin 2 → A.1, ∏ i, w (u i)) * (A.1.encard : ℝ≥0∞)) = Φ A.1 C
    rw [hw]
    change (∑' a : A.1, ENNReal.ofReal (attachWeight L C a)) ^ 2 *
      (A.1.encard : ℝ≥0∞) = Φ A.1 C
    rw [← Auxiliary49.mergeRate_finite_left]
    dsimp only [Φ]
    rw [ite_eq_left hfin, mul_comm]
  simp_rw [hsum]
  calc
    _ = ∫⁻ ω, finLift F (cluster ω 0) ∂percolationMeasure L β := by
      unfold rootBracket
      apply lintegral_congr_ae
      filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
      obtain ⟨C, hC⟩ := (hω 0).exists_finset_coe
      have hzero := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
      rw [← hC, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hzero
      simp only [← hC, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      rw [mul_comm, ENNReal.mul_div_cancel_right hzero (ENNReal.natCast_ne_top _)]
    _ = _ := by
      rw [lintegral_comp_cluster_eq_tsum hβ]
      exact tsum_congr fun C => by rw [finLift_coe]

private def Interpolates (t : ℝ) (x a b : ℝ≥0∞) : Prop :=
  x ≤ a ^ (1 - t) * b ^ t

private theorem holderExponents {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ((1 - t)⁻¹ : ℝ).HolderConjugate t⁻¹ := by
  apply Real.holderConjugate_iff.mpr
  constructor
  · exact (one_lt_inv₀ (by linarith)).mpr (by linarith)
  · simp

private theorem interpolate_mul {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (w : ℝ≥0∞) {x a b : ℝ≥0∞} (h : Interpolates t x a b) :
    Interpolates t (w * x) (w * a) (w * b) := by
  unfold Interpolates at *
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.mul_rpow_of_nonneg _ _ ht]
  calc
    w * x ≤ w * (a ^ (1 - t) * b ^ t) := by gcongr
    _ = (w ^ (1 - t) * a ^ (1 - t)) * (w ^ t * b ^ t) := by
      rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hs ht, sub_add_cancel,
        ENNReal.rpow_one]

private theorem interpolate_mul_right {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (w : ℝ≥0∞) {x a b : ℝ≥0∞} (h : Interpolates t x a b) :
    Interpolates t (x * w) (a * w) (b * w) := by
  simpa only [mul_comm w] using interpolate_mul ht ht' w h

private theorem interpolate_power {q : ℝ} {J : ℕ} (hJ : 0 < (J : ℝ)) (x : ℝ≥0∞) :
    Interpolates (q / J) (x ^ q) (x ^ (0 : ℝ)) (x ^ (J : ℝ)) := by
  have he : (J : ℝ) * (q / J) = q := by field_simp
  unfold Interpolates
  rw [ENNReal.rpow_zero, ENNReal.one_rpow, one_mul, ← ENNReal.rpow_mul, he]

private theorem interpolate_sum {ι : Type*} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (s : Finset ι) {f a b : ι → ℝ≥0∞} (h : ∀ i ∈ s, Interpolates t (f i) (a i) (b i)) :
    Interpolates t (∑ i ∈ s, f i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  refine (Finset.sum_le_sum h).trans ?_
  simpa only [one_div, inv_inv, ← ENNReal.rpow_mul, mul_inv_cancel₀ (sub_ne_zero.mpr ht'.ne'),
    mul_inv_cancel₀ ht.ne', ENNReal.rpow_one] using
    ENNReal.inner_le_Lp_mul_Lq s (fun i => a i ^ (1 - t)) (fun i => b i ^ t)
      (holderExponents ht ht')

private theorem interpolate_tsum {ι : Type*} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {f a b : ι → ℝ≥0∞} (h : ∀ i, Interpolates t (f i) (a i) (b i)) :
    Interpolates t (∑' i, f i) (∑' i, a i) (∑' i, b i) := by
  unfold Interpolates
  rw [tsum_eq_iSup_sum (f := f)]
  exact iSup_le fun s => (interpolate_sum ht ht' s (fun i _ => h i)).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum _) (by linarith))
      (ENNReal.rpow_le_rpow (sum_le_tsum _) ht.le))

private theorem interpolate_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) {f a b : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (h : ∀ᵐ i ∂μ, Interpolates t (f i) (a i) (b i)) :
    Interpolates t (∫⁻ i, f i ∂μ) (∫⁻ i, a i ∂μ) (∫⁻ i, b i ∂μ) := by
  refine (lintegral_mono_ae h).trans ?_
  simpa only [Pi.mul_apply, one_div, inv_inv, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ (sub_ne_zero.mpr ht'.ne'), mul_inv_cancel₀ ht.ne', ENNReal.rpow_one] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ (holderExponents ht ht')
      (ha.pow_const (1 - t)) (hb.pow_const t)

private theorem interpolate_finLift {t : ℝ} {f a b : Finset Site → ℝ≥0∞}
    (h : ∀ A, Interpolates t (f A) (a A) (b A)) (B : Set Site) :
    Interpolates t (finLift f B) (finLift a B) (finLift b B) := by
  by_cases hB : B.Finite
  · simpa only [finLift, dite_eq_left hB] using h hB.toFinset
  · simp [finLift, hB, Interpolates]

private theorem pivotal_power_measurable (u v : Site) (n r : ℝ) :
    Measurable fun ω => ENNReal.ofReal ((pivotalDist ω u v : ℝ) / n) ^ r :=
  (ENNReal.measurable_ofReal.comp (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (Auxiliary107.pivotalDist_measurable u v)).div_const _)).pow_const _

private theorem contact_row_measurable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (n r : ℝ) :
    AEMeasurable (fun ω =>
      ∑' B : clustersOff A ω, ∑' u : Fin 2 → (B : Set Site),
        (∏ i, ENNReal.ofReal (attachWeight L A (u i))) *
          ∑' _w : (B : Set Site),
            ENNReal.ofReal ((pivotalDist (closeAt A ω) (u 0) (u 1) : ℝ) / n) ^ r)
      (percolationMeasure L β) := by
  let row (B : Set Site) (ω : Bond → Bool) :=
    ∑' u : Fin 2 → B, (∏ i, ENNReal.ofReal (attachWeight L A (u i))) *
      ∑' _w : B, ENNReal.ofReal ((pivotalDist (closeAt A ω) (u 0) (u 1) : ℝ) / n) ^ r
  have hm (B : Set Site) : Measurable (row B) :=
    Measurable.tsum fun u : Fin 2 → B => measurable_const.mul
      (Measurable.tsum fun _w : B => (pivotal_power_measurable _ _ _ _).comp (measurable_closeAt A))
  have hsum : Measurable fun ω : Bond → Bool =>
      ∑' B : Finset Site, {η | (B : Set Site) ∈ clustersOff A η}.indicator (row B) ω :=
    Measurable.tsum fun B => (hm B).indicator (Auxiliary45.measurableSet_mem_clustersOff A B)
  refine hsum.aemeasurable.congr ?_
  filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
  let F (B : Set Site) := if B.Finite then row B ω else 0
  have hcut (B : clustersOff A ω) : B.1.Finite := by
    obtain ⟨x, _, hx⟩ := B.2
    exact hx ▸ (hω x).subset (cluster_mono (Auxiliary227.closeAt_le A ω) x)
  calc
    _ = ∑' B : Finset Site, (clustersOff A ω).indicator F B := by
      refine tsum_congr fun B => ?_
      by_cases hB : (B : Set Site) ∈ clustersOff A ω <;>
        simp [F, hB, B.finite_toSet]
    _ = ∑' B : clustersOff A ω, F B := by
      exact (Auxiliary45.tsum_clustersOff_eq_finset A ω F (fun B hB => ite_eq_right hB)).symm
    _ = _ := tsum_congr fun B => ite_eq_left (hcut B)

private theorem interpolate_loss {t ν₀ j C₀ : ℝ} {x x₀ xr R : ℝ≥0∞}
    (ht : 0 ≤ t) (ht' : t < 1) (htν : t ≤ ν₀) (hj : 0 < j) (hj' : j ≤ 1)
    (hC₀ : 0 < C₀) (hR : R ≠ ⊤) (hx : Interpolates t x x₀ xr)
    (hx₀ : x₀ ≤ ENNReal.ofReal (C₀ * j)) (hxr : xr ≤ R) :
    x ≤ ENNReal.ofReal ((C₀ ^ (1 - t) * R.toReal ^ t) * j ^ (1 - ν₀)) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
  refine hx.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hx₀ hs)
    (ENNReal.rpow_le_rpow hxr ht)).trans ?_)
  have hr : R ^ t = ENNReal.ofReal (R.toReal ^ t) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ht, ENNReal.ofReal_toReal hR]
  rw [hr, ENNReal.ofReal_rpow_of_nonneg (mul_pos hC₀ hj).le hs,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hC₀.le hj.le, mul_right_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hj hj' (sub_le_sub_left htν 1)) (by positivity))

end Auxiliary2991.NormalizedRemovalPivotalMomentsOnHistory
open Auxiliary2991.NormalizedRemovalPivotalMomentsOnHistory

-- Keep the stopped-window premise intact. Its entry hypotheses are unavailable
-- here, so the interpolation below uses the pointwise estimates directly.
set_option linter.unusedVariables false in
/-- `H q` and `C q` are the moments already divided by `G²χ³`. The double contact retains the pair of
endpoints on the exposed side, with its volume vertex integrated out. The sufficiently high fixed
volume order is a proof dependency of `base:moments` chosen before the range cutoff. -/
theorem normalized_removal_pivotal_moments_on_history_of_inputs
    (h_normalized_removal_moment_holder_bound :
      ∀ (q ν₀ : ℝ) (hq : 0 ≤ q) (hν : 0 < ν₀) (J : ℕ) (hJ : q < (J : ℝ))
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
        (horder : (1 + 2 * (2 / 7 + 8 * δ)) * q / ν₀ ≤ (J : ℝ)),
        ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let ν (j : ℕ)
                (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
                (C.card : ℝ≥0∞) * ∫⁻ ω,
                  ∑' A : clustersOff C ω,
                    ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                      (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                        ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
                  ∂percolationMeasure L β) C) /
                ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
            let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := G * χ / a
            let normalizer := ENNReal.ofReal (G ^ 2 * χ ^ 3)
            let H (q : ℝ) :=
              (∫⁻ ω, finLift (fun A : Finset (Fin 6 → ℤ) =>
                ∑ c ∈ A, ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / nχ) ^ q *
                  ∑' (i : {i : Fin 6 → ℤ // i ∉ A}) (j : {j : Fin 6 → ℤ // j ∉ A}),
                    ENNReal.ofReal (interaction L i * interaction L ((j : Fin 6 → ℤ) - c) *
                      offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) / normalizer
            let C (q : ℝ) :=
              ν 1 (fun ω _ u _ => ENNReal.ofReal ((pivotalDist ω (u 0) (u 1) : ℝ) / nχ) ^ q)
            let d := flowLambda L β
            let bound := ENNReal.ofReal (C₁ * d ^ (1 - q / J) * G ^ (-(2 * q / J)))
            H 0 ≤ ENNReal.ofReal (3 * d) ∧ C 0 ≤ ENNReal.ofReal (6 * d) ∧
              H q ≤ bound ∧ C q ≤ bound ∧ bound ≤ ENNReal.ofReal (C₂ * d ^ (1 - ν₀)))
    (q ν₀ : ℝ) (hq : 0 ≤ q) (hν : 0 < ν₀)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C₁ : ℝ, ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        c₀ ≤ G ∧ flowB L β ≤ M ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ))) →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let G := flowG L β
        let χ := chiReal L β
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let normalizer := ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let H (q : ℝ) :=
          (∫⁻ ω, finLift (fun A : Finset (Fin 6 → ℤ) =>
            ∑ c ∈ A, ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / nχ) ^ q *
              ∑' (i : {i : Fin 6 → ℤ // i ∉ A}) (j : {j : Fin 6 → ℤ // j ∉ A}),
                ENNReal.ofReal (interaction L i * interaction L ((j : Fin 6 → ℤ) - c) *
                  offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) / normalizer
        let C (q : ℝ) :=
          ν 1 (fun ω _ u _ => ENNReal.ofReal ((pivotalDist ω (u 0) (u 1) : ℝ) / nχ) ^ q)
        let bound := ENNReal.ofReal (C₁ * j ^ (1 - ν₀))
        H 0 = ENNReal.ofReal (lossQ L β) / normalizer ∧ C 0 = lossP L β / normalizer ∧
          H q ≤ bound ∧ C q ≤ bound ∧ 2 * H q + C q ≤ bound := by
  clear h_normalized_removal_moment_holder_bound
  obtain ⟨r, hr⟩ := exists_nat_gt (max q (q / ν₀))
  have hqr := (le_max_left _ _).trans_lt hr
  have hrpos : 0 < (r : ℝ) := hq.trans_lt hqr
  have hr₁ : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hrpos.ne')
  let t := q / r
  have ht : 0 ≤ t := div_nonneg hq hrpos.le
  have ht' : t < 1 := (div_lt_one hrpos).mpr hqr
  have htν : t ≤ ν₀ := by
    rw [show t = q / r from rfl, div_le_iff₀ hrpos, mul_comm]
    exact (div_le_iff₀ hν).mp ((le_max_right _ _).trans hr.le)
  obtain ⟨R, hR, high_bound⟩ := high r hr₁ c₀ C₀ M hc₀ Cmom Cpiv
  let D := C₀ ^ (1 - t) * R.toReal ^ t
  refine ⟨2 * r + 5, by omega, 1, zero_lt_one, 3 * D, 1 / 2,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  intro L hL a₀ b j _ hj hj₀ _ X S history β hS _ G χ ν a nχ normalizer H C bound
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := hS.1
  obtain ⟨hGc, hM, hη, hPfin, hloss, hhalf, _, hvol, hpiv⟩ := history β hS
  have hj' : j ≤ 1 := by linarith
  have hη₁ : eta1 L β ≤ ENNReal.ofReal C₀ :=
    (le_self_add.trans le_self_add).trans (hη.trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC₀.le hj')))
  obtain ⟨hrH, hrC⟩ := high_bound L hL β hβ hhalf hGc hM hη₁ hvol hpiv
  have hG : 0 < G := hc₀.trans_le hGc
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hn : 0 < G ^ 2 * χ ^ 3 := by positivity
  have hQ : 0 ≤ lossQ L β := Auxiliary47.lossQ_nonneg_of_boundary L β
    (Auxiliary47.boundaryDeficit_nonneg_of_off L β
      (fun U k l hk hl i j => Auxiliary47.offDeficit_nonneg hβ U k l hk hl i j))
  have hHmass : H 0 = ENNReal.ofReal (lossQ L β) / normalizer := by
    simp only [H, ENNReal.rpow_zero, one_mul]
    rw [← removal_deficit_mass hL hβ]
    simp only [removalRow, sub_zero]
  have hCmass : C 0 = lossP L β / normalizer := by
    simp only [C, ν, ENNReal.rpow_zero]
    rw [removal_contact_mass hβ]
  have hH₀ : H 0 ≤ ENNReal.ofReal (C₀ * j) := by
    rw [hHmass, show normalizer = ENNReal.ofReal (G ^ 2 * χ ^ 3) from rfl,
      ← ENNReal.ofReal_div_of_pos hn]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (le_add_of_nonneg_left ENNReal.toReal_nonneg) hn.le).trans hloss)
  have hC₀' : C 0 ≤ ENNReal.ofReal (C₀ * j) := by
    rw [hCmass, show normalizer = ENNReal.ofReal (G ^ 2 * χ ^ 3) from rfl,
      ← ENNReal.ofReal_toReal hPfin.ne, ← ENNReal.ofReal_div_of_pos hn]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hQ) hn.le).trans hloss)
  -- At q = 0 both interpolation inequalities are identities, even for zero mass.
  have hi : Interpolates t (H q) (H 0) (H r) ∧ Interpolates t (C q) (C 0) (C r) := by
    rcases hq.eq_or_lt with he | hp
    · simp [Interpolates, ← he, t]
    have htpos : 0 < t := div_pos hp hrpos
    constructor
    · simp only [H, div_eq_mul_inv]
      apply interpolate_mul_right ht ht'.le
      apply interpolate_lintegral htpos ht'
      case ha | hb =>
        apply aemeasurable_comp_cluster hβ
        intro A
        simp only [finLift_coe]
        exact Finset.measurable_sum _ fun z _ => (pivotal_power_measurable _ _ _ _).mul_const _
      refine ae_of_all _ fun ω => interpolate_finLift (fun A => ?_) _
      apply interpolate_sum htpos ht'
      intro z _
      apply interpolate_mul_right ht ht'.le
      exact interpolate_power hrpos _
    · simp only [C, ν, rootBracket, div_eq_mul_inv]
      apply interpolate_mul_right ht ht'.le
      apply interpolate_lintegral htpos ht'
      case ha | hb =>
        exact (aemeasurable_comp_cluster' hβ _).mul measurable_encard_cluster.inv.aemeasurable
      case h =>
        refine ae_of_all _ fun ω => ?_
        apply interpolate_mul_right ht ht'.le
        refine interpolate_finLift (fun A => ?_) _
        apply interpolate_mul ht ht'.le
        apply interpolate_lintegral htpos ht' (contact_row_measurable hβ A nχ 0)
          (contact_row_measurable hβ A nχ r)
        refine ae_of_all _ fun η => interpolate_tsum htpos ht' fun B =>
          interpolate_tsum htpos ht' fun u => ?_
        apply interpolate_mul ht ht'.le
        exact interpolate_tsum htpos ht' fun _ => interpolate_power hrpos _
  have hH := interpolate_loss ht ht' htν hj hj' hC₀ hR hi.1 hH₀ hrH
  have hC := interpolate_loss ht ht' htν hj hj' hC₀ hR hi.2 hC₀' hrC
  have hsum := add_le_add (mul_le_mul_right hH (2 : ℝ≥0∞)) hC
  have hthree (d x : ℝ) :
      2 * ENNReal.ofReal (d * x) + ENNReal.ofReal (d * x) = ENNReal.ofReal ((3 * d) * x) := by
    calc
      _ = (2 + 1) * ENNReal.ofReal (d * x) := by rw [add_mul, one_mul]
      _ = ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal (d * x) := by norm_num
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
  rw [hthree] at hsum
  refine ⟨hHmass, hCmass, ?_, ?_, hsum⟩
  · exact (by rw [two_mul]; exact le_self_add.trans le_self_add : H q ≤ 2 * H q + C q).trans hsum
  · exact le_add_self.trans hsum

end Z6
