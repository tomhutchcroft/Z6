module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.StoppedPairVolumeMomentBoundsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Spatial.PivotalPathSwitchingAux

/-! # Hölder bounds for normalized removal moments -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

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

private theorem interpolated_bound {t d G F : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 < d) (hG : 0 < G) (hF : 0 ≤ F)
    {m m₀ mJ : ℝ≥0∞} (hm : Interpolates t m m₀ mJ)
    (hm₀ : m₀ ≤ ENNReal.ofReal (6 * d)) (hmJ : mJ ≤ ENNReal.ofReal (F * G ^ (-2 : ℝ))) :
    m ≤ ENNReal.ofReal ((6 ^ (1 - t) * F ^ t) * d ^ (1 - t) * G ^ (-(2 * t))) := by
  refine hm.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hm₀ (sub_nonneg.mpr ht'))
    (ENNReal.rpow_le_rpow hmJ ht)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr ht'),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ht,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), Real.mul_rpow (by norm_num) hd.le,
    Real.mul_rpow hF (Real.rpow_nonneg hG.le _), ← Real.rpow_mul hG.le,
    show (-2 : ℝ) * t = -(2 * t) by ring]
  congr 1
  ring

private theorem scale_bound {t d G θ c A ν₀ : ℝ}
    (ht : 0 ≤ t) (hd : 0 < d) (hd' : d ≤ 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hG : c * d ^ θ ≤ G) (horder : (1 + 2 * θ) * t ≤ ν₀) :
    A * d ^ (1 - t) * G ^ (-(2 * t)) ≤ A * c ^ (-(2 * t)) * d ^ (1 - ν₀) := by
  calc
    _ ≤ A * d ^ (1 - t) * (c * d ^ θ) ^ (-(2 * t)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hG (by linarith)) (by positivity)
    _ = A * c ^ (-(2 * t)) * d ^ (1 - (1 + 2 * θ) * t) := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le]
      rw [mul_mul_mul_comm, ← Real.rpow_add hd]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith)) (by positivity)

set_option linter.unusedVariables false in
/-- `H q` and `C q` are the moments already divided by `G²χ³`. The double contact retains the pair of
endpoints on the exposed side, with its volume vertex integrated out. -/
theorem normalized_removal_moment_holder_bound_of_inputs
    (h_normalized_removal_high_moments :
      ∀ (q : ℝ) (hq : 0 ≤ q) (J : ℕ) (hJ : q < (J : ℝ))
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            H J ≤ ENNReal.ofReal (C₁ * (G ^ 2)⁻¹ * flowB L β ^ J) ∧
              C J ≤ ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ (J + 1)))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_scale_exponent_lower_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
        (hδ : δ ≤ 1e-8),
        ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (q ν₀ : ℝ) (hq : 0 ≤ q) (hν : 0 < ν₀) (J : ℕ) (hJ : q < (J : ℝ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (horder : (1 + 2 * (2 / 7 + 8 * δ)) * q / ν₀ ≤ (J : ℝ)) :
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
          H q ≤ bound ∧ C q ≤ bound ∧ bound ≤ ENNReal.ofReal (C₂ * d ^ (1 - ν₀)) := by
  obtain ⟨A, Lm, hm⟩ := h_normalized_removal_high_moments q hq J hJ δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, _, _, _, _, _, _, Lw, hw⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, Lg, hg⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Ls, hs⟩ := Auxiliary269.exists_entryJ_small hc₀ (η := 1) zero_lt_one
  let t : ℝ := q / J
  have hJpos : 0 < (J : ℝ) := hq.trans_lt hJ
  have ht : 0 ≤ t := div_nonneg hq hJpos.le
  have ht' : t < 1 := (div_lt_one hJpos).2 hJ
  let F := max A 1 * max M 1 ^ (J + 1) * 4
  let C₁ : ℝ := 6 ^ (1 - t) * F ^ t
  refine ⟨C₁, C₁ * c ^ (-(2 * t)), max (max Lm Lw) (max Lg (max Ls 1)), ?_⟩
  intro L hL T hist β hβ htime hT G χ ν a nχ normalizer H C d bound
  have hL1 : 1 ≤ L := by omega
  have htime' : entryS0 L / 2 ≤ flowTime L β := by
    have hnonneg : 0 ≤ entryS0 L := sq_nonneg _
    linarith
  obtain ⟨hb, _, _, _, hV, hmass, _⟩ := (hw L (by omega) T hist).2.2 β hβ htime' hT
  obtain ⟨hPfin, _, _, hP, hQ⟩ := hmass
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd : 0 < d := flowLambda_pos hL1 (by linarith) hβ'
  have hd' : d ≤ 1 :=
    (Auxiliary269.lambda_le_of_stopped hL1 hist hβ htime hT).2.trans (hs L (by omega) hL1)
  have hlower := hg L (by omega) T hist β hβ htime hT
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hlower
  have hG₂ : G ≤ 2 := Auxiliary69.flowG_le_two hβ hb hV
  have hχ : 0 < χ := chiReal_pos hβ'
  have hnorm : 0 < flowG L β ^ 2 * chiReal L β ^ 3 := by
    change 0 < G ^ 2 * χ ^ 3
    positivity
  have hH₀ : H 0 ≤ ENNReal.ofReal (3 * d) := by
    have he : H 0 = ENNReal.ofReal (lossQ L β) / normalizer := by
      simp only [H, ENNReal.rpow_zero, one_mul]
      rw [← removal_deficit_mass hL1 hβ]
      simp only [removalRow, sub_zero]
    simpa only [he, normalizer, ENNReal.ofReal_div_of_pos hnorm] using
      ENNReal.ofReal_le_ofReal hQ
  have hC₀ : C 0 ≤ ENNReal.ofReal (6 * d) := by
    have he : C 0 = lossP L β / normalizer := by
      simp only [C, ν, ENNReal.rpow_zero]
      rw [removal_contact_mass hβ]
    simpa only [he, normalizer, ENNReal.ofReal_div_of_pos hnorm, ENNReal.ofReal_toReal hPfin.ne]
      using ENNReal.ofReal_le_ofReal hP
  -- At q = 0 both interpolation inequalities are identities, even for zero mass.
  have hi : Interpolates t (H q) (H 0) (H J) ∧ Interpolates t (C q) (C 0) (C J) := by
    rcases hq.eq_or_lt with he | hp
    · simp [Interpolates, ← he, t]
    have htpos : 0 < t := div_pos hp hJpos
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
      exact interpolate_power hJpos _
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
          (contact_row_measurable hβ A nχ J)
        refine ae_of_all _ fun η => interpolate_tsum htpos ht' fun B =>
          interpolate_tsum htpos ht' fun u => ?_
        apply interpolate_mul ht ht'.le
        exact interpolate_tsum htpos ht' fun _ => interpolate_power hJpos _
  obtain ⟨hmH, hmC⟩ := hm L (by omega) T hist β hβ htime hT
  have hB : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG.le
  have hBM : flowB L β ≤ max M 1 :=
    ((hist.1.2.2.2 (β : ℝ) β.coe_nonneg hβ' htime' hT).2.2.2.2).trans (le_max_left _ _)
  have hM₁ : 1 ≤ max M 1 := le_max_right _ _
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hA₁ : 0 ≤ max A 1 := zero_le_one.trans (le_max_right _ _)
  have hpow : flowB L β ^ J ≤ max M 1 ^ (J + 1) :=
    (pow_le_pow_left₀ hB hBM J).trans (pow_le_pow_right₀ hM₁ (by omega))
  have hpow' : flowB L β ^ (J + 1) ≤ max M 1 ^ (J + 1) :=
    pow_le_pow_left₀ hB hBM _
  -- Use the bounded G to put both high moments on the G⁻² scale.
  have hGpow : G ^ (-(1 / 2) : ℝ) ≤ 4 * G ^ (-2 : ℝ) := by
    have hp : G ^ (3 / 2 : ℝ) ≤ 4 := calc
      _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hG.le hG₂ (by norm_num)
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num [Real.rpow_ofNat]
    calc
      _ = G ^ (3 / 2 : ℝ) * G ^ (-2 : ℝ) := by rw [← Real.rpow_add hG]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have hGinv : (G ^ 2)⁻¹ = G ^ (-2 : ℝ) := by rw [Real.rpow_neg hG.le, Real.rpow_ofNat]
  have hmajorize {m w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ max M 1 ^ (J + 1))
      (hm₀ : 0 ≤ m) (hm : m ≤ 4 * G ^ (-2 : ℝ)) : A * m * w ≤ F * G ^ (-2 : ℝ) := by
    have hn : 0 ≤ 4 * G ^ (-2 : ℝ) := by positivity
    calc
      _ ≤ max A 1 * (4 * G ^ (-2 : ℝ)) * max M 1 ^ (J + 1) :=
        mul_le_mul (mul_le_mul (le_max_left _ _) hm hm₀ hA₁) hw' hw (mul_nonneg hA₁ hn)
      _ = _ := by dsimp [F]; ring
  have hmH' : H J ≤ ENNReal.ofReal (F * G ^ (-2 : ℝ)) := by
    refine hmH.trans (ENNReal.ofReal_le_ofReal ?_)
    change A * (G ^ 2)⁻¹ * flowB L β ^ J ≤ _
    rw [hGinv]
    exact hmajorize (pow_nonneg hB _) hpow (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hmC' : C J ≤ ENNReal.ofReal (F * G ^ (-2 : ℝ)) :=
    hmC.trans (ENNReal.ofReal_le_ofReal (hmajorize (pow_nonneg hB _) hpow' (by positivity) hGpow))
  refine ⟨hH₀, hC₀, ?_, ?_, ?_⟩
  · simpa only [bound, C₁, t, mul_div_assoc] using
      interpolated_bound ht ht'.le hd hG hF hi.1
        (hH₀.trans (ENNReal.ofReal_le_ofReal (by linarith))) hmH'
  · simpa only [bound, C₁, t, mul_div_assoc] using
      interpolated_bound ht ht'.le hd hG hF hi.2 hC₀ hmC'
  · apply ENNReal.ofReal_le_ofReal
    change C₁ * d ^ (1 - t) * G ^ (-(2 * q / J)) ≤ _
    rw [mul_div_assoc]
    apply scale_bound ht hd hd' hc (by dsimp [C₁]; positivity) hlower
    dsimp [t]
    rw [← mul_div_assoc, div_le_iff₀ hJpos]
    exact (div_le_iff₀ hν).mp horder |>.trans_eq (mul_comm _ _)

end Z6
