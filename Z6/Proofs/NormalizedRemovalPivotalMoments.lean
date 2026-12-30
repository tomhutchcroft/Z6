module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Entry
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LastVisitPairDeletionBound

/-! # Pivotal moments in removal measures -/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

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

set_option linter.unusedVariables false in
/-- `H q` and `C q` are the moments already divided by `G²χ³`. The double contact retains the pair of
endpoints on the exposed side, with its volume vertex integrated out. The sufficiently high fixed
volume order is a proof dependency of `base:moments` chosen before the range cutoff. -/
theorem normalized_removal_pivotal_moments_of_inputs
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
              H q ≤ bound ∧ C q ≤ bound ∧ bound ≤ ENNReal.ofReal (C₂ * d ^ (1 - ν₀))) (q ν₀ : ℝ) (hq : 0 ≤ q) (hν : 0 < ν₀)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
        let bound := ENNReal.ofReal (C₁ * flowLambda L β ^ (1 - ν₀))
        H 0 = ENNReal.ofReal (lossQ L β) / normalizer ∧ C 0 = lossP L β / normalizer ∧
          H q ≤ bound ∧ C q ≤ bound ∧ 2 * H q + C q ≤ bound := by
  have ⟨J, hJ⟩ := exists_nat_gt (max q ((1 + 2 * (2 / 7 + 8 * δ)) * q / ν₀))
  obtain ⟨_, D, L₀, hholder⟩ := h_normalized_removal_moment_holder_bound q ν₀ hq hν J
    ((le_max_left _ _).trans_lt hJ) δ M c₀ K K' hδ hc₀ hc₀₁
    ((le_max_right _ _).trans hJ.le)
  refine ⟨3 * D, max L₀ 1, ?_⟩
  intro L hL T hhist β hβ hs ht
  obtain ⟨_, _, hH, hC, hbound⟩ := hholder L ((le_max_left _ _).trans hL) T hhist β hβ hs ht
  dsimp only
  have hsum := add_le_add (mul_le_mul_right (hH.trans hbound) (2 : ℝ≥0∞)) (hC.trans hbound)
  have hthree (x : ℝ) :
      2 * ENNReal.ofReal (D * x) + ENNReal.ofReal (D * x) = ENNReal.ofReal ((3 * D) * x) := by
    calc
      _ = (2 + 1) * ENNReal.ofReal (D * x) := by rw [add_mul, one_mul]
      _ = ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal (D * x) := by norm_num
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
  rw [hthree] at hsum
  refine ⟨?_, ?_, ?_, ?_, hsum⟩
  · congr 1
    simpa only [ENNReal.rpow_zero, one_mul, removalRow, sub_zero] using
      removal_deficit_mass ((le_max_right _ _).trans hL) hβ
  · congr 1
    simpa only [ENNReal.rpow_zero] using removal_contact_mass hβ
  · exact (by rw [two_mul]; exact le_self_add.trans le_self_add : _ ≤ _).trans hsum
  · exact le_add_self.trans hsum

end Z6
