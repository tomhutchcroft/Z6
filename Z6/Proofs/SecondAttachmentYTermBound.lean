module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Common.PairBracket
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # The squared merger loss in the second attachment equation -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

private abbrev SiteAlt := Fin 6 → ℤ

private theorem lossSum_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset SiteAlt) :
    ∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A 2 x - offMoment L β (A ∪ C) 2 x) < ⊤ := by
  classical
  let w (x : SiteAlt) := ENNReal.ofReal (attachWeight L A x) * offMoment L β A 2 x
  refine lt_of_le_of_lt (b := attachMoment L β A 2) ?_ (Auxiliary867.attachMoment_lt_top hβ A 2)
  unfold attachMoment
  change _ ≤ ∑' x : ↥((A : Set SiteAlt)ᶜ), w x
  rw [tsum_subtype]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_notMem (show x ∉ (A : Set SiteAlt)ᶜ from fun h => h hx),
      offMoment_of_mem L β hx (by decide : 2 ≠ 0), zero_tsub, mul_zero]
  · rw [Set.indicator_of_mem (show x ∈ (A : Set SiteAlt)ᶜ from hx)]
    dsimp only [w]
    gcongr
    exact tsub_le_self

private theorem ofReal_square_sum_le (z w : ℝ≥0∞) (hz : z ≠ ⊤) (hw : w ≠ ⊤) :
    ENNReal.ofReal ((z.toReal + w.toReal)^2) ≤ 2 * z^2 + 2 * w^2 := by
  have h : (z.toReal + w.toReal)^2 ≤ 2 * z.toReal^2 + 2 * w.toReal^2 := by
    nlinarith [sq_nonneg (z.toReal - w.toReal)]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hz, ENNReal.ofReal_toReal hw] at h'
  simpa using h'

private theorem weighted_square (a b k q : ℝ≥0∞) (ha : a ≠ 0) (ha' : a ≠ ⊤)
    (hb : b ≠ 0) (hb' : b ≠ ⊤) (hk : k ≠ 0) (hk' : k ≠ ⊤) :
    k ^ 2 * (a * b * ((a / b) * (q / (k * a)) ^ 2)) = q ^ 2 := by
  calc
    _ = (b * (a / b)) * a * k ^ 2 * (q / (k * a)) ^ 2 := by ac_rfl
    _ = (k * a * (q / (k * a))) ^ 2 := by
      rw [ENNReal.mul_div_cancel hb hb', mul_pow, mul_pow, pow_two a]
      ac_rfl
    _ = _ := by
      rw [ENNReal.mul_div_cancel (mul_ne_zero hk ha) (ENNReal.mul_ne_top hk' ha')]

private theorem offMoment_two_translate (L : ℕ) (β : ℝ≥0) (A : Finset SiteAlt)
    (x z : SiteAlt) :
    offMoment L β (A.image (· + z)) 2 (x + z) = offMoment L β A 2 x := by
  classical
  have hx : x + z ∈ A.image (· + z) ↔ x ∈ A := by
    simp only [Finset.mem_image, add_right_cancel_iff, exists_eq_right]
  by_cases h : x ∈ A
  · rw [offMoment_of_mem L β h (by decide : 2 ≠ 0),
      offMoment_of_mem L β (hx.mpr h) (by decide : 2 ≠ 0)]
  unfold offMoment
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp_emb (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  have hclose : closeAt (A.image (· + z)) (shiftConfig z ω) =
      shiftConfig z (closeAt A ω) := by
    funext b
    obtain ⟨e, rfl⟩ := (bondTranslate z).surjective b
    rw [shiftConfig_apply_bondTranslate]
    have htouch : (∃ a ∈ A.image (· + z), a ∈ (bondTranslate z e).1) ↔
        (∃ a ∈ A, a ∈ e.1) := by
      change (∃ a ∈ A.image (· + z), a ∈ e.1.map (· + z)) ↔ _
      simp only [Finset.mem_image, Sym2.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, he⟩
        exact ⟨a, ha, add_right_cancel he ▸ hb⟩
      · rintro ⟨a, ha, he⟩
        exact ⟨a + z, ⟨a, ha, rfl⟩, a, he, rfl⟩
    simp only [closeAt, htouch, shiftConfig_apply_bondTranslate]
  simp only [clusterOff_of_notMem h, clusterOff_of_notMem (mt hx.mp h), hclose,
    cluster_shiftConfig, (add_left_injective z).encard_image]

private theorem ae_clusters_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ x : SiteAlt, (cluster ω x).Finite := by
  rw [ae_all_iff]
  intro x
  filter_upwards [(measurePreserving_shiftConfig L β (-x)).quasiMeasurePreserving.ae
    (ae_encard_cluster_ne_top hβ)] with ω hω
  have hshift : cluster (shiftConfig (-x) ω) 0 = (· + -x) '' cluster ω x := by
    simpa only [add_neg_cancel] using cluster_shiftConfig (-x) ω x
  change ((cluster (shiftConfig (-x) ω) 0).encard : ℝ≥0∞) ≠ ⊤ at hω
  rw [hshift, (add_left_injective (-x)).encard_image] at hω
  exact Set.encard_ne_top_iff.mp (by exact_mod_cast hω)

open Classical in
private noncomputable def pairContact (L : ℕ) (F : Set SiteAlt → Set SiteAlt → ℝ≥0∞)
    (ω : Bond → Bool) (x y : SiteAlt) : ℝ≥0∞ :=
  if cluster ω x = cluster ω y then 0
  else mergeRate L (cluster ω x) (cluster ω y) * F (cluster ω x) (cluster ω y)

private theorem aemeasurable_pairContact {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set SiteAlt → Set SiteAlt → ℝ≥0∞)
    (x y : SiteAlt) : AEMeasurable (fun ω => pairContact L F ω x y) (percolationMeasure L β) := by
  classical
  let s (z : SiteAlt) (A : Finset SiteAlt) := {ω : Bond → Bool | cluster ω z = (A : Set SiteAlt)}
  let v (A C : Finset SiteAlt) :=
    if (A : Set SiteAlt) = C then 0 else mergeRate L A C * F A C
  let f (A C : Finset SiteAlt) :=
    (s x A ∩ s y C).indicator (fun _ => v A C)
  have hm (A C : Finset SiteAlt) : Measurable (f A C) :=
    measurable_const.indicator ((measurableSet_cluster_eq x A).inter (measurableSet_cluster_eq y C))
  have hsum : Measurable (fun ω => ∑' A, ∑' C, f A C ω) :=
    Measurable.tsum fun A => Measurable.tsum fun C => hm A C
  refine hsum.aemeasurable.congr ?_
  filter_upwards [ae_clusters_finite hβ] with ω hω
  obtain ⟨A, hA⟩ := (hω x).exists_finset_coe
  obtain ⟨C, hC⟩ := (hω y).exists_finset_coe
  have hmx : ω ∈ s x A := hA.symm
  have hmy : ω ∈ s y C := hC.symm
  rw [tsum_eq_single A]
  · rw [tsum_eq_single C]
    · have hmxy : ω ∈ s x A ∩ s y C := ⟨hmx, hmy⟩
      rw [show f A C ω = v A C from Set.indicator_of_mem hmxy _]
      simp only [pairContact, ← hA, ← hC, v]
    · intro D hD
      apply Set.indicator_of_notMem
      exact fun h => hD (Finset.coe_injective (h.2.symm.trans hmy))
  · intro D hD
    apply tsum_eq_zero_iff.mpr
    intro C'
    apply Set.indicator_of_notMem
    exact fun h => hD (Finset.coe_injective (h.1.symm.trans hmx))

private theorem pairContact_sum (L : ℕ) (F : Set SiteAlt → Set SiteAlt → ℝ≥0∞)
    (ω : Bond → Bool) :
    (∑' y, pairContact L F ω 0 y) =
      ∑' C : {C : Set SiteAlt // C ∈ clusters ω ∧ C ≠ cluster ω 0},
        (C.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) C.1 * F (cluster ω 0) C.1 := by
  classical
  let S : Set (Set SiteAlt) := {C | C ∈ clusters ω ∧ C ≠ cluster ω 0}
  change _ = ∑' C : S, (C.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) C.1 * F (cluster ω 0) C.1
  rw [← tsum_fiberwise (fun y => pairContact L F ω 0 y) (cluster ω),
    tsum_subtype S (fun C => (C.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) C * F (cluster ω 0) C)]
  refine tsum_congr fun C => ?_
  by_cases hC : C ∈ S
  · rw [Set.indicator_of_mem hC]
    have hC' : C ∈ clusters ω ∧ C ≠ cluster ω 0 := hC
    have hfiber : cluster ω ⁻¹' {C} = C := by
      obtain ⟨c, hc⟩ := hC'.1
      ext y
      change cluster ω y = C ↔ y ∈ C
      exact ⟨fun he => he ▸ mem_cluster_self ω y, fun hy =>
        (cluster_eq_of_mem (hc.symm ▸ hy)).trans hc⟩
    calc
      _ = ∑' _ : ↥(cluster ω ⁻¹' {C}), mergeRate L (cluster ω 0) C * F (cluster ω 0) C := by
        refine tsum_congr fun y => ?_
        have hy : cluster ω y = C := y.2
        simp only [pairContact, hy, Ne.symm hC'.2, ite_false]
      _ = _ := by rw [hfiber, ENNReal.tsum_set_const, mul_assoc]
  · rw [Set.indicator_of_notMem hC]
    refine tsum_eq_zero_iff.mpr fun y => ?_
    have hy : cluster ω y = C := y.2
    have he : C = cluster ω 0 := by
      by_contra hn
      exact hC ⟨⟨y, hy⟩, hn⟩
    simp only [pairContact, hy, he, ite_true]

private theorem bracket_eq_lintegral_pairContact {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set SiteAlt → Set SiteAlt → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set SiteAlt // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.1.encard : ℝ≥0∞) * mergeRate L A C.1 * F A C.1) =
      ∫⁻ ω, ∑' y, pairContact L F ω 0 y ∂percolationMeasure L β := by
  unfold rootBracket
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
  have h0 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  simp only [pairContact_sum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun C => ?_
  calc
    _ = ((cluster ω 0).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹ *
        ((C.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) C.1 * F (cluster ω 0) C.1) := by
      ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 hω, one_mul]

private theorem integral_pairContact_swap {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set SiteAlt → Set SiteAlt → ℝ≥0∞)
    (hF : ∀ (z : SiteAlt) A C, F ((· + z) '' A) ((· + z) '' C) = F A C) :
    (∫⁻ ω, ∑' y, pairContact L F ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' y, pairContact L (fun A C => F C A) ω 0 y ∂percolationMeasure L β := by
  classical
  rw [lintegral_tsum (aemeasurable_pairContact hβ F 0),
    lintegral_tsum (aemeasurable_pairContact hβ (fun A C => F C A) 0),
    ← (Equiv.neg SiteAlt).tsum_eq (fun y =>
      ∫⁻ ω, pairContact L (fun A C => F C A) ω 0 y ∂percolationMeasure L β)]
  refine tsum_congr fun y => ?_
  change _ = ∫⁻ ω, pairContact L (fun A C => F C A) ω 0 (-y) ∂percolationMeasure L β
  rw [← (measurePreserving_shiftConfig L β (-y)).lintegral_comp_emb
    (shiftConfig (-y)).measurableEmbedding (fun ω => pairContact L (fun A C => F C A) ω 0 (-y))]
  refine lintegral_congr fun ω => ?_
  have hfirst : cluster (shiftConfig (-y) ω) 0 = (· + -y) '' cluster ω y := by
    simpa only [add_neg_cancel] using cluster_shiftConfig (-y) ω y
  have hsecond : cluster (shiftConfig (-y) ω) (-y) = (· + -y) '' cluster ω 0 := by
    simpa only [zero_add] using cluster_shiftConfig (-y) ω (0 : SiteAlt)
  have hrate (A C : Set SiteAlt) :
      mergeRate L ((· + -y) '' C) ((· + -y) '' A) = mergeRate L A C := by
    unfold mergeRate
    calc
      _ = ∑' c : C, ∑' a : A, ENNReal.ofReal (interaction L (c - a)) := by
        rw [tsum_image (fun c : SiteAlt =>
          ∑' a : (· + -y) '' A, ENNReal.ofReal (interaction L (a - c)))
          (add_left_injective (-y)).injOn]
        refine tsum_congr fun c : C => ?_
        rw [tsum_image (fun a : SiteAlt => ENNReal.ofReal (interaction L (a - (c + -y))))
          (add_left_injective (-y)).injOn]
        refine tsum_congr fun a => ?_
        rw [add_sub_add_right_eq_sub, ← neg_sub, Bridge.interaction_neg]
      _ = _ := tsum_comm
  simp only [pairContact, hfirst, hsecond,
    (add_left_injective (-y)).image_injective.eq_iff, hF, hrate]
  by_cases h : cluster ω 0 = cluster ω y
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false]

theorem second_attachment_Y_term_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let Y₂ := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => ENNReal.ofReal ((ℓ 2 A' C' + ℓ 2 C' A') ^ 2)) C) A)
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ' := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ' m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    Y₂ ≤ ENNReal.ofReal (flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2) *
      (4 * sq) := by
  classical
  intro Site ℓ Y₂ E ℓ' loss sq
  let G := flowG L β
  let M := (volumeSecondMoment L β).toReal
  let χ := chiReal L β
  let k := ENNReal.ofReal (G * M)
  let n := ENNReal.ofReal (G * χ ^ 2)
  let F (A C : Set SiteAlt) := ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2
  let B (f : Set SiteAlt → Set SiteAlt → ℝ≥0∞) :=
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set SiteAlt // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.1.encard : ℝ≥0∞) * mergeRate L A C.1 * f A C.1)
  let J (f : Set SiteAlt → Set SiteAlt → ℝ≥0∞) :=
    ∫⁻ ω, ∑' y, pairContact L f ω 0 y ∂percolationMeasure L β
  have hG : 0 < G := Auxiliary243.flowG_pos hL hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hM : 0 < M := by
    dsimp only [M]
    rw [volumeSecondMoment_toReal_eq hβ]
    exact mul_pos hχ (zero_lt_one.trans_le (one_le_zetaReal hβ'))
  have hGM := mul_pos hG hM
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr hGM).ne'
  have hk' : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn : n ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  have hn' : n ≠ ⊤ := ENNReal.ofReal_ne_top

  -- The pair weight cancels both size factors in the normalized square.
  have hweight (A C : Finset SiteAlt) (ha : A.Nonempty) (hc : C.Nonempty) :
      k ^ 2 * ((A.card : ℝ≥0∞) * (C.card : ℝ≥0∞) * F A C) = (ℓ' 2 A C) ^ 2 := by
    have ha0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ha)
    have hc0 : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hc)
    simp only [F, loss, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    rw [volumeMoment_two, ENNReal.ofReal_mul hGM.le, ENNReal.ofReal_natCast]
    exact weighted_square _ _ _ _ ha0 (by finiteness) hc0 (by finiteness) hk hk'
  have hterm (A C : Set SiteAlt) (ha : A.Finite) (hc : C.Finite)
      (ha0 : A.Nonempty) (hc0 : C.Nonempty) :
      mergeRate L A C *
        finLift (fun a => finLift (fun c => ENNReal.ofReal ((ℓ 2 a c + ℓ 2 c a) ^ 2)) C) A ≤
        (2 * k ^ 2) * ((A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C *
          (F A C + F C A)) := by
    obtain ⟨a, rfl⟩ := ha.exists_finset_coe
    obtain ⟨c, rfl⟩ := hc.exists_finset_coe
    have ha' : a.Nonempty := ha0
    have hc' : c.Nonempty := hc0
    simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    calc
      _ ≤ mergeRate L a c * (2 * (ℓ' 2 a c) ^ 2 + 2 * (ℓ' 2 c a) ^ 2) := by
        gcongr
        exact ofReal_square_sum_le _ _ (lossSum_lt_top hβ a c).ne (lossSum_lt_top hβ c a).ne
      _ = _ := by
        rw [← hweight a c ha' hc', ← hweight c a hc' ha']
        ring
  have hY : Y₂ ≤ (2 * k ^ 2) * B (fun A C => F A C + F C A) := by
    dsimp only [Y₂, B, rootBracket]
    rw [← lintegral_const_mul' _ _ (by unfold k; finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_clusters_finite hβ] with ω hω
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← ENNReal.tsum_mul_left]
    refine mul_le_mul_of_nonneg_right (tsum_le_tsum fun C => ?_) zero_le
    obtain ⟨x, hx⟩ := C.2.1
    exact hterm _ _ (hω 0) (hx ▸ hω x) ⟨0, mem_cluster_self ω 0⟩ ⟨x, hx ▸ mem_cluster_self ω x⟩

  -- Translation of both clusters preserves the deletion moments and the normalization.
  have hsum (z : SiteAlt) (A C : Finset SiteAlt) :
      ℓ' 2 (A.image (· + z)) (C.image (· + z)) = ℓ' 2 A C := by
    dsimp only [ℓ']
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun x => ?_
    have hw : attachWeight L (A.image (· + z)) (x + z) = attachWeight L A x := by
      unfold attachWeight
      rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
      simp only [add_sub_add_right_eq_sub]
    simp only [Equiv.coe_addRight]
    rw [hw, ← Finset.image_union, offMoment_two_translate, offMoment_two_translate]
  have hloss (z : SiteAlt) (A C : Set SiteAlt) :
      loss 2 ((· + z) '' A) ((· + z) '' C) = loss 2 A C := by
    have hfin (S : Set SiteAlt) : ((· + z) '' S).Finite ↔ S.Finite :=
      Set.finite_image_iff (add_left_injective z).injOn
    by_cases ha : A.Finite
    · obtain ⟨a, rfl⟩ := ha.exists_finset_coe
      by_cases hc : C.Finite
      · obtain ⟨c, rfl⟩ := hc.exists_finset_coe
        simp only [loss, ← Finset.coe_image, finLift_coe,
          Finset.card_image_of_injective _ (add_left_injective z)]
        rw [hsum z a c]
      · have hc' : ¬ ((· + z) '' C).Finite := mt (hfin C).mp hc
        simp only [loss, finLift, hc, hc', dite_false]
        simp
    · have ha' : ¬ ((· + z) '' A).Finite := mt (hfin A).mp ha
      simp only [loss, finLift, ha, ha', dite_false]
  have hF (z : SiteAlt) (A C : Set SiteAlt) : F ((· + z) '' A) ((· + z) '' C) = F A C := by
    dsimp only [F]
    rw [(add_left_injective z).encard_image, (add_left_injective z).encard_image, hloss]

  -- Exchange the two clusters and identify the remaining bracket with the pair expectation.
  have hB (f : Set SiteAlt → Set SiteAlt → ℝ≥0∞) : B f = J f := bracket_eq_lintegral_pairContact hβ f
  have hswap : J F = J (fun A C => F C A) := integral_pairContact_swap hβ F hF
  have hjadd : J (fun A C => F A C + F C A) = J F + J (fun A C => F C A) := by
    have hrow (ω : Bond → Bool) (y : SiteAlt) :
        pairContact L (fun A C => F A C + F C A) ω 0 y =
          pairContact L F ω 0 y + pairContact L (fun A C => F C A) ω 0 y := by
      unfold pairContact
      split_ifs <;> simp only [zero_add, mul_add]
    simp_rw [J, hrow, tsum_add]
    exact lintegral_add_left' (AEMeasurable.tsum fun y => aemeasurable_pairContact hβ F 0 y) _
  have hs : sq = B F / n := rfl
  have hscale : ENNReal.ofReal (G ^ 3 * M ^ 2 * χ ^ 2) = k ^ 2 * n := by
    rw [show G ^ 3 * M ^ 2 * χ ^ 2 = (G * M) ^ 2 * (G * χ ^ 2) by ring,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hGM.le]
  change Y₂ ≤ ENNReal.ofReal (G ^ 3 * M ^ 2 * χ ^ 2) * (4 * sq)
  calc
    _ ≤ (2 * k ^ 2) * B (fun A C => F A C + F C A) := hY
    _ = k ^ 2 * (4 * B F) := by
      rw [hB (fun A C => F A C + F C A), hjadd, ← hswap, ← hB F]
      ring
    _ = _ := by
      rw [hscale, hs]
      calc
        _ = k ^ 2 * (4 * (n * (B F / n))) := by rw [ENNReal.mul_div_cancel hn hn']
        _ = _ := by ac_rfl

end Z6

end
