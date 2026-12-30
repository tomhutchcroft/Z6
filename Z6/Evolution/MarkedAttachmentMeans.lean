module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Marked attachment means

base:forcings
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary49

private theorem pair_sum_event_factor (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ))
    (hcond : ∀ (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β
        ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E)) :
    (∫⁻ ω in {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))},
      ∑' B : clustersOff A ω,
        (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B.1 ∂percolationMeasure L β) =
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        attachMoment L β A 2 := by
  let Q : (Bond → Bool) → ℝ≥0∞ := fun ω =>
    ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B.1
  have hQ : ∀ ω, Q (closeAt A ω) = Q ω := by
    intro ω
    dsimp [Q]
    rw [clustersOff_closeAt A ω]
  have hC : MeasurableSet {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} :=
    measurableSet_cluster_eq 0 A
  have h := lintegral_closeAt_mul_cluster_indicator L β A 0 hcond Q
    (measurable_pair_sum_off L A)
  have hleft :
      (∫⁻ ω in {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}, Q ω
        ∂percolationMeasure L β) =
      ∫⁻ ω, Q (closeAt A ω) *
        {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L β := by
    rw [← lintegral_indicator hC]
    apply lintegral_congr
    intro ω
    rw [hQ]
    by_cases hc : cluster ω 0 = (A : Set (Fin 6 → ℤ))
    · simp [Set.indicator, hc]
    · simp [Set.indicator, hc]
  rw [hleft, h, lintegral_congr (fun ω => hQ ω),
    lintegral_pair_sum_off_eq_attachMoment]
  ring

private theorem lintegral_pair_sum_eq_tsum_attachMoment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β
        ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E)) :
    (∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) //
        B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L (cluster ω 0) B.1
        ∂percolationMeasure L β) =
      ∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          attachMoment L β A 2 := by
  let μ := percolationMeasure L β
  let Q (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℝ≥0∞ :=
    ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B.1
  have hpoint : (fun ω =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L (cluster ω 0) B.1) =ᵐ[μ]
      fun ω => ∑' A : Finset (Fin 6 → ℤ),
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator (Q A) ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    rw [tsum_eq_single hf.toFinset]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
      simp only [Q, Set.Finite.coe_toFinset]
      rw [clustersOff_eq_of_root_cluster_eq ω hf.toFinset (by simp)]
      have heq : (hf.toFinset : Set (Fin 6 → ℤ)) = cluster ω 0 := hf.coe_toFinset
      rw [heq]
      rfl
    · intro A hA
      refine Set.indicator_of_notMem (fun h => hA ?_) _
      simp only [Set.mem_ofPred_eq] at h
      rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h]
  rw [lintegral_congr_ae hpoint,
    lintegral_tsum (fun A => ((measurable_pair_sum_off L A).indicator
      (measurableSet_cluster_eq 0 _)).aemeasurable)]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator (measurableSet_cluster_eq 0 _)]
  simpa only [Q, μ] using pair_sum_event_factor L β A (hcond A)

private theorem rootBracket_pair_card_eq_lintegral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 *
          (B.1.encard : ℝ≥0∞)) =
      ∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) //
          B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L (cluster ω 0) B.1
          ∂percolationMeasure L β := by
  rw [rootBracket]
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have ha : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have hsum :
      (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        ((cluster ω 0).encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) *
          mergeRate L (cluster ω 0) B.1 * (B.1.encard : ℝ≥0∞)) =
      (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L (cluster ω 0) B.1) *
          ((cluster ω 0).encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro B
    ring
  rw [hsum, ENNReal.mul_div_cancel_right ha hω]

private theorem cardinal_mul_attachRate_two {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A : Finset (Fin 6 → ℤ)) :
    (A.card : ℝ) * attachRate L β 2 A =
      (attachMoment L β A 2).toReal /
        (flowG L β * (volumeMoment L β 2).toReal) := by
  by_cases hA : A.card = 0
  · have hS : attachMoment L β A 2 = 0 := by
      have h := attachMoment_le hL β A 2
      simpa [hA] using h
    simp [attachRate, hA, hS]
  · have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA
    have hm : 0 < (volumeMoment L β 2).toReal := by
      rw [volumeMoment_two L β, volumeSecondMoment_toReal_eq hβ]
      exact mul_pos (chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ))
        (lt_of_lt_of_le zero_lt_one (one_le_zetaReal
          (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)))
    unfold attachRate
    field_simp

private theorem tsum_attachMoment_two_toReal_eq_integral {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A : Finset (Fin 6 → ℤ),
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        attachMoment L β A 2).toReal =
      ∫ ω, (finLift (fun A => attachMoment L β A 2) (cluster ω 0)).toReal
        ∂percolationMeasure L β := by
  have hm := aemeasurable_comp_cluster' hβ
    (finLift fun A => attachMoment L β A 2)
  have hf : ∀ᵐ ω ∂percolationMeasure L β,
      finLift (fun A => attachMoment L β A 2) (cluster ω 0) < ⊤ := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hfinite : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hω (by rw [htop]; rfl)
    simp only [finLift, dite_eq_left hfinite]
    exact lt_of_le_of_lt (attachMoment_le hL β hfinite.toFinset 2)
      (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ 2))
  rw [integral_toReal hm hf,
    lintegral_comp_cluster_eq_tsum hβ (finLift fun A => attachMoment L β A 2)]
  congr 1
  apply tsum_congr
  intro A
  simp [finLift]

private theorem volumeBiasedReal_attachRate_two_eq_tsum {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) :
    volumeBiasedReal L β (finLift (attachRate L β 2)) =
      (∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          attachMoment L β A 2).toReal /
        (flowG L β * (volumeMoment L β 2).toReal * chiReal L β) := by
  rw [volumeBiasedReal]
  have heq : (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      finLift (attachRate L β 2) (cluster ω 0)) =ᵐ[percolationMeasure L β]
      fun ω => (finLift (fun A => attachMoment L β A 2) (cluster ω 0)).toReal /
        (flowG L β * (volumeMoment L β 2).toReal) := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hfinite : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hω (by rw [htop]; rfl)
    simp only [finLift, dite_eq_left hfinite]
    simpa only [hfinite.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
      ENNReal.toReal_natCast] using
      cardinal_mul_attachRate_two hL hβ hG hfinite.toFinset
  rw [integral_congr_ae heq, integral_div,
    ← tsum_attachMoment_two_toReal_eq_integral hL hβ]
  ring

private theorem volumeBiasedReal_const_mul (L : ℕ) (β : ℝ≥0)
    (c : ℝ) (F : Set (Fin 6 → ℤ) → ℝ) :
    volumeBiasedReal L β (fun K => c * F K) = c * volumeBiasedReal L β F := by
  unfold volumeBiasedReal
  have heq : (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      (c * F (cluster ω 0))) =
      (fun ω => c * (((cluster ω 0).encard : ℝ≥0∞).toReal * F (cluster ω 0))) := by
    funext ω
    ring
  rw [heq, integral_const_mul]
  ring

private theorem weighted_attachRate_one_ennreal {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) :
    (fun K : Set (Fin 6 → ℤ) =>
      ENNReal.ofReal (finLift (attachRate L β 1) K) * (K.encard : ℝ≥0∞)) =
    (fun K => ENNReal.ofReal
      (((K.encard : ℝ≥0∞).toReal) * finLift (attachRate L β 1) K)) := by
  funext K
  have hD := (finLift_attachRate_one_bounds hL hβ hG K).1
  by_cases hK : K.Finite
  · have ha : (K.encard : ℝ≥0∞) ≠ ⊤ := by
      rw [hK.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      simp
    rw [ENNReal.ofReal_mul (ENNReal.toReal_nonneg)]
    rw [ENNReal.ofReal_toReal ha]
    ring
  · simp [finLift, hK]

private theorem weighted_attachRate_one_real {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) :
    (volumeBiased L β (fun K =>
      ENNReal.ofReal (finLift (attachRate L β 1) K) * (K.encard : ℝ≥0∞))).toReal =
      zetaReal L β * secondBiasedMean L β (attachRate L β 1) := by
  rw [weighted_attachRate_one_ennreal hL hβ hG]
  let F : Set (Fin 6 → ℤ) → ℝ := fun K =>
    ((K.encard : ℝ≥0∞).toReal) * finLift (attachRate L β 1) K
  have hF : ∀ K, 0 ≤ F K := by
    intro K
    exact mul_nonneg ENNReal.toReal_nonneg
      (finLift_attachRate_one_bounds hL hβ hG K).1
  rw [← volumeBiasedReal_eq_toReal hβ F hF]
  have hζ : zetaReal L β ≠ 0 := ne_of_gt
    (lt_of_lt_of_le zero_lt_one (one_le_zetaReal
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)))
  have hF_eq : F = fun K => zetaReal L β *
      (normalizedVolume L β K * finLift (attachRate L β 1) K) := by
    funext K
    dsimp [F, normalizedVolume]
    field_simp
  rw [hF_eq, volumeBiasedReal_const_mul,
    ← secondBiasedMean_eq_volumeBiasedReal_mul hβ]

set_option linter.unusedVariables false in
/-- Conditional marked attachment means. -/
theorem marked_attachment_means_of_inputs
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_spatial_mass_identities : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (spatialSecondMoment L β).toReal = chiReal L β * xiSqReal L β ∧
    chiReal L β * xiSqReal L β = chiReal L β ^ 2 * flowS L β)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 := by
  rcases h_moment_generator L hL β hβ with ⟨_, hmean, _, hsecond, _, hv⟩
  have hfirst : secondBiasedMean L β (attachRate L β 1) =
      1 + vRate L β / 3 := by
    have hFZ := integrable_weighted_attachRate_one hL hβ hmean
    have hcov := vbCov_eq_weighted_mean_sub_one hβ (attachRate L β 1) hmean hFZ
    rw [secondBiasedMean_eq_volumeBiasedReal_mul hβ, hv, hcov]
    ring
  have hG := flowG_pos_of_mean_one hβ hmean
  have htrans : ∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)),
        (((· + z) '' K).encard : ℝ≥0∞) = (K.encard : ℝ≥0∞) := by
    intro z K
    simpa [add_comm] using congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) ((add_right_injective z).encard_image K)
  have hp := hsecond (fun K => (K.encard : ℝ≥0∞)) htrans
  rw [rootBracket_pair_card_eq_lintegral hβ,
    lintegral_pair_sum_eq_tsum_attachMoment hβ
      (fun A E hE => h_cluster_conditioning_indep L β A 0 E hE)] at hp
  have hpair : volumeBiasedReal L β (finLift (attachRate L β 2)) =
      secondBiasedMean L β (attachRate L β 1) := by
    have hχ : 0 < chiReal L β :=
      chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
    have hζ : 0 < zetaReal L β :=
      lt_of_lt_of_le zero_lt_one (one_le_zetaReal
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ))
    rw [volumeBiasedReal_attachRate_two_eq_tsum hL hβ hG, hp,
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ flowG L β * chiReal L β ^ 2),
      weighted_attachRate_one_real hL hβ hG,
      volumeMoment_two L β, volumeSecondMoment_toReal_eq hβ]
    field_simp
  exact ⟨hfirst, hpair.trans hfirst, hmean⟩

end Z6

end
