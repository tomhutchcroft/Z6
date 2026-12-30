module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TreeGraphBounds

/-!
# Marked attachment means: auxiliary identities

Deterministic, integral, and conditioning identities for the marked attachment means.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary49

theorem integrable_weight_of_volumeBiasedReal_ne_zero {L : ℕ} {β : ℝ≥0}
    (F : Set (Fin 6 → ℤ) → ℝ) (h : volumeBiasedReal L β F ≠ 0) :
    Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * F (cluster ω 0))
      (percolationMeasure L β) := by
  by_contra hi
  rw [volumeBiasedReal, integral_undef hi] at h
  simp at h

theorem integrable_root_card {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) := by
  exact integrable_toReal_of_lintegral_ne_top measurable_encard_cluster.aemeasurable
    (susceptibility_lt_top hβ).ne

theorem volumeBiasedReal_one {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L β (fun _ => 1) = 1 := by
  have hχ : chiReal L β ≠ 0 := by
    apply (chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)).ne'
  rw [volumeBiasedReal]
  simp only [mul_one]
  rw [integral_toReal measurable_encard_cluster.aemeasurable
    ((ae_encard_cluster_ne_top hβ).mono fun ω h => h.lt_top)]
  change (susceptibility L β).toReal / chiReal L β = 1
  rw [chiReal_coe]
  exact div_self (by simpa only [chiReal_coe] using hχ)

theorem volumeBiasedReal_eq_toReal {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℝ) (hF : ∀ K, 0 ≤ F K) :
    volumeBiasedReal L β F =
      (volumeBiased L β (fun K => ENNReal.ofReal (F K))).toReal := by
  have hm : AEMeasurable (fun ω => ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (F (cluster ω 0))) (percolationMeasure L β) :=
    measurable_encard_cluster.aemeasurable.mul
      (aemeasurable_comp_cluster' hβ fun K => ENNReal.ofReal (F K))
  have hfin : ∀ᵐ ω ∂percolationMeasure L β,
      ((cluster ω 0).encard : ℝ≥0∞) *
        ENNReal.ofReal (F (cluster ω 0)) < ⊤ := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    exact ENNReal.mul_lt_top hω.lt_top ENNReal.ofReal_lt_top
  rw [volumeBiasedReal, volumeBiased, ENNReal.toReal_div]
  rw [← integral_toReal hm hfin, chiReal_coe]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hF _)]

theorem secondBiasedMean_eq_volumeBiasedReal_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ) → ℝ) :
    secondBiasedMean L β F =
      volumeBiasedReal L β (fun A => normalizedVolume L β A * finLift F A) := by
  rw [secondBiasedMean, volumeBiasedReal, volumeMoment_two L β,
    volumeSecondMoment_toReal_eq hβ]
  simp only [clusterAverageReal, normalizedVolume]
  have heq :
      (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 3 * finLift F (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal ∂percolationMeasure L β) =
      ∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 2 *
        finLift F (cluster ω 0) ∂percolationMeasure L β := by
    apply integral_congr_ae
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have ha : ((cluster ω 0).encard : ℝ≥0∞).toReal ≠ 0 := by
      exact ENNReal.toReal_ne_zero.mpr
        ⟨(zero_lt_one.trans_le (one_le_encard_cluster ω)).ne', hω⟩
    field_simp
  have heq2 :
      (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal *
        (((cluster ω 0).encard : ℝ≥0∞).toReal / zetaReal L β *
          finLift F (cluster ω 0)) ∂percolationMeasure L β) =
      (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 2 *
        finLift F (cluster ω 0) ∂percolationMeasure L β) / zetaReal L β := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [] with ω
    ring
  rw [heq, heq2]
  ring

theorem vbCov_eq_weighted_mean_sub_one {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ) → ℝ)
    (hmean : volumeBiasedReal L β (finLift F) = 1)
    (hFZ : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      (normalizedVolume L β (cluster ω 0) * finLift F (cluster ω 0)))
      (percolationMeasure L β)) :
    vbCov L β F (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))) =
      volumeBiasedReal L β (fun A => normalizedVolume L β A * finLift F A) - 1 := by
  let μ := percolationMeasure L β
  let a : (Bond → Bool) → ℝ := fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal
  let x : (Bond → Bool) → ℝ := fun ω => finLift F (cluster ω 0)
  let z : (Bond → Bool) → ℝ := fun ω => normalizedVolume L β (cluster ω 0)
  have hχ : chiReal L β ≠ 0 :=
    (chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)).ne'
  have hZmean : volumeBiasedReal L β (normalizedVolume L β) = 1 :=
    volumeBiasedReal_normalizedVolume hβ
  have hZmean' : volumeBiasedReal L β
      (finLift fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))) = 1 := by
    have heq : volumeBiasedReal L β
        (finLift fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))) =
        volumeBiasedReal L β (normalizedVolume L β) := by
      unfold volumeBiasedReal
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      have hfinite : (cluster ω 0).Finite := by
        rw [← Set.encard_ne_top_iff]
        intro h
        exact hω (by rw [h]; rfl)
      simp [finLift, hfinite]
    rw [heq, hZmean]
  have hFint : Integrable (fun ω => a ω * x ω) μ :=
    integrable_weight_of_volumeBiasedReal_ne_zero (finLift F) (by rw [hmean]; norm_num)
  have hZint : Integrable (fun ω => a ω * z ω) μ :=
    integrable_weight_of_volumeBiasedReal_ne_zero (normalizedVolume L β)
      (by rw [hZmean]; norm_num)
  have ha : Integrable a μ := integrable_root_card hβ
  have hFZ' : Integrable (fun ω => a ω * (z ω * x ω)) μ := hFZ
  have hFnum : (∫ ω, a ω * x ω ∂μ) = chiReal L β := by
    unfold volumeBiasedReal at hmean
    simpa only [μ, a, x, one_mul] using (div_eq_iff hχ).mp hmean
  have hZnum : (∫ ω, a ω * z ω ∂μ) = chiReal L β := by
    unfold volumeBiasedReal at hZmean
    simpa only [μ, a, z, one_mul] using (div_eq_iff hχ).mp hZmean
  have hanum : (∫ ω, a ω ∂μ) = chiReal L β := by
    have hone := volumeBiasedReal_one hβ
    unfold volumeBiasedReal at hone
    simp only [mul_one] at hone
    simpa only [μ, a, one_mul] using (div_eq_iff hχ).mp hone
  have hcenter :
      (fun ω => a ω * finLift (fun A =>
        (F A - volumeBiasedReal L β (finLift F)) *
          (normalizedVolume L β (A : Set (Fin 6 → ℤ)) -
            volumeBiasedReal L β (finLift fun A =>
              normalizedVolume L β (A : Set (Fin 6 → ℤ))))) (cluster ω 0))
        =ᵐ[μ]
      (fun ω => (a ω * (z ω * x ω) - a ω * x ω - a ω * z ω) + a ω) := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hfinite : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro h
      exact hω (by rw [h]; rfl)
    simp only [hmean, hZmean']
    dsimp [a, x, z]
    simp only [finLift, dite_eq_left hfinite, hfinite.coe_toFinset]
    ring
  simp only [hmean, hZmean'] at hcenter
  unfold vbCov
  rw [hmean, hZmean']
  change (∫ ω, a ω * finLift (fun A =>
      (F A - 1) * (normalizedVolume L β (A : Set (Fin 6 → ℤ)) - 1)) (cluster ω 0) ∂μ) /
      chiReal L β = (∫ ω, a ω * (z ω * x ω) ∂μ) / chiReal L β - 1
  rw [integral_congr_ae hcenter]
  have hiadd :
      (∫ ω, a ω * (z ω * x ω) - a ω * x ω - a ω * z ω + a ω ∂μ) =
        (∫ ω, a ω * (z ω * x ω) - a ω * x ω - a ω * z ω ∂μ) +
          ∫ ω, a ω ∂μ := by
    exact integral_add (hFZ'.sub hFint |>.sub hZint) ha
  have hisub1 :
      (∫ ω, a ω * (z ω * x ω) - a ω * x ω - a ω * z ω ∂μ) =
        (∫ ω, a ω * (z ω * x ω) - a ω * x ω ∂μ) -
          ∫ ω, a ω * z ω ∂μ := by
    exact integral_sub (hFZ'.sub hFint) hZint
  have hisub2 :
      (∫ ω, a ω * (z ω * x ω) - a ω * x ω ∂μ) =
        (∫ ω, a ω * (z ω * x ω) ∂μ) - ∫ ω, a ω * x ω ∂μ := by
    exact integral_sub hFZ' hFint
  rw [hiadd, hisub1, hisub2, hFnum, hZnum, hanum]
  field_simp
  ring

theorem offMoment_one_le_susceptibility (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ A) :
    offMoment L β A 1 x ≤ susceptibility L β := by
  simp only [offMoment, pow_one, clusterOff_of_notMem hx]
  calc
    _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      apply ENat.toENNReal_le.mpr
      apply encard_le_encard
      intro y hy
      apply (isUpperSet_connection x y) (a := closeAt A ω) (b := ω) _ hy
      intro e
      classical
      simp only [closeAt]
      split_ifs <;> simp
    _ = _ := by
      have h := lintegral_cluster_add L β 0 x (fun s => (s.encard : ℝ≥0∞))
      simpa only [zero_add, (add_left_injective x).encard_image, susceptibility] using h

theorem attachMoment_one_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) :
    attachMoment L β A 1 ≤ A.card * susceptibility L β := by
  have hrow (a : Fin 6 → ℤ) :
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq _
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  calc
    _ ≤ ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * susceptibility L β :=
      tsum_le_tsum fun x => mul_le_mul_right (offMoment_one_le_susceptibility L β A x x.property) _
    _ ≤ ∑' x : Fin 6 → ℤ,
        ENNReal.ofReal (attachWeight L A x) * susceptibility L β :=
      tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Fin 6 → ℤ => x ∉ A))
        (fun x => ENNReal.ofReal (attachWeight L A x) * susceptibility L β)
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      congr 1
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem offMoment_le_volumeMoment (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (k : ℕ) (x : Fin 6 → ℤ) (hx : x ∉ A) :
    offMoment L β A k x ≤ volumeMoment L β k := by
  simp only [offMoment, clusterOff_of_notMem hx]
  calc
    _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      apply pow_le_pow_left'
      apply ENat.toENNReal_le.mpr
      apply encard_le_encard
      intro y hy
      apply (isUpperSet_connection x y) (a := closeAt A ω) (b := ω) _ hy
      intro e
      classical
      simp only [closeAt]
      split_ifs <;> simp
    _ = _ := by
      have h := lintegral_cluster_add L β 0 x (fun s => (s.encard : ℝ≥0∞) ^ k)
      simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using h

theorem attachMoment_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (k : ℕ) :
    attachMoment L β A k ≤ A.card * volumeMoment L β k := by
  have hrow (a : Fin 6 → ℤ) :
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq _
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  calc
    _ ≤ ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k :=
      tsum_le_tsum fun x => mul_le_mul_right (offMoment_le_volumeMoment L β A k x x.property) _
    _ ≤ ∑' x : Fin 6 → ℤ,
        ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k :=
      tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Fin 6 → ℤ => x ∉ A))
        (fun x => ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k)
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      congr 1
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem flowG_pos_of_mean_one {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    0 < flowG L β := by
  have hnonneg : 0 ≤ flowG L β := by
    apply flowG_nonneg
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  apply lt_of_le_of_ne hnonneg
  intro hG
  have hrate : attachRate L β 1 = fun _ => 0 := by
    funext A
    rw [attachRate, ← hG]
    simp
  simp [hrate, finLift, volumeBiasedReal] at hmean

theorem attachRate_one_le_inv_flowG {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A : Finset (Fin 6 → ℤ)) :
    attachRate L β 1 A ≤ (flowG L β)⁻¹ := by
  have hχ : 0 < chiReal L β :=
    chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have htop : (A.card : ℝ≥0∞) * susceptibility L β < ⊤ := by
    exact ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ)
  have hnum : (attachMoment L β A 1).toReal ≤ (A.card : ℝ) * chiReal L β := by
    have h := ENNReal.toReal_mono htop.ne (attachMoment_one_le hL β A)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, chiReal_coe] using h
  by_cases hA : A.card = 0
  · simp [attachRate, hA, le_of_lt (inv_pos.mpr hG)]
  · have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA
    have hden : 0 < flowG L β * (A.card : ℝ) * chiReal L β :=
      mul_pos (mul_pos hG hcard) hχ
    rw [attachRate, volumeMoment_one, ← chiReal_coe]
    apply (div_le_iff₀ hden).mpr
    calc
      (attachMoment L β A 1).toReal ≤ (A.card : ℝ) * chiReal L β := hnum
      _ = (flowG L β)⁻¹ * (flowG L β * (A.card : ℝ) * chiReal L β) := by
        field_simp

theorem finLift_attachRate_one_bounds {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (K : Set (Fin 6 → ℤ)) :
    0 ≤ finLift (attachRate L β 1) K ∧
      finLift (attachRate L β 1) K ≤ (flowG L β)⁻¹ := by
  by_cases hK : K.Finite
  · simp only [finLift, dite_eq_left hK]
    constructor
    · unfold attachRate
      positivity
    · exact attachRate_one_le_inv_flowG hL hβ hG hK.toFinset
  · simp [finLift, hK, le_of_lt (inv_pos.mpr hG)]

theorem integrable_weighted_attachRate_one {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal *
      (normalizedVolume L β (cluster ω 0) *
        finLift (attachRate L β 1) (cluster ω 0)))
      (percolationMeasure L β) := by
  let μ := percolationMeasure L β
  let a : (Bond → Bool) → ℝ := fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal
  let x : (Bond → Bool) → ℝ := fun ω => finLift (attachRate L β 1) (cluster ω 0)
  let z : (Bond → Bool) → ℝ := fun ω => normalizedVolume L β (cluster ω 0)
  have hG : 0 < flowG L β := flowG_pos_of_mean_one hβ hmean
  have hζ : 0 < zetaReal L β := by
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hβ
    exact zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hFint : Integrable (fun ω => a ω * x ω) μ :=
    integrable_weight_of_volumeBiasedReal_ne_zero _ (by rw [hmean]; norm_num)
  have ha2 : Integrable (fun ω => a ω ^ 2) μ := by
    have hi := integrable_toReal_of_lintegral_ne_top
      (measurable_encard_cluster.pow_const 2).aemeasurable
      (volumeMoment_lt_top hβ 2).ne
    simpa only [μ, a, ENNReal.toReal_pow, volumeMoment] using hi
  have hg : Integrable (fun ω => (flowG L β * zetaReal L β)⁻¹ * a ω ^ 2) μ := by
    simpa only [smul_eq_mul] using ha2.const_mul ((flowG L β * zetaReal L β)⁻¹)
  have hzmeas : Measurable z := by
    dsimp [z, normalizedVolume]
    exact measurable_encard_cluster.ennreal_toReal.div_const _
  have hfmeas : AEStronglyMeasurable (fun ω => a ω * (z ω * x ω)) μ := by
    have h := hFint.aestronglyMeasurable.mul hzmeas.aestronglyMeasurable
    convert h using 1
    funext ω
    change a ω * (z ω * x ω) = (a ω * x ω) * z ω
    ring
  apply Integrable.mono_nonneg hg hfmeas
  · filter_upwards [] with ω
    have hx := (finLift_attachRate_one_bounds hL hβ hG (cluster ω 0)).1
    have ha : 0 ≤ a ω := ENNReal.toReal_nonneg
    have hz : 0 ≤ z ω := div_nonneg ha hζ.le
    exact mul_nonneg ha (mul_nonneg hz hx)
  · filter_upwards [] with ω
    have hx := (finLift_attachRate_one_bounds hL hβ hG (cluster ω 0)).2
    have ha : 0 ≤ a ω := ENNReal.toReal_nonneg
    have hz : 0 ≤ z ω := div_nonneg ha hζ.le
    calc
      a ω * (z ω * x ω) ≤ a ω * (z ω * (flowG L β)⁻¹) := by
        gcongr
      _ = (flowG L β * zetaReal L β)⁻¹ * a ω ^ 2 := by
        change a ω * (a ω / zetaReal L β * (flowG L β)⁻¹) =
          (flowG L β * zetaReal L β)⁻¹ * a ω ^ 2
        field_simp

theorem lintegral_closeAt_mul_cluster_indicator
    (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ)
    (hcond : ∀ (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β
        ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (f : (Bond → Bool) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (closeAt A ω) *
      {ω | cluster ω x = (A : Set (Fin 6 → ℤ))}.indicator (fun _ => (1 : ℝ≥0∞)) ω
        ∂percolationMeasure L β) =
      (∫⁻ ω, f (closeAt A ω) ∂percolationMeasure L β) *
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} := by
  let M : MeasurableSpace (Bond → Bool) :=
    MeasurableSpace.comap (closeAt A) MeasurableSpace.pi
  have hM : M ≤ MeasurableSpace.pi := by
    change MeasurableSpace.comap (closeAt A) MeasurableSpace.pi ≤ MeasurableSpace.pi
    exact (measurable_closeAt A).comap_le
  have hC : MeasurableSet[MeasurableSpace.pi]
      {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} :=
    measurableSet_cluster_eq x A
  have hind : ProbabilityTheory.IndepSets
      {s | MeasurableSet[M] s}
      {{ω | cluster ω x = (A : Set (Fin 6 → ℤ))}} (percolationMeasure L β) := by
    rw [ProbabilityTheory.IndepSets_iff]
    intro s t hs ht
    have ht' : t = {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} := by
      simpa using ht
    subst t
    rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨E, hE, rfl⟩
    rw [Set.inter_comm, hcond E hE, mul_comm]
  have hmf : Measurable[M] (fun ω => f (closeAt A ω)) :=
    hf.comp (comap_measurable (closeAt A))
  have h := ProbabilityTheory.lintegral_mul_indicator_eq_lintegral_mul_lintegral_indicator
    hM 1 hC hind hmf
  have hone :
      (∫⁻ ω, {ω | cluster ω x = (A : Set (Fin 6 → ℤ))}.indicator
        (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L β) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} := by
    have heq : (fun _ : Bond → Bool => (1 : ℝ≥0∞)) = (1 : (Bond → Bool) → ℝ≥0∞) := rfl
    rw [heq]
    exact lintegral_indicator_one hC
  rw [hone] at h
  exact h

theorem not_mem_of_mem_cluster_closeAt {A : Finset (Fin 6 → ℤ)}
    {ω : Bond → Bool} {x y : Fin 6 → ℤ} (hx : x ∉ A)
    (hy : y ∈ cluster (closeAt A ω) x) : y ∉ A := by
  classical
  rcases Relation.ReflTransGen.cases_tail hy with rfl | ⟨b, -, hne, hb⟩
  · exact hx
  · intro hyA
    unfold closeAt at hb
    rw [ite_eq_left ⟨y, hyA, Sym2.mem_mk_right b y⟩] at hb
    exact Bool.false_ne_true hb

noncomputable def offClusterMemberEquiv (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    (Σ B : clustersOff A ω, B.1) ≃ {x : Fin 6 → ℤ // x ∉ A} where
  toFun p := ⟨p.2.1, by
    rcases p.1.2 with ⟨x, hx, hB⟩
    have hy : p.2.1 ∈ cluster (closeAt A ω) x := by
      rw [← hB]
      exact p.2.2
    exact not_mem_of_mem_cluster_closeAt hx hy⟩
  invFun x := ⟨⟨cluster (closeAt A ω) x,
      ⟨x, x.2, rfl⟩⟩, ⟨x, mem_cluster_self _ _⟩⟩
  left_inv p := by
    rcases p with ⟨⟨B, hB⟩, ⟨y, hy⟩⟩
    have hBy : cluster (closeAt A ω) y = B := by
      rcases hB with ⟨x, hx, rfl⟩
      exact cluster_eq_of_mem hy
    cases hBy
    rfl
  right_inv _ := rfl

theorem tsum_clustersOff_vertices (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    (F : Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' B : clustersOff A ω, ∑' x : B.1, F B.1 x) =
      ∑' x : {x : Fin 6 → ℤ // x ∉ A}, F (cluster (closeAt A ω) x) x := by
  calc
    _ = ∑' p : Σ B : clustersOff A ω, B.1, F p.1.1 p.2.1 := by
      rw [tsum_sigma']
    _ = ∑' p : Σ B : clustersOff A ω, B.1,
        F (cluster (closeAt A ω) p.2.1) p.2.1 := by
      apply tsum_congr
      intro p
      congr 1
      rcases p with ⟨⟨B, hB⟩, ⟨y, hy⟩⟩
      rcases hB with ⟨x, hx, rfl⟩
      exact (cluster_eq_of_mem hy).symm
    _ = _ := by
      have h := (offClusterMemberEquiv A ω).tsum_eq
        (fun x : {x : Fin 6 → ℤ // x ∉ A} => F (cluster (closeAt A ω) x) x)
      convert h using 1
      apply tsum_congr
      intro p
      rfl

theorem mergeRate_finite_left (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (B : Set (Fin 6 → ℤ)) :
    mergeRate L A B = ∑' x : B, ENNReal.ofReal (attachWeight L A x) := by
  unfold mergeRate attachWeight
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  calc
    _ = ∑ a ∈ A, ENNReal.ofReal (interaction L (x - a)) := by
      simpa using (Finset.tsum_subtype A
        (fun a : Fin 6 → ℤ => ENNReal.ofReal (interaction L (x - a))))
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]

theorem pair_sum_off_eq_attach_sum (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) :
    (∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B.1) =
      ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) *
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 := by
  calc
    _ = ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 *
        ∑' x : B.1, ENNReal.ofReal (attachWeight L A x) := by
      apply tsum_congr
      intro B
      rw [mergeRate_finite_left]
    _ = ∑' B : clustersOff A ω, ∑' x : B.1,
        (B.1.encard : ℝ≥0∞) ^ 2 * ENNReal.ofReal (attachWeight L A x) := by
      apply tsum_congr
      intro B
      rw [ENNReal.tsum_mul_left]
    _ = ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ((cluster (closeAt A ω) x).encard : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (attachWeight L A x) :=
      tsum_clustersOff_vertices A ω (fun B x => (B.encard : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal (attachWeight L A x))
    _ = _ := by
      apply tsum_congr
      intro x
      rw [clusterOff_of_notMem x.2]
      ring

theorem measurable_off_cluster_card (A : Finset (Fin 6 → ℤ))
    (x : {x : Fin 6 → ℤ // x ∉ A}) :
    Measurable fun ω : Bond → Bool => ((clusterOff A ω x).encard : ℝ≥0∞) := by
  simp only [clusterOff_of_notMem x.2]
  exact Bridge.measurable_coe_encard.comp
    ((Bridge.measurable_cluster x).comp (measurable_closeAt A))

theorem measurable_pair_sum_off (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    Measurable fun ω : Bond → Bool =>
      ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B.1 := by
  have heq : (fun ω : Bond → Bool =>
      ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B.1) =
      (fun ω => ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) *
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2) := by
    funext ω
    exact pair_sum_off_eq_attach_sum L A ω
  rw [heq]
  exact Measurable.tsum fun x => measurable_const.mul
    ((measurable_off_cluster_card A x).pow_const 2)

theorem lintegral_pair_sum_off_eq_attachMoment (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) :
    (∫⁻ ω, ∑' B : clustersOff A ω,
      (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B.1 ∂percolationMeasure L β) =
      attachMoment L β A 2 := by
  simp only [attachMoment]
  conv_lhs => arg 2; ext ω; rw [pair_sum_off_eq_attach_sum]
  have htsum :
      (∫⁻ ω, ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) *
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β) =
      ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ∫⁻ ω, ENNReal.ofReal (attachWeight L A x) *
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
    apply lintegral_tsum
    intro x
    exact (measurable_const.mul ((measurable_off_cluster_card A x).pow_const 2)).aemeasurable
  rw [htsum]
  apply tsum_congr
  intro x
  rw [lintegral_const_mul _ ((measurable_off_cluster_card A x).pow_const 2)]
  rfl

theorem cluster_disjoint_of_root_cluster_eq (ω : Bond → Bool)
    (A : Finset (Fin 6 → ℤ)) (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ)))
    {y : Fin 6 → ℤ} (hy : y ∉ A) {z : Fin 6 → ℤ}
    (hz : z ∈ cluster ω y) : z ∉ A := by
  intro hzA
  have hz0 : z ∈ cluster ω 0 := hA.symm ▸ hzA
  have hzy := cluster_eq_of_mem hz
  have hz0' := cluster_eq_of_mem hz0
  have hy0 : y ∈ cluster ω 0 := by
    rw [← hz0', hzy]
    exact mem_cluster_self ω y
  rw [hA] at hy0
  exact hy (Finset.mem_coe.mp hy0)

theorem cluster_closeAt_eq_of_root_cluster_eq (ω : Bond → Bool)
    (A : Finset (Fin 6 → ℤ)) (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ)))
    {y : Fin 6 → ℤ} (hy : y ∉ A) :
    cluster (closeAt A ω) y = cluster ω y := by
  apply Set.Subset.antisymm
  · intro z hz
    exact isUpperSet_connection y z (Auxiliary13.closeAt_le A ω) hz
  · intro z hz
    have hdisj : ∀ u ∈ cluster ω y, u ∉ A :=
      fun u hu => cluster_disjoint_of_root_cluster_eq ω A hA hy hu
    change Relation.ReflTransGen _ y z at hz ⊢
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hpath hedge ih =>
      obtain ⟨hne, hopen⟩ := hedge
      have hb : b ∉ A := hdisj b hpath
      have hc : c ∉ A := hdisj c (Relation.ReflTransGen.tail hpath ⟨hne, hopen⟩)
      refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
      unfold closeAt
      rw [ite_eq_right]
      · exact hopen
      · rintro ⟨u, hu, humem⟩
        rcases Sym2.mem_iff.mp humem with rfl | rfl
        · exact hb hu
        · exact hc hu

theorem clustersOff_eq_of_root_cluster_eq (ω : Bond → Bool)
    (A : Finset (Fin 6 → ℤ)) (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ))) :
    clustersOff A ω =
      {B : Set (Fin 6 → ℤ) | B ∈ clusters ω ∧ B ≠ (A : Set (Fin 6 → ℤ))} := by
  ext B
  constructor
  · rintro ⟨x, hx, rfl⟩
    have heq := cluster_closeAt_eq_of_root_cluster_eq ω A hA hx
    refine ⟨⟨x, heq.symm⟩, ?_⟩
    intro h
    have hself : x ∈ cluster (closeAt A ω) x := mem_cluster_self _ _
    exact hx (Finset.mem_coe.mp (h ▸ hself))
  · rintro ⟨⟨x, rfl⟩, hne⟩
    have hx : x ∉ A := by
      intro hx
      have hx0 : x ∈ cluster ω 0 := hA.symm ▸ (Finset.mem_coe.mpr hx)
      exact hne ((cluster_eq_of_mem hx0).trans hA)
    refine ⟨x, hx, ?_⟩
    exact (cluster_closeAt_eq_of_root_cluster_eq ω A hA hx).symm

theorem closeAt_idem (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    closeAt A (closeAt A ω) = closeAt A ω := by
  funext e
  simp only [closeAt]
  split_ifs <;> rfl

theorem clustersOff_closeAt (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    clustersOff A (closeAt A ω) = clustersOff A ω := by
  ext B
  simp only [clustersOff, Set.mem_ofPred_eq, closeAt_idem]

end Auxiliary49
end Z6

end
