module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.FirstSecondAttachRateBounds
import Z6.Evolution.Generator
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.RootedLaw
import Z6.Foundations.Rerooting
import Z6.Foundations.TreeGraph

/-!
# Centered volume variance and covariance bounds

The doubly biased variance is at most the second moment about `1` weighted by `Z`; Cauchy-Schwarz
under the rooted law, `D₁ ∈ [0, 2]` and the tree bound `Ê Z² ≤ 3/V²` finish the argument. The
second attachment rate is bounded by `1/G`, so all the remaining moments are finite.
-/

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

public section

namespace Z6
namespace Auxiliary479

private theorem hmean_of {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L b (finLift (attachRate L b 1)) = 1 := by
  obtain ⟨-, -, -, h, -, -⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hb
  exact h

private theorem measurable_lift {R : Type*} [Zero R] [MeasurableSpace R]
    (f : Finset (Fin 6 → ℤ) → R) : Measurable (finLift f) := by
  apply (measurable_const (a := (0 : R))).measurable_of_countable_ne
  refine Set.Countable.ofPred_finite.mono fun s hs => ?_
  by_contra hn
  exact hs (by simp [finLift, show ¬ s.Finite from hn])

private theorem measurable_normalizedVolume (L : ℕ) (β : ℝ≥0) :
    Measurable (normalizedVolume L β) :=
  (Bridge.measurable_coe_encard.ennreal_toReal).div_const _

private theorem rooted_marginal {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ p, f p.1 ∂rootedLaw L b = volumeBiased L b f := by
  rw [lintegral_rootedLaw_eq_volumeBiased hb]
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω h => ?_)
  simp only [ENNReal.tsum_set_const, ← mul_assoc, ENNReal.mul_inv_cancel
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h, one_mul]

/-- `Ê F = ∫ F(C) dP̃` for a nonnegative measurable real cluster function. -/
private theorem vbR_eq_integral {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ) (hf0 : ∀ K, 0 ≤ f K) (hfm : Measurable f) :
    volumeBiasedReal L β f = ∫ p, f p.1 ∂rootedLaw L β := by
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ f hf0,
    ← rooted_marginal hβ (fun K => ENNReal.ofReal (f K))]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => hf0 p.1)
      ((hfm.comp measurable_fst).aestronglyMeasurable)).symm

private theorem vb_congr {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set (Fin 6 → ℤ) → ℝ≥0∞) (h : ∀ K, K.Finite → f K = g K) :
    volumeBiased L β f = volumeBiased L β g := by
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
  have hfin : (cluster ω 0).Finite := by
    refine Set.encard_ne_top_iff.mp fun htop => hω ?_
    simp [htop]
  simp only [h _ hfin]

private theorem vbR_congr (L : ℕ) (β : ℝ≥0) (f g : Set (Fin 6 → ℤ) → ℝ)
    (h : ∀ K, K.Finite → f K = g K) : volumeBiasedReal L β f = volumeBiasedReal L β g := by
  unfold volumeBiasedReal
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases hK : (cluster ω 0).Finite
  · simp only [h _ hK]
  · have : (cluster ω 0).encard = ⊤ := Set.encard_eq_top_iff.mpr hK
    simp [this]

private theorem rate_nonneg {L : ℕ} {β : ℝ≥0} (hG : 0 ≤ flowG L β) (k : ℕ)
    (A : Finset (Fin 6 → ℤ)) : 0 ≤ attachRate L β k A := by
  unfold attachRate
  exact div_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg hG (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)

private theorem rate_empty (L : ℕ) (β : ℝ≥0) (k : ℕ) : attachRate L β k ∅ = 0 := by
  simp [attachRate]

private theorem finLift_bounds {f : Finset (Fin 6 → ℤ) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ A, 0 ≤ f A) (h1 : ∀ A, f A ≤ c) (K : Set (Fin 6 → ℤ)) :
    0 ≤ finLift f K ∧ finLift f K ≤ c := by
  unfold finLift
  split_ifs with h
  · exact ⟨h0 _, h1 _⟩
  · exact ⟨le_rfl, hc⟩

private theorem D1_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hD : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ 2)
    (A : Finset (Fin 6 → ℤ)) : 0 ≤ attachRate L β 1 A ∧ attachRate L β 1 A ≤ 2 := by
  have hG := (Auxiliary49.flowG_pos_of_mean_one hβ (hmean_of hL hβ)).le
  refine ⟨rate_nonneg hG 1 A, ?_⟩
  by_cases hA : A.Nonempty
  · exact hD A hA
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    rw [rate_empty]
    norm_num

private theorem D2_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) :
    0 ≤ attachRate L β 2 A ∧ attachRate L β 2 A ≤ (flowG L β)⁻¹ := by
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ (hmean_of hL hβ)
  refine ⟨rate_nonneg hG.le 2 A, ?_⟩
  by_cases hA : A.Nonempty
  · exact (first_second_attach_rate_bounds_of_inputs
      (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hβ A hA).2.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    rw [rate_empty]
    exact inv_nonneg.2 hG.le

private theorem volumeBiased_le_const {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set (Fin 6 → ℤ) → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ K, f K ≤ c) : volumeBiased L β f ≤ c := by
  have := isProbabilityMeasure_rootedLaw hβ
  rw [← rooted_marginal hβ]
  calc ∫⁻ p, f p.1 ∂rootedLaw L β ≤ ∫⁻ _, c ∂rootedLaw L β := lintegral_mono fun p => h _
    _ = c := by simp

private theorem toReal_eq_vbR {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (x : Set (Fin 6 → ℤ) → ℝ) :
    (volumeBiased L β (fun K => ENNReal.ofReal (x K ^ 2))).toReal =
      volumeBiasedReal L β (fun K => x K ^ 2) :=
  (Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => x K ^ 2) fun _ => sq_nonneg _).symm

private theorem integrable_card_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) :
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal) ^ k) (percolationMeasure L β) := by
  have h := integrable_toReal_of_lintegral_ne_top (μ := percolationMeasure L β)
    (f := fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ k)
    (measurable_encard_cluster.pow_const k).aemeasurable (volumeMoment_lt_top hβ k).ne
  simpa [ENNReal.toReal_pow] using h

private theorem integrable_rooted {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ) (hf0 : ∀ K, 0 ≤ f K) (hfm : Measurable f)
    (h : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
      (percolationMeasure L β)) :
    Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) (rootedLaw L β) := by
  refine ⟨(hfm.comp measurable_fst).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have e1 : ∀ p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ), ‖f p.1‖ₑ = ENNReal.ofReal (f p.1) :=
    fun p => Real.eNorm_eq_ofReal (hf0 _)
  simp_rw [e1]
  rw [rooted_marginal hβ (fun K => ENNReal.ofReal (f K))]
  unfold volumeBiased
  refine ENNReal.div_lt_top ?_ (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  refine ne_of_lt ?_
  calc ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal (f (cluster ω 0))
          ∂percolationMeasure L β
      = ∫⁻ ω, ‖((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0)‖ₑ
          ∂percolationMeasure L β := by
        refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
        beta_reduce
        rw [Real.eNorm_eq_ofReal (mul_nonneg ENNReal.toReal_nonneg (hf0 _)),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
    _ < ⊤ := h.hasFiniteIntegral

private theorem integrable_Z_sq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => normalizedVolume L β p.1 ^ 2)
      (rootedLaw L β) := by
  refine integrable_rooted hβ (fun K => normalizedVolume L β K ^ 2) (fun K => sq_nonneg _)
    ((measurable_normalizedVolume L β).pow_const 2) ?_
  have h := (integrable_card_pow (L := L) (β := β) hβ 3).div_const (zetaReal L β ^ 2)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [normalizedVolume]
  ring

private theorem vbR_Z_sq_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiasedReal L β (fun K => normalizedVolume L β K ^ 2) ≤ 3 / flowV L (β : ℝ) ^ 2 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hint : (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal *
      normalizedVolume L β (cluster ω 0) ^ 2 ∂percolationMeasure L β) =
      (volumeMoment L β 3).toReal / zetaReal L β ^ 2 := by
    have h3 : ∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal) ^ 3 ∂percolationMeasure L β =
        (volumeMoment L β 3).toReal := by
      simp_rw [← ENNReal.toReal_pow]
      exact integral_toReal (measurable_encard_cluster.pow_const 3).aemeasurable
        ((ae_encard_cluster_ne_top hβ).mono fun ω h => ENNReal.pow_lt_top h.lt_top)
    rw [← h3, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [normalizedVolume]
    ring
  have htree : (volumeMoment L β 3).toReal ≤ 3 * chiReal L β ^ 5 := by
    have h3 := volumeMoment_le_tree L β (k := 3) (by norm_num)
    have hd : Nat.doubleFactorial (2 * 3 - 3) = 3 := by decide
    rw [hd] at h3
    calc (volumeMoment L β 3).toReal
        ≤ ((((3 : ℕ) : ℝ≥0∞)) * susceptibility L β ^ (2 * 3 - 1)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
            (ENNReal.pow_ne_top (susceptibility_lt_top hβ).ne)) h3
      _ = 3 * chiReal L β ^ 5 := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← chiReal_coe]
          norm_num
  unfold volumeBiasedReal
  rw [hint]
  calc (volumeMoment L β 3).toReal / zetaReal L β ^ 2 / chiReal L β
      ≤ 3 * chiReal L β ^ 5 / zetaReal L β ^ 2 / chiReal L β := by gcongr
    _ = 3 / flowV L (β : ℝ) ^ 2 := by
        unfold flowV
        field_simp

private theorem cs_rooted {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set (Fin 6 → ℤ) → ℝ) (hf0 : ∀ K, 0 ≤ f K) (hg0 : ∀ K, 0 ≤ g K)
    (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1 ^ 2) (rootedLaw L β))
    (hg : Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => g p.1 ^ 2) (rootedLaw L β)) :
    volumeBiasedReal L β (fun K => f K * g K) ≤
      Real.sqrt (volumeBiasedReal L β (fun K => f K ^ 2)) *
        Real.sqrt (volumeBiasedReal L β (fun K => g K ^ 2)) := by
  rw [vbR_eq_integral hβ _ (fun K => mul_nonneg (hf0 K) (hg0 K)) (hfm.mul hgm),
    vbR_eq_integral hβ _ (fun K => sq_nonneg _) (hfm.pow_const 2),
    vbR_eq_integral hβ _ (fun K => sq_nonneg _) (hgm.pow_const 2)]
  have hfl : MemLp (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) 2 (rootedLaw L β) :=
    (memLp_two_iff_integrable_sq (hfm.comp measurable_fst).aestronglyMeasurable).2 hf
  have hgl : MemLp (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => g p.1) 2 (rootedLaw L β) :=
    (memLp_two_iff_integrable_sq (hgm.comp measurable_fst).aestronglyMeasurable).2 hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := rootedLaw L β)
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => hf0 p.1)
    (Eventually.of_forall fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => hg0 p.1)
    (by simpa using hfl) (by simpa using hgl)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [Real.rpow_two] using h

private theorem integrable_bdd {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ) (hfm : Measurable f) (C : ℝ) (h : ∀ K, |f K| ≤ C) :
    Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) (rootedLaw L β) := by
  have := isProbabilityMeasure_rootedLaw hβ
  exact Integrable.of_bound (hfm.comp measurable_fst).aestronglyMeasurable C
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using h p.1)

private theorem vbR_mem {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ) (hfm : Measurable f) (c : ℝ) (h0 : ∀ K, 0 ≤ f K)
    (h1 : ∀ K, f K ≤ c) : 0 ≤ volumeBiasedReal L β f ∧ volumeBiasedReal L β f ≤ c := by
  have := isProbabilityMeasure_rootedLaw hβ
  rw [vbR_eq_integral hβ f h0 hfm]
  refine ⟨integral_nonneg fun p => h0 _, ?_⟩
  calc ∫ p, f p.1 ∂rootedLaw L β ≤ ∫ _, c ∂rootedLaw L β :=
        integral_mono (integrable_bdd hβ f hfm c fun K => by
          rw [abs_of_nonneg (h0 K)]; exact h1 K) (integrable_const c) fun p => h1 _
    _ = c := by simp

private theorem mean_mem {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Finset (Fin 6 → ℤ) → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ A, 0 ≤ f A ∧ f A ≤ c) :
    0 ≤ volumeBiasedReal L β (finLift f) ∧ volumeBiasedReal L β (finLift f) ≤ c :=
  vbR_mem hβ _ (measurable_lift f) c (fun K => (finLift_bounds hc (fun A => (hf A).1)
    (fun A => (hf A).2) K).1) fun K => (finLift_bounds hc (fun A => (hf A).1)
    (fun A => (hf A).2) K).2

/-- `|finLift f K - Ê f| ≤ c` for a function with values in `[0, c]`. -/
private theorem centred_abs_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Finset (Fin 6 → ℤ) → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ A, 0 ≤ f A ∧ f A ≤ c)
    (K : Set (Fin 6 → ℤ)) : |finLift f K - volumeBiasedReal L β (finLift f)| ≤ c := by
  have h1 := finLift_bounds hc (fun A => (hf A).1) (fun A => (hf A).2) K
  have h2 := mean_mem hβ f c hc hf
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem eta_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Finset (Fin 6 → ℤ) → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ A, 0 ≤ f A ∧ f A ≤ c) :
    volumeBiased L β (finLift fun A =>
      ENNReal.ofReal ((f A - volumeBiasedReal L β (finLift f)) ^ 2)) < ⊤ := by
  refine lt_of_le_of_lt (volumeBiased_le_const hβ _ (ENNReal.ofReal (c ^ 2)) fun K => ?_)
    ENNReal.ofReal_lt_top
  unfold finLift
  split_ifs with h
  · refine ENNReal.ofReal_le_ofReal ?_
    have := centred_abs_le hβ f c hc hf (h.toFinset : Set (Fin 6 → ℤ))
    rw [finLift_coe] at this
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  · simp

private theorem eta_toReal {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Finset (Fin 6 → ℤ) → ℝ) :
    (volumeBiased L β (finLift fun A =>
      ENNReal.ofReal ((f A - volumeBiasedReal L β (finLift f)) ^ 2))).toReal =
    volumeBiasedReal L β (fun K => (finLift f K - volumeBiasedReal L β (finLift f)) ^ 2) := by
  rw [← toReal_eq_vbR hβ (fun K => finLift f K - volumeBiasedReal L β (finLift f))]
  congr 1
  refine vb_congr hβ _ _ fun K hK => ?_
  simp [finLift, hK]

private theorem abs_vbCov_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Finset (Fin 6 → ℤ) → ℝ) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ c₁) (hg : ∀ A, 0 ≤ g A ∧ g A ≤ c₂) :
    |vbCov L β f g| ≤
      Real.sqrt (volumeBiasedReal L β
        (fun K => (finLift f K - volumeBiasedReal L β (finLift f)) ^ 2)) *
      Real.sqrt (volumeBiasedReal L β
        (fun K => (finLift g K - volumeBiasedReal L β (finLift g)) ^ 2)) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  set m₁ := volumeBiasedReal L β (finLift f) with hm₁
  set m₂ := volumeBiasedReal L β (finLift g) with hm₂
  let u : Set (Fin 6 → ℤ) → ℝ := fun K => finLift f K - m₁
  let v : Set (Fin 6 → ℤ) → ℝ := fun K => finLift g K - m₂
  have hum : Measurable u := (measurable_lift f).sub_const _
  have hvm : Measurable v := (measurable_lift g).sub_const _
  have hu : ∀ K, |u K| ≤ c₁ := centred_abs_le hβ f c₁ hc₁ hf
  have hv : ∀ K, |v K| ≤ c₂ := centred_abs_le hβ g c₂ hc₂ hg
  let G : Set (Fin 6 → ℤ) → ℝ := finLift fun A => (f A - m₁) * (g A - m₂)
  have hGm : Measurable G := measurable_lift _
  have hGle : ∀ K, |G K| ≤ |u K| * |v K| := by
    intro K
    by_cases hK : K.Finite
    · simp [G, u, v, finLift, hK, abs_mul]
    · have hG0 : G K = 0 := by simp [G, finLift, hK]
      rw [hG0, abs_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have step1 : |volumeBiasedReal L β G| ≤ volumeBiasedReal L β (fun K => |G K|) := by
    unfold volumeBiasedReal
    rw [abs_div, abs_of_pos hχ]
    refine div_le_div_of_nonneg_right ?_ hχ.le
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg)]
  have hbG : ∀ K, |G K| ≤ c₁ * c₂ := fun K =>
    (hGle K).trans (mul_le_mul (hu K) (hv K) (abs_nonneg _) hc₁)
  have hbuv : ∀ K, |u K| * |v K| ≤ c₁ * c₂ := fun K =>
    mul_le_mul (hu K) (hv K) (abs_nonneg _) hc₁
  have step2 : volumeBiasedReal L β (fun K => |G K|) ≤
      volumeBiasedReal L β (fun K => |u K| * |v K|) := by
    have := isProbabilityMeasure_rootedLaw hβ
    rw [vbR_eq_integral hβ _ (fun K => abs_nonneg _) hGm.abs,
      vbR_eq_integral hβ _ (fun K => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (hum.abs.mul hvm.abs)]
    refine integral_mono (integrable_bdd hβ _ hGm.abs (c₁ * c₂) fun K => by
        rw [abs_abs]; exact hbG K)
      (integrable_bdd hβ _ (hum.abs.mul hvm.abs) (c₁ * c₂) fun K => by
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]; exact hbuv K)
      fun p => hGle p.1
  have step3 := cs_rooted hβ (fun K => |u K|) (fun K => |v K|) (fun K => abs_nonneg _)
    (fun K => abs_nonneg _) hum.abs hvm.abs
    (integrable_bdd hβ _ (hum.abs.pow_const 2) (c₁ ^ 2) fun K => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu K) 2)
    (integrable_bdd hβ _ (hvm.abs.pow_const 2) (c₂ ^ 2) fun K => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv K) 2)
  simp only [sq_abs] at step3
  unfold vbCov
  exact step1.trans (step2.trans step3)

private theorem integral_quad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z w : Ω → ℝ)
    (hZ : Integrable Z μ) (hZw : Integrable (fun x => Z x * w x) μ)
    (hZw2 : Integrable (fun x => Z x * w x ^ 2) μ) (c : ℝ) :
    ∫ x, Z x * (w x - c) ^ 2 ∂μ =
      ∫ x, Z x * w x ^ 2 ∂μ - 2 * c * ∫ x, Z x * w x ∂μ + c ^ 2 * ∫ x, Z x ∂μ := by
  have h : (fun x => Z x * (w x - c) ^ 2) =
      fun x => (Z x * w x ^ 2 - 2 * c * (Z x * w x)) + c ^ 2 * Z x := by
    funext x
    ring
  have i1 : Integrable (fun x => Z x * w x ^ 2 - 2 * c * (Z x * w x)) μ :=
    hZw2.sub (hZw.const_mul _)
  have i2 : Integrable (fun x => c ^ 2 * Z x) μ := hZ.const_mul _
  have i3 : Integrable (fun x => 2 * c * (Z x * w x)) μ := hZw.const_mul _
  rw [h, integral_add i1 i2, integral_sub hZw2 i3, integral_const_mul, integral_const_mul]

private theorem var_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    secondBiasedVar L β (attachRate L β 1) = volumeBiasedReal L β (fun K =>
      normalizedVolume L β K *
        (finLift (attachRate L β 1) K - secondBiasedMean L β (attachRate L β 1)) ^ 2) := by
  unfold secondBiasedVar
  rw [Auxiliary49.secondBiasedMean_eq_volumeBiasedReal_mul hβ (fun A =>
    (attachRate L β 1 A - secondBiasedMean L β (attachRate L β 1)) ^ 2)]
  refine vbR_congr L β _ _ fun K hK => ?_
  simp [finLift, hK]

end Auxiliary479

open Auxiliary479

/-- D₁ ≤ 2 is a bound on nonempty finite clusters. -/
theorem entry_coarse_volume_variance_terms (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      c₀ ≤ flowV L β →
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ 2) →
      let D₁ := finLift (attachRate L β 1)
      let D₂ := finLift (attachRate L β 2)
      let Z := normalizedVolume L β
      let var := secondBiasedVar L β (attachRate L β 1)
      let EZ2 := volumeBiasedReal L β (fun A => Z A ^ 2)
      let En4 := volumeBiasedReal L β (fun A => (D₁ A - 1) ^ 4)
      let EZn2 := volumeBiasedReal L β (fun A => Z A * (D₁ A - 1) ^ 2)
      eta1 L β < ⊤ ∧ eta2 L β < ⊤ ∧
      Integrable (fun p => Z p.1 ^ 2) (rootedLaw L β) ∧
      Integrable (fun p => (D₁ p.1 - 1) ^ 4) (rootedLaw L β) ∧
      Integrable (fun p => Z p.1 * (D₁ p.1 - 1) ^ 2) (rootedLaw L β) ∧
      Integrable (fun p => (D₁ p.1 - volumeBiasedReal L β D₁) *
        (D₂ p.1 - volumeBiasedReal L β D₂)) (rootedLaw L β) ∧
      var ≤ EZn2 ∧ EZn2 ≤ Real.sqrt EZ2 * Real.sqrt En4 ∧
      EZ2 ≤ 3 / flowV L β ^ 2 ∧ var ≤ C * Real.sqrt (eta1 L β).toReal ∧
      |vbCov L β (attachRate L β 1) (attachRate L β 2)| ≤
        Real.sqrt ((eta1 L β).toReal * (eta2 L β).toReal) := by
  refine ⟨Real.sqrt 3 / c₀, by positivity, ?_⟩
  intro L hL β hβ hc hD
  dsimp only
  have hP := isProbabilityMeasure_rootedLaw hβ
  have hmean := hmean_of hL hβ
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  have hD1 := D1_bounds hL hβ hD
  have hD2 := D2_bounds hL hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hV : 0 < flowV L (β : ℝ) := hc₀.trans_le hc
  have hZ0 : ∀ K, 0 ≤ normalizedVolume L β K := fun K =>
    div_nonneg ENNReal.toReal_nonneg hζ.le
  have hZm := measurable_normalizedVolume L β
  have hwm := measurable_lift (attachRate L β 1)
  have hw : ∀ K, 0 ≤ finLift (attachRate L β 1) K ∧ finLift (attachRate L β 1) K ≤ 2 :=
    fun K => finLift_bounds (by norm_num) (fun A => (hD1 A).1) (fun A => (hD1 A).2) K
  have hsq1 : ∀ K, (finLift (attachRate L β 1) K - 1) ^ 2 ≤ 1 := fun K => by
    nlinarith [(hw K).1, (hw K).2]
  have hZ2 := integrable_Z_sq hβ
  have hb : Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      1 + normalizedVolume L β p.1 ^ 2) (rootedLaw L β) :=
    (integrable_const (1 : ℝ)).add hZ2
  have hZ1 : Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => normalizedVolume L β p.1)
      (rootedLaw L β) :=
    Integrable.mono' hb (hZm.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 _)]
        nlinarith [sq_nonneg (normalizedVolume L β p.1 - 1), hZ0 p.1])
  have hZg : ∀ (g : Set (Fin 6 → ℤ) → ℝ) (B : ℝ), Measurable g → (∀ K, |g K| ≤ B) →
      Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => normalizedVolume L β p.1 * g p.1)
        (rootedLaw L β) := fun g B hg hB =>
    Integrable.mono' (hZ1.const_mul B)
      ((hZm.comp measurable_fst).mul (hg.comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hZ0 _)]
        nlinarith [mul_le_mul_of_nonneg_left (hB p.1) (hZ0 p.1)])
  have h4 : Integrable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      (finLift (attachRate L β 1) p.1 - 1) ^ 4) (rootedLaw L β) :=
    integrable_bdd hβ (fun K => (finLift (attachRate L β 1) K - 1) ^ 4)
      ((hwm.sub_const 1).pow_const 4) 1 fun K => by
        rw [abs_of_nonneg (by positivity)]
        calc (finLift (attachRate L β 1) K - 1) ^ 4
            = ((finLift (attachRate L β 1) K - 1) ^ 2) ^ 2 := by ring
          _ ≤ 1 := pow_le_one₀ (sq_nonneg _) (hsq1 K)
  have hgm : Measurable fun K => (finLift (attachRate L β 1) K - 1) ^ 2 :=
    (hwm.sub_const 1).pow_const 2
  have hg1 : ∀ K, |(finLift (attachRate L β 1) K - 1) ^ 2| ≤ 1 := fun K => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq1 K
  -- the variance step
  have h7 : secondBiasedVar L β (attachRate L β 1) ≤
      volumeBiasedReal L β (fun A => normalizedVolume L β A *
        (finLift (attachRate L β 1) A - 1) ^ 2) := by
    rw [var_eq hβ]
    have hM := Auxiliary49.secondBiasedMean_eq_volumeBiasedReal_mul hβ (attachRate L β 1)
    obtain ⟨M, hMd⟩ : ∃ M, M = secondBiasedMean L β (attachRate L β 1) := ⟨_, rfl⟩
    rw [← hMd] at hM ⊢
    have hZw := hZg (finLift (attachRate L β 1)) 2 hwm fun K => by
      rw [abs_of_nonneg (hw K).1]; exact (hw K).2
    have hZw2 := hZg (fun K => finLift (attachRate L β 1) K ^ 2) 4 (hwm.pow_const 2) fun K => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hw K).1, (hw K).2]
    have q1 := integral_quad (rootedLaw L β)
      (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => normalizedVolume L β p.1)
      (fun p => finLift (attachRate L β 1) p.1) hZ1 hZw hZw2 M
    have q2 := integral_quad (rootedLaw L β)
      (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => normalizedVolume L β p.1)
      (fun p => finLift (attachRate L β 1) p.1) hZ1 hZw hZw2 1
    beta_reduce at q1 q2
    have e1 := vbR_eq_integral hβ (fun K => normalizedVolume L β K *
      (finLift (attachRate L β 1) K - M) ^ 2)
      (fun K => mul_nonneg (hZ0 K) (sq_nonneg _)) (hZm.mul ((hwm.sub_const M).pow_const 2))
    have e2 := vbR_eq_integral hβ (fun K => normalizedVolume L β K *
      (finLift (attachRate L β 1) K - 1) ^ 2)
      (fun K => mul_nonneg (hZ0 K) (sq_nonneg _)) (hZm.mul hgm)
    have eM := vbR_eq_integral hβ (fun K => normalizedVolume L β K * finLift (attachRate L β 1) K)
      (fun K => mul_nonneg (hZ0 K) (hw K).1) (hZm.mul hwm)
    have e0 := vbR_eq_integral hβ (normalizedVolume L β) hZ0 hZm
    beta_reduce at e1 e2 eM
    have hI0 : ∫ p, normalizedVolume L β p.1 ∂rootedLaw L β = 1 :=
      e0.symm.trans (volumeBiasedReal_normalizedVolume hβ)
    have hI1 : ∫ p, normalizedVolume L β p.1 * finLift (attachRate L β 1) p.1
        ∂rootedLaw L β = M := by rw [← eM, hM]
    rw [hI0, hI1] at q1 q2
    rw [e1, e2, q1, q2]
    nlinarith [sq_nonneg (M - 1)]
  have h8 := cs_rooted hβ (normalizedVolume L β) (fun K => (finLift (attachRate L β 1) K - 1) ^ 2)
    hZ0 (fun K => sq_nonneg _) hZm hgm hZ2
    (integrable_bdd hβ _ (hgm.pow_const 2) 1 fun K => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (sq_nonneg _) (hsq1 K))
  have h8' : ∀ K, ((finLift (attachRate L β 1) K - 1) ^ 2) ^ 2 =
      (finLift (attachRate L β 1) K - 1) ^ 4 := fun K => by ring
  simp only [h8'] at h8
  have h9 := vbR_Z_sq_le hβ
  have e1 : (eta1 L β).toReal = volumeBiasedReal L β (fun K =>
      (finLift (attachRate L β 1) K - volumeBiasedReal L β (finLift (attachRate L β 1))) ^ 2) :=
    eta_toReal hβ (attachRate L β 1)
  have e2 : (eta2 L β).toReal = volumeBiasedReal L β (fun K =>
      (finLift (attachRate L β 2) K - volumeBiasedReal L β (finLift (attachRate L β 2))) ^ 2) :=
    eta_toReal hβ (attachRate L β 2)
  have hEn4 : volumeBiasedReal L β (fun K => (finLift (attachRate L β 1) K - 1) ^ 4) ≤
      (eta1 L β).toReal := by
    rw [e1, hmean, vbR_eq_integral hβ _ (fun K => by positivity) (hwm.sub_const 1 |>.pow_const 4),
      vbR_eq_integral hβ _ (fun K => sq_nonneg _) hgm]
    refine integral_mono h4 (integrable_bdd hβ _ hgm 1 hg1) fun p => ?_
    have h0 := sq_nonneg (finLift (attachRate L β 1) p.1 - 1)
    calc (finLift (attachRate L β 1) p.1 - 1) ^ 4
        = (finLift (attachRate L β 1) p.1 - 1) ^ 2 * (finLift (attachRate L β 1) p.1 - 1) ^ 2 := by
          ring
      _ ≤ (finLift (attachRate L β 1) p.1 - 1) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (hsq1 p.1) h0
      _ = _ := mul_one _
  have hsqrtZ : Real.sqrt (volumeBiasedReal L β (fun K => normalizedVolume L β K ^ 2)) ≤
      Real.sqrt 3 / flowV L (β : ℝ) := by
    refine (Real.sqrt_le_sqrt h9).trans_eq ?_
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hV.le]
  refine ⟨?_, ?_, hZ2, h4, hZg _ 1 hgm hg1, ?_, h7, h8, h9, ?_, ?_⟩
  · exact eta_lt_top hβ (attachRate L β 1) 2 (by norm_num) hD1
  · exact eta_lt_top hβ (attachRate L β 2) (flowG L β)⁻¹ (inv_nonneg.2 hG.le) hD2
  · exact integrable_bdd hβ _ (((measurable_lift _).sub_const _).mul
      ((measurable_lift _).sub_const _)) (2 * (flowG L β)⁻¹) fun K => by
        simp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul (centred_abs_le hβ _ 2 (by norm_num) hD1 K)
          (centred_abs_le hβ _ _ (inv_nonneg.2 hG.le) hD2 K) (abs_nonneg _) (by norm_num)
  · refine h7.trans (h8.trans ?_)
    calc Real.sqrt (volumeBiasedReal L β (fun K => normalizedVolume L β K ^ 2)) *
          Real.sqrt (volumeBiasedReal L β (fun K => (finLift (attachRate L β 1) K - 1) ^ 4))
        ≤ (Real.sqrt 3 / flowV L (β : ℝ)) * Real.sqrt (eta1 L β).toReal :=
          mul_le_mul hsqrtZ (Real.sqrt_le_sqrt hEn4) (Real.sqrt_nonneg _)
            (div_nonneg (Real.sqrt_nonneg _) hV.le)
      _ ≤ (Real.sqrt 3 / c₀) * Real.sqrt (eta1 L β).toReal :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hc₀ hc) (Real.sqrt_nonneg _)
  · have hcov := abs_vbCov_le hβ (attachRate L β 1) (attachRate L β 2) 2 (flowG L β)⁻¹
      (by norm_num) (inv_nonneg.2 hG.le) hD1 hD2
    have hV1 : 0 ≤ (eta1 L β).toReal := ENNReal.toReal_nonneg
    rw [Real.sqrt_mul hV1, e1, e2]
    exact hcov

end Z6
