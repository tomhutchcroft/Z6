module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryCenteredSpatialCurvatureGainAux2
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.PhiBounds
import Z6.Bridge.Critical
import Z6.Bridge.Law
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FlowVariables
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.TwoPoint
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3

/-!
# The signed measure of the mark profile

`F(w) = φ_k A_k` equals `φ_k ‖T_k X_k‖² - σ̂_k²`, so it is the transform along the axis of `μ * κ
- σ * σ`. Both positive parts are dominated by `G⁻² J*J * μ^(*4)`: the square kernel by `square_series` and
`kappa_series` of `EntryCenteredSpatialCurvatureGainAux2`, and `σ ≤ G⁻¹ μ * J * μ`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary601

private abbrev Mark := Set Site → ℂ

private theorem cluster_inner_conj (L : ℕ) (β : ℝ≥0) (f g : Mark) :
    conj (clusterInner L β f g) = clusterInner L β g f := by
  rw [clusterInner, clusterInner, volumeBiasedComplex, volumeBiasedComplex,
    map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by simp [map_mul, mul_comm]

private theorem cluster_inner_self_real (L : ℕ) (β : ℝ≥0) (f : Mark) :
    clusterInner L β f f = (volumeBiasedReal L β (fun K => ‖f K‖ ^ 2) : ℂ) := by
  rw [clusterInner, ← volumeBiasedComplex_ofReal]
  congr 1
  funext _ K
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem cluster_inner_self {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Mark) :
    clusterInner L β f f =
      ((volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2)).toReal : ℂ) := by
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖f K‖ ^ 2)
    (fun K => sq_nonneg ‖f K‖)
  simp_rw [Auxiliary214.ofReal_norm_sq, eNorm_eq_nnNorm] at h
  rw [cluster_inner_self_real, h]

private theorem cluster_inner_add_right {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g h : Mark} {Cf Cg Ch : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ Cf) (hg : ∀ K, ‖g K‖ ≤ Cg) (hh : ∀ K, ‖h K‖ ≤ Ch) :
    clusterInner L β f (fun K => g K + h K) =
      clusterInner L β f g + clusterInner L β f h := by
  let a (K : Set Site) : ℝ := (K.encard : ℝ≥0∞).toReal
  have ha : Integrable (fun ω => a (cluster ω 0)) (percolationMeasure L β) :=
    integrable_toReal_of_lintegral_ne_top measurable_encard_cluster.aemeasurable
      (susceptibility_lt_top hβ).ne
  have hi {v : Mark} {C : ℝ} (hv : ∀ K, ‖v K‖ ≤ C) :
      Integrable (fun ω => (a (cluster ω 0) : ℂ) *
        (conj (f (cluster ω 0)) * v (cluster ω 0))) (percolationMeasure L β) := by
    apply (ha.mul_const (Cf * C)).mono'
      (Auxiliary265.aestronglyMeasurable_comp_cluster hβ (fun K => (a K : ℂ) * (conj (f K) * v K)))
    exact ae_of_all _ fun ω => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        RCLike.norm_conj]
      let K := cluster ω 0
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf K) (hv K) (norm_nonneg _) ((norm_nonneg _).trans (hf K)))
        ENNReal.toReal_nonneg
  simp only [clusterInner, volumeBiasedComplex]
  rw [← add_div, ← integral_add (hi hg) (hi hh)]
  congr 2
  funext ω
  ring

private theorem cluster_inner_pythagoras {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark} {Cf Cg : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ Cf) (hg : ∀ K, ‖g K‖ ≤ Cg)
    (hfg : clusterInner L β f g = 0) :
    clusterInner L β (fun K => f K + g K) (fun K => f K + g K) =
      clusterInner L β f f + clusterInner L β g g := by
  have hsum (K : Set Site) : ‖f K + g K‖ ≤ Cf + Cg :=
    (norm_add_le _ _).trans (add_le_add (hf K) (hg K))
  have hgf : clusterInner L β g f = 0 := by
    rw [← cluster_inner_conj L β f g, hfg, map_zero]
  rw [cluster_inner_add_right hβ hsum hf hg,
    ← cluster_inner_conj L β f (fun K => f K + g K),
    ← cluster_inner_conj L β g (fun K => f K + g K),
    cluster_inner_add_right hβ hf hf hg, cluster_inner_add_right hβ hg hf hg,
    hfg, hgf, add_zero, zero_add, cluster_inner_conj, cluster_inner_conj]

private theorem profile_formula {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    phi L β θ * (markVariance L β θ).toReal =
      phi L β θ * (volumeBiased L β fun K =>
        (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2).toReal -
        ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ)).re ^ 2 := by
  let X := fourierMark θ
  let T := contactOperator L β X
  let N := markResidual L β θ
  let r := markRayleigh L β θ
  let Y : Mark := fun K => r * X K
  have hX (K : Set Site) : ‖X K‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ K
  have hT (K : Set Site) : ‖T K‖ ≤ (flowG L β)⁻¹ :=
    Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ K
  have hY (K : Set Site) : ‖Y K‖ ≤ ‖r‖ := by
    change ‖r * X K‖ ≤ ‖r‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hX K)
  have hN (K : Set Site) : ‖N K‖ ≤ (flowG L β)⁻¹ + ‖r‖ :=
    (norm_sub_le (T K) (Y K)).trans (add_le_add (hT K) (hY K))
  have horth : clusterInner L β N X = 0 :=
    (mark_residual_and_kernel_identities_of_inputs
      (fun _ hl _ hb => attachment_normalization hl hb)
      (fun _ _ hb => fourier_mark_norm hb) hL hβ θ).2.1
  have hNY : clusterInner L β N Y = 0 := by
    change clusterInner L β N (fun K => r * X K) = 0
    rw [Auxiliary265.inner_const_mul_right, horth, mul_zero]
  have hXX : clusterInner L β X X = (phi L β θ : ℂ) := Auxiliary265.inner_fourierMark_self hβ θ
  have hYY : clusterInner L β Y Y = ((‖r‖ ^ 2 * phi L β θ : ℝ) : ℂ) := by
    change clusterInner L β (fun K => r * X K) (fun K => r * X K) = _
    rw [Auxiliary265.inner_const_mul_left, Auxiliary265.inner_const_mul_right, hXX,
      ← mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hsum : (fun K => N K + Y K) = T := by
    funext K
    exact sub_add_cancel (T K) (Y K)
  have hP := cluster_inner_pythagoras hβ hN hY hNY
  rw [hsum, hYY, cluster_inner_self hβ T, cluster_inner_self hβ N] at hP
  have hP_re := congrArg Complex.re hP
  simp only [Complex.ofReal_re, Complex.add_re] at hP_re
  let ω := ∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ
  have hφ := phi_bounds hL hβ θ
  have hp : (phi L β θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ.2.2.1.trans_le hφ.2.2.2).ne'
  have hω : (ω.re : ℂ) = r * (phi L β θ : ℂ) :=
    (Auxiliary140.sigma_pairing hL hβ θ).2.trans (div_mul_cancel₀ _ hp).symm
  have hω_sq : ω.re ^ 2 = ‖r‖ ^ 2 * phi L β θ ^ 2 := by
    calc
      ω.re ^ 2 = ‖(ω.re : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = _ := by rw [hω, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  change phi L β θ * (volumeBiased L β fun K => (‖N K‖₊ : ℝ≥0∞) ^ 2).toReal =
    phi L β θ * (volumeBiased L β fun K => (‖T K‖₊ : ℝ≥0∞) ^ 2).toReal - ω.re ^ 2
  rw [hP_re, hω_sq]
  ring

/-! ### The kernels -/

/-- `J` as a nonnegative kernel. -/
noncomputable abbrev jE (L : ℕ) : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z)

/-- `μ = τ / χ` as a nonnegative kernel. -/
noncomputable abbrev muE (L : ℕ) (β : ℝ≥0) : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)

/-- `σ` as a nonnegative kernel. -/
noncomputable abbrev sigE (L : ℕ) (β : ℝ≥0) : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (sigmaLaw L β z)

theorem muE_mass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∑' z, muE L β z = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
    (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]

theorem jE_mass {L : ℕ} (hL : 1 ≤ L) : ∑' z, jE L z = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

theorem muE_neg (L : ℕ) (β : ℝ≥0) (z : Site) : muE L β (-z) = muE L β z := by
  simp only [muE, normalizedTwoPoint, twoPoint_neg]

theorem sigma_neg (L : ℕ) (β : ℝ≥0) (z : Site) : sigE L β (-z) = sigE L β z := by
  simp only [sigE, sigmaLaw, twoPoint_neg]

theorem tau_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    twoPoint L β = fun z => ENNReal.ofReal (chiReal L β) * muE L β z := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  funext z
  rw [muE, ← ENNReal.ofReal_mul hχ.le]
  have he : chiReal L β * normalizedTwoPoint L β z = (twoPoint L β z).toReal := by
    unfold normalizedTwoPoint
    exact mul_div_cancel₀ _ hχ.ne'
  rw [he, ENNReal.ofReal_toReal (twoPoint_ne_top L β z)]

theorem kappa_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (u : Site) :
    kappa L β u ≤ ENNReal.ofReal ((flowG L β ^ 2)⁻¹) *
      (muE L β ⋆ᵣ₊ ((jE L ⋆ᵣ₊ muE L β) ⋆ᵣ₊ (jE L ⋆ᵣ₊ muE L β))) u := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  refine (kappa_le_tau hβ hG u).trans (le_of_eq ?_)
  set X := ENNReal.ofReal (chiReal L β)
  have hjt : jt L β = fun z => X * (jE L ⋆ᵣ₊ muE L β) z := by
    rw [jt_eq, tau_eq hβ, conv_mul_const]
  rw [hjt, tau_eq hβ]
  simp only [conv_const_mul, conv_mul_const]
  have hc : ENNReal.ofReal ((flowG L β ^ 2 * chiReal L β ^ 3)⁻¹) * (X * (X * X)) =
      ENNReal.ofReal ((flowG L β ^ 2)⁻¹) := by
    simp only [X]
    rw [← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul hχ.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [← hc]
  ring

theorem sigE_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (z : Site) :
    sigE L β z ≤ ENNReal.ofReal (flowG L β)⁻¹ * (muE L β ⋆ᵣ₊ (jE L ⋆ᵣ₊ muE L β)) z := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hd := (Auxiliary825.twoPoint_derivative hL hβ z).derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg)
  set D := ∑' A, Auxiliary825.rootProb L β A * attachMeasure L β A z
  have hσ : sigmaLaw L β z = D.toReal * (flowG L β * chiReal L β ^ 2)⁻¹ := by
    rw [sigmaLaw, hd, div_eq_mul_inv]
  have hjoin : (∑' a : Site, ∑' d : Site, twoPoint L β a * ENNReal.ofReal (interaction L d) *
      twoPoint L β (z - a - d)) = (twoPoint L β ⋆ᵣ₊ (jE L ⋆ᵣ₊ twoPoint L β)) z := by
    rw [Auxiliary523.conv_eq]
    refine tsum_congr fun a => ?_
    rw [Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun d => by simp only [jE, mul_assoc, sub_sub]
  have hconv : (twoPoint L β ⋆ᵣ₊ (jE L ⋆ᵣ₊ twoPoint L β)) z =
      ENNReal.ofReal (chiReal L β) * (ENNReal.ofReal (chiReal L β) *
        (muE L β ⋆ᵣ₊ (jE L ⋆ᵣ₊ muE L β)) z) := by
    rw [tau_eq hβ]
    simp only [conv_const_mul, conv_mul_const]
  have hc : ENNReal.ofReal ((flowG L β * chiReal L β ^ 2)⁻¹) *
      (ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (chiReal L β)) =
      ENNReal.ofReal (flowG L β)⁻¹ := by
    rw [← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc sigE L β z = ENNReal.ofReal (D.toReal * (flowG L β * chiReal L β ^ 2)⁻¹) := by
        simp only [sigE, hσ]
    _ ≤ D * ENNReal.ofReal ((flowG L β * chiReal L β ^ 2)⁻¹) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        exact mul_le_mul_left ENNReal.ofReal_toReal_le _
    _ ≤ (twoPoint L β ⋆ᵣ₊ (jE L ⋆ᵣ₊ twoPoint L β)) z *
          ENNReal.ofReal ((flowG L β * chiReal L β ^ 2)⁻¹) := by
        rw [← hjoin]
        exact mul_le_mul_left (Auxiliary825.joining_upper hβ z) _
    _ = _ := by
        rw [hconv, ← hc]
        ring

/-- The signed measure of `F`: `φ_k A_k` is the transform of `P - N`, with `P = κ * μ` and
`N = σ * σ` both dominated by `G⁻² (J * J) * (μ² * μ²)`. -/
theorem signed_profile {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
    let μ2 := μ ⋆ᵣ₊ μ
    let dom := (J ⋆ᵣ₊ J) ⋆ᵣ₊ (μ2 ⋆ᵣ₊ μ2)
    ∃ P N : Site → ℝ≥0∞, (∀ z, P z ≤ ENNReal.ofReal ((flowG L β ^ 2)⁻¹) * dom z) ∧
      (∀ z, N z ≤ ENNReal.ofReal ((flowG L β ^ 2)⁻¹) * dom z) ∧
      ∀ θ, phi L β θ * (markVariance L β θ).toReal =
        (∑' z, (P z).toReal • mFourier z θ).re - (∑' z, (N z).toReal • mFourier z θ).re := by
  intro J μ μ2 dom
  let c := ENNReal.ofReal ((flowG L β ^ 2)⁻¹)
  have hdom : dom = (muE L β ⋆ᵣ₊ ((jE L ⋆ᵣ₊ muE L β) ⋆ᵣ₊ (jE L ⋆ᵣ₊ muE L β))) ⋆ᵣ₊ muE L β := by
    simp only [dom, μ2, J, μ]
    ac_rfl
  have hdom' : dom = (muE L β ⋆ᵣ₊ (jE L ⋆ᵣ₊ muE L β)) ⋆ᵣ₊ (muE L β ⋆ᵣ₊ (jE L ⋆ᵣ₊ muE L β)) := by
    simp only [dom, μ2, J, μ]
    ac_rfl
  have hμfin : ∑' z, muE L β z ≠ ⊤ := by rw [muE_mass hβ]; exact ENNReal.one_ne_top
  have hκfin : ∑' z, kappa L β z ≠ ⊤ := (kappa_series hL hβ hG 0).1
  have hσle (z : Site) : sigE L β z ≤ ENNReal.ofReal (flowG L β)⁻¹ *
      (muE L β ⋆ᵣ₊ (jE L ⋆ᵣ₊ muE L β)) z := sigE_le hL hβ hG z
  have hσfin : ∑' z, sigE L β z ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hσle)
    rw [ENNReal.tsum_mul_left, Auxiliary523.tsum_conv, Auxiliary523.tsum_conv, muE_mass hβ, jE_mass hL]
    simp
  refine ⟨kappa L β ⋆ᵣ₊ muE L β, sigE L β ⋆ᵣ₊ sigE L β, fun z => ?_, fun z => ?_, fun θ => ?_⟩
  · refine (Auxiliary523.conv_mono (fun u => kappa_le hβ hG u) (fun _ => le_rfl) z).trans (le_of_eq ?_)
    rw [conv_const_mul, hdom]
  · refine (Auxiliary523.conv_mono hσle hσle z).trans (le_of_eq ?_)
    rw [conv_const_mul, conv_mul_const, hdom']
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
    congr 2
    ring
  · rw [profile_formula hL hβ θ]
    have hK := (square_series hL hβ hG θ).trans (kappa_series hL hβ hG θ).2
    have hφ : ∑' z, (muE L β z).toReal • mFourier z θ = (phi L β θ : ℂ) := by
      rw [← phiHat_eq_ofReal_phi, phiHat]
      refine tsum_congr fun z => ?_
      rw [muE, ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L β z), Complex.real_smul,
        smul_eq_mul]
    have hPm := fourier_mul (kappa L β) (muE L β) hκfin hμfin (muE_neg L β) θ
    rw [← hK, hφ] at hPm
    have hΩ : ∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ =
        ∑' z, (sigE L β z).toReal • mFourier z θ := by
      refine tsum_congr fun z => ?_
      rw [sigE, ENNReal.toReal_ofReal (Auxiliary383.sigmaLaw_nonneg' L β hG.le z), Complex.real_smul,
        smul_eq_mul]
    have hNm := fourier_mul (sigE L β) (sigE L β) hσfin hσfin (sigma_neg L β) θ
    have hIm := fourier_im_zero (sigE L β) (sigma_neg L β) θ
    rw [hΩ, ← hPm, ← hNm]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hIm]
    ring

end Auxiliary601
end Z6
