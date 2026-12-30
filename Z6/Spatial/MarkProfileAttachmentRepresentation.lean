module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Defs.Sec6
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-! # Attachment representation of the mark profile -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Mark := Set Site → ℂ

private theorem sigmaLaw_neg (L : ℕ) (β : ℝ) (x : Site) :
    sigmaLaw L β (-x) = sigmaLaw L β x := by
  simp only [sigmaLaw, twoPoint_neg]

private theorem sigma_transform_real (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re : ℂ) =
      ∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ := by
  apply Complex.conj_eq_iff_re.mp
  rw [Complex.conj_tsum]
  have h (z : Site) : conj ((sigmaLaw L β z : ℂ) • mFourier z θ) =
      (sigmaLaw L β (-z) : ℂ) • mFourier (-z) θ := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, mFourier_neg, sigmaLaw_neg]
  simp_rw [h]
  exact (Equiv.neg Site).tsum_eq (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ)

private theorem contactOperator_zero_range (β : ℝ≥0) (f : Mark) (K : Set Site) :
    contactOperator 0 β f K = 0 := by
  have hW (A B : Set Site) : mergeRate 0 A B = 0 := by
    simp [mergeRate, interaction]
  simp [contactOperator, hW, finLift]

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

set_option linter.unusedVariables false in
/-- The Fourier mark and its orthogonal residual give the attachment representation of the mark
profile. -/
theorem mark_profile_attachment_representation_of_inputs
    (h_fourier_mark_norm :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)),
      volumeBiasedReal L β (fun A =>
          ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
        phi L β θ)
    (h_sigma_transform_eq_rayleigh :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)),
      Summable (fun z => sigmaLaw L β z) ∧
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
        volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
      volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
        markRayleigh L β θ * (phi L β θ : ℂ))
    (h_mark_residual_and_kernel_identities :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)),
      let card : Set (Fin 6 → ℤ) → ℝ := fun A => (A.encard : ℝ≥0∞).toReal
      let X := fourierMark θ
      let N := markResidual L β θ
      let μ := percolationMeasure L β
      Integrable (fun ω => (card (cluster ω 0) : ℂ) * (conj (N (cluster ω 0)) * X (cluster ω 0))) μ ∧
      volumeBiasedComplex L β (fun _ A => conj (N A) * X A) = 0 ∧
      markVariance L β 0 = eta1 L β ∧
      Integrable (fun ω => card (cluster ω 0) *
        (normalizedVolume L β (cluster ω 0) * ‖X (cluster ω 0)‖ ^ 2)) μ ∧
      markedKernelHat L β θ =
        (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) ∧
      Summable (normalizedTwoPoint L β) ∧ Summable (markedKernel L β) ∧
      Summable (fun x => (markedKernel L β x : ℂ) • mFourier x θ) ∧
      Integrable (fun k => (markedKernelHat L β k).re ^ 2) (nuMeasure L β) ∧
      (∑' x, normalizedTwoPoint L β x) = 1 ∧ (∑' x, markedKernel L β x) = 1)
    {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    phi L β θ * (markVariance L β θ).toReal =
      phi L β θ * (volumeBiased L β fun K =>
            (‖contactOperator L β (fourierMark (θ)) K‖₊ : ℝ≥0∞) ^ 2).toReal -
        ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ))).re ^ 2 := by
  obtain ⟨_, hσ, hRayleigh⟩ := h_sigma_transform_eq_rayleigh L β hβ θ
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hσ0 : (∑' z, (sigmaLaw 0 β z : ℂ) • mFourier z θ) = 0 := by
      simpa [contactOperator_zero_range, volumeBiasedComplex] using hσ
    rw [hσ0]
    simp [markVariance, markResidual, markRayleigh, contactOperator_zero_range,
      volumeBiasedComplex, volumeBiased]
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
    (h_mark_residual_and_kernel_identities L hL β hβ θ).2.1
  have hNY : clusterInner L β N Y = 0 := by
    change clusterInner L β N (fun K => r * X K) = 0
    rw [Auxiliary265.inner_const_mul_right, horth, mul_zero]
  have hXX : clusterInner L β X X = (phi L β θ : ℂ) := by
    have h : volumeBiasedReal L β (fun K => ‖X K‖ ^ 2) = phi L β θ :=
      h_fourier_mark_norm L β hβ θ
    rw [cluster_inner_self_real, h]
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
  have hω : ω = r * (phi L β θ : ℂ) := hσ.trans hRayleigh
  have hω_sq : ω.re ^ 2 = ‖r‖ ^ 2 * phi L β θ ^ 2 := by
    calc
      ω.re ^ 2 = ‖(ω.re : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = ‖ω‖ ^ 2 := by rw [show (ω.re : ℂ) = ω from sigma_transform_real L β θ]
      _ = _ := by rw [hω, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  change phi L β θ * (volumeBiased L β fun K => (‖N K‖₊ : ℝ≥0∞) ^ 2).toReal =
    phi L β θ * (volumeBiased L β fun K => (‖T K‖₊ : ℝ≥0∞) ^ 2).toReal - ω.re ^ 2
  rw [hP_re, hω_sq]
  ring

end Z6

end
