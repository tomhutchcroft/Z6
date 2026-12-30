module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Assembly.AlternatingExposureBoundaryIdentity
import Z6.Defs.Sec8
import all Z6.Proofs.BoundedAttachmentFormComponents
import all Z6.Proofs.EntryDeletionOperatorSpectralSupportAux
import all Z6.Proofs.AugmentedProvisionalBoundsAtAllSubcriticalTimes
import all Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.EntryDyadicPositivePiecesAux5
import Z6.Assembly.PhiBounds
import Z6.Bridge.Critical
import Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CenteredContactContractionAux
import all Z6.Proofs.BoundedMarksBoundaryPairing
import Z6.Proofs.CenteredContactContractionAux2
import Z6.Proofs.CommonBoundaryWeightForm

import all Z6.Proofs.FourierVarianceThresholds

/-! # Contact estimates for the inner ball -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

namespace Contact
open Auxiliary265
open Auxiliary1208 (Mark Freq)
variable {L : ℕ} {β : ℝ≥0}

open Auxiliary257 in
private theorem schur (L : ℕ) (β : ℝ≥0) (f : Mark) : ‖∫ q, conj (f q.2.1) * f q.2.2 *
        ((1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)) : ℝ) : ℂ)
        ∂boundaryMeasure L β‖ₑ ≤
    ∫⁻ q, ‖f q.2.1‖ₑ ^ 2 * overlapFactor L β q ∂boundaryMeasure L β := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hs := lintegral_swap L β (fun A => ‖f A‖ₑ ^ 2)
  rw [lintegral_boundaryMeasure, lintegral_boundaryMeasure] at hs ⊢
  rw [← ENNReal.mul_le_mul_iff_right (two_ne_zero) ENNReal.ofNat_ne_top (a := 2),
    two_mul (∑' q, cM L β q * (‖f q.2.1‖ₑ ^ 2 * overlapFactor L β q))]
  conv_rhs => rhs; rw [← hs]
  rw [← tsum_add, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun q => ?_
  have hc : ‖conj (f q.2.1)‖ₑ = ‖f q.2.1‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  rw [eNorm_mul, eNorm_mul, hc, ← ofReal_norm ((_ : ℝ) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (bw_nonneg L β _ _ _), ← mul_add, ← add_mul, mul_left_comm,
    ← mul_assoc 2]
  exact mul_le_mul_right (mul_le_mul_left (two_mul_le_sq_add _ _) _) _
/-- Schur's inequality for the difference between the product and the
alternating block, for arbitrary square-integrable covariant tests. -/
private theorem boundary_form {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) :
    let bd := fun A => contactOperator L β (contactOperator L β f) A -
      markedBlock L β (fun _ _ _ _ => 1) f A
    Integrable (fun ω => let A := cluster ω 0
      ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (f A) * bd A) (percolationMeasure L β) ∧
    ‖clusterInner L β f bd‖ₑ ≤ volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖f A‖ₑ ^ 2) := by
  intro bd; have hc := Auxiliary257.fFin_cov hf.1
  have hfin : volumeBiased L β (fun A => (‖Auxiliary257.fFin f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    convert hf.2 using 1
    exact Auxiliary257.volumeBiased_congr hβ fun A hA _ => by rw [Auxiliary257.fFin_of_finite hA]
  obtain ⟨-, -, -, hi, -, he⟩ := alternating_exposure_boundary_identity hL hβ θ _ hc hfin
  beta_reduce at hi he
  rw [Auxiliary257.block_eq L β θ _ hc, ← Auxiliary257.markedBlock_fFin L β _ f, ← Auxiliary257.contactOperator_fFin L β f] at hi he
  constructor
  · refine hi.congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [bd]; rw [mul_assoc]; exact Auxiliary257.enc_mul_eq fun h => by rw [Auxiliary257.fFin_of_finite h]
  have hg (A : Set Site) (x : Site) : ‖Auxiliary257.fFin f (x +ᵥ A)‖ₑ ^ 2 = ‖Auxiliary257.fFin f A‖ₑ ^ 2 := by
    rw [Auxiliary257.fFin_vadd hf.1, eNorm_mul, ← ofReal_norm (mFourier _ _), Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one, one_mul]
  have h := schur L β (Auxiliary257.fFin f)
  rw [← he, ← volumeBiased_boundaryOverlapWeight_mul hβ (fun A => ‖Auxiliary257.fFin f A‖ₑ ^ 2) hg] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (Auxiliary257.volumeBiased_congr hβ fun A hA _ => by rw [Auxiliary257.fFin_of_finite hA]))
  congr 1; unfold clusterInner volumeBiasedComplex
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact Auxiliary257.enc_mul_eq fun h => by dsimp only; rw [Auxiliary257.fFin_of_finite h]
private theorem contact_mem {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) : contactOperator L β f ∈ clusterHilbert L β θ :=
  ⟨Auxiliary437.contact_covariant hL hβ f hf.1 hf.2, Auxiliary437.contact_fin hL hβ hf.1 hf.2⟩
private theorem contact_sq {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) :
    nsq L β (contactOperator L β f) = ENNReal.ofReal (clusterInner L β f (contactOperator L β (contactOperator L β f))).re := by
  have ht := contact_mem hL hβ hf
  rw [Auxiliary437.contact_symm hL hβ f _ hf.1 ht.1 hf.2 ht.2, Auxiliary504.self_inner hβ, Complex.ofReal_re]
  exact (ENNReal.ofReal_toReal ht.2.ne).symm
private theorem form_split {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) :
    let B := markedBlock L β (fun _ _ _ _ => 1) f
    let TT := contactOperator L β (contactOperator L β f)
    clusterInner L β f TT = clusterInner L β f B + clusterInner L β f (fun A => TT A - B A) := by
  intro B TT; have ht := contact_mem hL hβ (contact_mem hL hβ hf)
  have hi := integrable_inner hβ (f := f) (g := TT) hf.2.ne ht.2.ne; have hd := (boundary_form hL hβ hf).1
  have hb : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * B (cluster ω 0))) (percolationMeasure L β) := by
    refine (hi.sub hd).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.sub_apply, TT, B]; ring
  rw [← sub_eq_iff_eq_add', clusterInner, clusterInner, clusterInner, volumeBiasedComplex,
    volumeBiasedComplex, volumeBiasedComplex, ← sub_div, ← integral_sub hi hb]
  congr 2
  funext ω; ring
private theorem centered_block {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) (hc : clusterInner L β (fourierMark θ) f = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hop : F22.clusterOperatorNorm L β θ
      (fun v => markedBlock L β (fun _ _ _ _ => 1) (v - markProjection L β θ v)) ≤ ENNReal.ofReal τ ∨
      F22.operatorProfileError L β θ ≤ ENNReal.ofReal τ) :
    ‖clusterInner L β f (markedBlock L β (fun _ _ _ _ => 1) f)‖ₑ ≤ ENNReal.ofReal τ * nsq L β f := by
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal (show nsq L β f ≠ ⊤ from hf.2.ne), ← ENNReal.ofReal_mul hτ]
  apply ENNReal.ofReal_le_ofReal; apply Auxiliary1020.inner_block_centered hβ hf.1 hf.2 hc hτ; intro g hgc hn hz
  have hg : g ∈ clusterHilbert L β θ := by
    refine ⟨hgc, lt_top_iff_ne_top.mpr fun h => ?_⟩
    change nsq L β g ^ (1 / 2 : ℝ) ≤ 1 at hn; rw [show nsq L β g = ⊤ from h, ENNReal.top_rpow_of_pos (by norm_num)] at hn
    exact ENNReal.one_ne_top (top_le_iff.mp hn)
  have he : markProjection L β θ g = 0 := by
    funext A; rw [markProjection, normalizedMark_eq, inner_const_mul_left, hz, mul_zero, zero_mul]; rfl
  rcases hop with hop|hop
  · unfold F22.clusterOperatorNorm at hop
    simpa only [he, sub_zero] using iSup₂_le_iff.mp hop (⟨g, hg⟩ : clusterHilbert L β θ) hn
  unfold F22.operatorProfileError F22.clusterOperatorNorm at hop
  simpa only [he, smul_zero, sub_zero] using iSup₂_le_iff.mp hop (⟨g, hg⟩ : clusterHilbert L β θ) hn

/-- The estimate needed for compression uses only the upper Rayleigh bound
on vectors orthogonal to the mark. -/
private theorem block_of_bounds {θ : Auxiliary1208.Freq} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {τ : ℝ} (hτ : 0 ≤ τ) (hop : F22.clusterOperatorNorm L β θ
      (fun v => markedBlock L β (fun _ _ _ _ => 1) (v - markProjection L β θ v)) ≤ ENNReal.ofReal τ ∨
      F22.operatorProfileError L β θ ≤ ENNReal.ofReal τ) :
    ∀ g ∈ clusterHilbert L β θ, clusterInner L β (fourierMark θ) g = 0 →
      ENNReal.ofReal (clusterInner L β g (markedBlock L β (fun _ _ _ _ => 1) g)).re ≤
        ENNReal.ofReal τ * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2) := by
  intro g hg hc; refine le_trans ?_ (centered_block hβ hg hc hτ hop); rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)
/-- On the orthogonal complement the only cost beyond the alternating
operator error is the weighted boundary form. -/
private theorem centered {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) (hc : clusterInner L β (fourierMark θ) f = 0)
    {τ : ℝ} (hop : ∀ g ∈ clusterHilbert L β θ, clusterInner L β (fourierMark θ) g = 0 →
      ENNReal.ofReal (clusterInner L β g (markedBlock L β (fun _ _ _ _ => 1) g)).re ≤
        ENNReal.ofReal τ * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) :
    volumeBiased L β (fun A => ‖contactOperator L β f A‖ₑ ^ 2) ≤ ENNReal.ofReal τ * volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) +
      volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖f A‖ₑ ^ 2) := by
  change nsq L β (contactOperator L β f) ≤ _; rw [contact_sq hL hβ hf, form_split hL hβ hf]; rw [Complex.add_re]
  refine ENNReal.ofReal_add_le.trans (add_le_add (hop f hf hc) (le_trans ?_ (boundary_form hL hβ hf).2)); rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)
private theorem rows {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) : Auxiliary142.ContactRows L β f := by
  intro A; have h := Auxiliary93.contact_at hL hβ f (Auxiliary437.cov_finset hf.1) (Auxiliary93.energy_finite hβ f hf.2) A; exact ⟨h.1, h.2.1⟩
private theorem sq_inner {f : Auxiliary1208.Mark} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : Mark} (hf : nsq L β f ≠ ⊤) (hg : nsq L β g ≠ ⊤) :
    ‖clusterInner L β f g‖ₑ ^ 2 ≤ nsq L β f * nsq L β g := by
  have h := norm_inner_le hβ hf hg; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h; have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg, ← ENNReal.toReal_mul] at h'
  exact (ENNReal.ofReal_le_ofReal h').trans ENNReal.ofReal_toReal_le
private theorem projection_data {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ) :
    ∃ b : ℂ, markProjection L β θ f = (fun A => b * fourierMark θ A) ∧ ‖b‖ₑ ^ 2 ≤ nsq L β f * ENNReal.ofReal (phi L β θ)⁻¹ := by
  refine ⟨_, Auxiliary437.proj_eq hφ f, ?_⟩
  have h := sq_inner hβ (Auxiliary437.x_fin hβ θ).ne hf.2.ne; rw [(nsq_fourierMark hβ θ).1] at h
  rw [div_eq_mul_inv, eNorm_mul, mul_pow, ← Complex.ofReal_inv,
    ← ofReal_norm (((phi L β θ)⁻¹ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_left h _).trans_eq ?_
  rw [mul_comm _ (nsq L β f), mul_assoc, sq, ← mul_assoc (ENNReal.ofReal (phi L β θ)),
    ← ENNReal.ofReal_mul hφ.le, mul_inv_cancel₀ hφ.ne', ENNReal.ofReal_one, one_mul]
private theorem perp_data {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ) :
    let p := fun A => f A - markProjection L β θ f A
    p ∈ clusterHilbert L β θ ∧ clusterInner L β (fourierMark θ) p = 0 ∧ nsq L β p ≤ 4 * nsq L β f := by
  intro p; have hp : nsq L β p < ⊤ := Auxiliary437.sub_fin hβ hf.2 (Auxiliary437.proj_fin hβ hφ f)
  refine ⟨⟨Auxiliary437.q_cov hφ hf.1, hp⟩, Auxiliary437.q_orth hβ hφ hf.2, ?_⟩
  refine le_trans (b := nsq L β f) ?_ (le_mul_of_one_le_left' (by norm_num))
  apply (ENNReal.toReal_le_toReal hp.ne hf.2.ne).mp
  exact (Real.sqrt_le_sqrt_iff ENNReal.toReal_nonneg).mp (Auxiliary437.q_le hβ hφ hf.2)
private theorem contact_decomp {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) {b : ℂ}
    (hb : markProjection L β θ f = (fun A => b * fourierMark θ A)) :
    let p := fun A => f A - markProjection L β θ f A
    (fun A => contactOperator L β f A - markRayleigh L β θ * markProjection L β θ f A) =
      fun A => contactOperator L β p A + b * markResidual L β θ A := by
  intro p; have hx : fourierMark θ ∈ clusterHilbert L β θ :=
    ⟨isCovariant_fourierMark _, (nsq_fourierMark_le_one hβ θ).trans_lt ENNReal.one_lt_top⟩
  have hp : p = fun A => f A + -b * fourierMark θ A := by
    simp only [p, hb, neg_mul, sub_eq_add_neg]
  have ht : contactOperator L β p = fun A =>
      contactOperator L β f A + -b * contactOperator L β (fourierMark θ) A := by
    rw [hp]; exact Auxiliary142.contact_add_mul (rows hL hβ hf) (rows hL hβ hx) (-b)
  rw [ht, hb]
  funext A
  dsimp only [markResidual]; ring
private theorem good_weight {f : Auxiliary1208.Mark} {t : ℝ≥0∞} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : ∀ A, ¬ boundaryOverlapWeight L β A ≤ t → f A = 0) :
    volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖f A‖ₑ ^ 2) ≤ t * nsq L β f := by
  unfold nsq; rw [← volumeBiased_const_mul hβ]; apply volumeBiased_mono'; intro A
  by_cases h : boundaryOverlapWeight L β A ≤ t
  · exact mul_le_mul_left h _
  · simp [hs A h]
private theorem perp_weight {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {b : ℂ} (hb : markProjection L β θ f = (fun A => b * fourierMark θ A))
    {t : ℝ≥0∞} (hs : ∀ A, ¬ boundaryOverlapWeight L β A ≤ t → f A = 0) :
    volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖f A - markProjection L β θ f A‖ₑ ^ 2) ≤
      2 * (t * nsq L β f) + 2 * ‖b‖ₑ ^ 2 * volumeBiased L β (boundaryOverlapWeight L β) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_right (good_weight hβ hs) 2) le_rfl)
  rw [← volumeBiased_const_mul hβ, ← volumeBiased_const_mul hβ, ← volumeBiased_add' hβ]; apply volumeBiased_mono'; intro A
  have hx : ‖fourierMark θ A‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (norm_fourierMark_le θ A)
  have he : ‖f A - markProjection L β θ f A‖ₑ ≤ ‖f A‖ₑ + ‖b‖ₑ := by
    rw [hb]; refine eNorm_sub_le.trans (add_le_add le_rfl ?_); rw [eNorm_mul]; exact mul_le_of_le_one_right' hx
  have hsq : (‖f A‖ₑ + ‖b‖ₑ) ^ 2 ≤ 2 * (‖f A‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
    rw [add_sq, mul_assoc, two_mul (‖f A‖ₑ ^ 2 + ‖b‖ₑ ^ 2)]
    refine (add_le_add (add_le_add le_rfl (Auxiliary257.two_mul_le_sq_add _ _)) le_rfl).trans_eq ?_; ring
  refine (mul_le_mul_right ((pow_le_pow_left' he 2).trans hsq) _).trans_eq ?_; ring

/-- Quantitative compression at one frequency. The unnormalized projection
coefficient costs one inverse power of the Fourier profile φ. -/
private theorem compress {θ : Auxiliary1208.Freq} {f : Auxiliary1208.Mark} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ)
    {τ : ℝ} (hop : ∀ g ∈ clusterHilbert L β θ, clusterInner L β (fourierMark θ) g = 0 →
      ENNReal.ofReal (clusterInner L β g (markedBlock L β (fun _ _ _ _ => 1) g)).re ≤
        ENNReal.ofReal τ * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2))
    {t : ℝ≥0∞} (hs : ∀ A, ¬ boundaryOverlapWeight L β A ≤ t → f A = 0) :
    nsq L β (fun A => contactOperator L β f A - markRayleigh L β θ * markProjection L β θ f A) ≤
      (8 * ENNReal.ofReal τ + 4 * t + 4 * ENNReal.ofReal (phi L β θ)⁻¹ * volumeBiased L β (boundaryOverlapWeight L β) +
        2 * ENNReal.ofReal (phi L β θ)⁻¹ * markVariance L β θ) * nsq L β f := by
  obtain ⟨b, hb, hbn⟩ := projection_data hβ hf hφ; obtain ⟨hp, hpc, hpn⟩ := perp_data hβ hf hφ
  have hc := centered hL hβ hp hpc hop
  have hw := perp_weight hβ hb hs; rw [contact_decomp hL hβ hf hb]; refine (nsq_add_le hβ _ _).trans ?_
  rw [nsq_const_mul hβ b]; have hr : nsq L β (markResidual L β θ) = markVariance L β θ := rfl; rw [hr]
  refine (add_le_add (mul_le_mul_right (hc.trans (add_le_add
    (mul_le_mul_right hpn _) hw)) 2) (mul_le_mul_right (mul_le_mul_left hbn _) 2)).trans ?_
  refine (add_le_add (mul_le_mul_right (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_left (mul_le_mul_right hbn 2) _))) 2) le_rfl).trans_eq ?_
  ring
private theorem rates {d A B D φ : ℝ} {mass var : ℝ≥0∞} (hd : 0 < d) (hd₁ : d ≤ 1) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hp : φ⁻¹ ≤ 2 * A * d ^ (-(0.000002 : ℝ)))
    (hm : mass ≤ ENNReal.ofReal (B * d ^ (1 / 100 : ℝ)))
    (hv : var ≤ ENNReal.ofReal (B * d ^ (1 / 100 : ℝ))) :
    let C := 8 * D + 4 + 8 * A * B + 4 * A * B
    8 * ENNReal.ofReal (D * d ^ (1 / 288 : ℝ)) + 4 * ENNReal.ofReal (d ^ (1 / 100 : ℝ)) +
      4 * ENNReal.ofReal φ⁻¹ * mass + 2 * ENNReal.ofReal φ⁻¹ * var ≤
      ENNReal.ofReal (C ^ 2 * d ^ (1 / 288 : ℝ)) := by
  intro C; have hp' := ENNReal.ofReal_le_ofReal hp
  have hc : 1 ≤ C := by dsimp [C]; linarith only [hD, hA, mul_pos hA hB]
  have hx : 4 * ENNReal.ofReal φ⁻¹ * mass ≤ ENNReal.ofReal (8 * A * B * d ^ (1 / 288 : ℝ)) := by
    refine (mul_le_mul' (mul_le_mul_right hp' 4) hm).trans ?_
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁
      (by norm_num : (1 / 288 : ℝ) ≤ -(0.000002) + 1 / 100)) (by positivity))
    rw [Real.rpow_add hd]; exact le_of_eq (by ring)
  have hy : 2 * ENNReal.ofReal φ⁻¹ * var ≤ ENNReal.ofReal (4 * A * B * d ^ (1 / 288 : ℝ)) := by
    refine (mul_le_mul' (mul_le_mul_right hp' 2) hv).trans ?_
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁
      (by norm_num : (1 / 288 : ℝ) ≤ -(0.000002) + 1/100)) (by positivity))
    rw [Real.rpow_add hd]; exact le_of_eq (by ring)
  have hz := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (show (1 / 288 : ℝ) ≤ 1 / 100 by norm_num))
  refine (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right hz 4)) hx) hy).trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_ofNat (n := 4),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : (2 : ℕ) ≠ 0)) (by positivity))
  dsimp only [C]; exact le_of_eq (by ring)

private noncomputable abbrev cost (B D : ℝ) := 8 * D + 4 + 8 * 2 * B + 4 * 2 * B

private theorem mass_rate {d G c B : ℝ} {p : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hc : 0 < c) (hB : 0 < B)
    (hG : c * d ^ (0.287:ℝ) ≤ G) (hp : p ≤ ENNReal.ofReal (B * d ^ (59/100:ℝ))) :
    ENNReal.ofReal (d ^ (1/100:ℝ)) + ENNReal.ofReal (1/G^2) * p ≤
      ENNReal.ofReal ((1 + (c^2)⁻¹ * B) * d ^ (1/100:ℝ)) := by
  rw [add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add le_rfl ((mul_le_mul' (ENNReal.ofReal_le_ofReal
    (show 1/G^2 ≤ 1/(c*d^(0.287:ℝ))^2 by gcongr)) hp).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_pow, mul_inv,
    ← Real.rpow_mul_natCast hd.le, ← Real.rpow_neg hd.le, mul_mul_mul_comm, ← Real.rpow_add hd]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by positivity))

private theorem at_frequency {θ : Auxiliary1208.Freq} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (hd₁ : flowLambda L β ≤ 1) (hξ : 0 < corrLength L β)
    {B D : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hm : volumeBiased L β (boundaryOverlapWeight L β) ≤ ENNReal.ofReal (B * flowLambda L β ^ (1/100:ℝ)))
    (hv : markVariance L β θ ≤ ENNReal.ofReal (B * flowLambda L β ^ (1/100:ℝ)))
    (he : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (D * flowLambda L β ^ (1/288:ℝ)))
    (hθ : torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-0.000001:ℝ))
    (hp : |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| ≤ 1) :
    ∀ v ∈ clusterHilbert L β θ, Auxiliary1208.sq L β (fun A =>
       contactOperator L β (Auxiliary1208.cut L β (cutLevel L β) v) A -
       Auxiliary1208.rankRight L β (cutLevel L β) θ v A) ≤
      ENNReal.ofReal ((cost B D * flowLambda L β ^ (1/576:ℝ))^2) * Auxiliary1208.sq L β v := by
  have hu : 1 ≤ flowLambda L β ^ (-0.000002:ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd₁ (by norm_num)
  have hs := pow_le_pow_left₀ (show 0 ≤ torusFreqNorm θ * corrLength L β by unfold torusFreqNorm; positivity) hθ 2
  rw [← Real.rpow_mul_natCast hd.le] at hs
  norm_num only [Nat.cast_ofNat, show (-0.000001:ℝ)*2 = -0.000002 by norm_num] at hs
  have hpi : (phi L β θ)⁻¹ ≤ 2 * 2 * flowLambda L β ^ (- (0.000002:ℝ)) := by
    linarith only [(abs_le.mp hp).2,hu,hs]
  have hφ := (phi_bounds hL hβ θ).2.2.1.trans_le (phi_bounds hL hβ θ).2.2.2
  have hop := block_of_bounds hβ (by positivity) (.inr he)
  intro v hmem
  have hq := Auxiliary1208.cut_le (L := L) (β := β) (cutLevel L β) v
  have hc := compress hL hβ ⟨Auxiliary1208.cut_cov (cutLevel L β) hmem.1,hq.trans_lt hmem.2⟩ hφ hop
    (t := cutLevel L β) (fun _ h => ite_eq_right h)
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le, show (1/576:ℝ) * ↑(2:ℕ) = 1/288 by norm_num]
  exact hc.trans (mul_le_mul' (rates hd hd₁ (by norm_num : (0:ℝ) < 2) hB hD hpi hm hv) hq)

end Contact

namespace Path
open Auxiliary1208 (Shape Mark Freq)
private theorem test_atom_bound {f g : Set Site → ℂ} {b d : ℝ≥0}
    (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d) (C E : Shape) :
    ‖f E.1 * g C.1‖ₑ ≤ ((b*d : ℝ≥0) : ℝ≥0∞) := by
  rw [eNorm_mul, ENNReal.coe_mul]
  gcongr
  · exact (ofReal_norm _).symm.le.trans (by simpa using ENNReal.ofReal_le_ofReal (hf E))
  · exact (ofReal_norm _).symm.le.trans (by simpa using ENNReal.ofReal_le_ofReal (hg C))

private noncomputable def pathWeight (L : ℕ) (β : ℝ≥0) (A E C : Finset Site) : ℝ≥0∞ :=
  (Auxiliary93.shapeProb L β A E * mergeRate L A E) * Auxiliary93.edge L β E C

private theorem path_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∑' p : Finset Site × Finset Site, pathWeight L β A p.1 p.2) ≠ ⊤ := by
  rw [tsum_prod']
  simp only [pathWeight, ENNReal.tsum_mul_left]
  apply ne_of_lt
  calc
    _ ≤ ∑' E : Finset Site, Auxiliary93.edge L β A E * susceptibility L β := by
      refine tsum_le_tsum fun E => (mul_le_mul_right (Auxiliary93.edge_row_le hL β E) _).trans_eq ?_
      unfold Auxiliary93.edge
      ac_rfl
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top ((Auxiliary93.edge_row_le hL β A).trans_lt
        (ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ))) (susceptibility_lt_top hβ)

private theorem path_summable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (f g : Set Site → ℂ)
    (b d : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d) :
    Summable fun p : Finset Site × Finset Site =>
      ((pathWeight L β A p.1 p.2).toReal : ℂ) * (f p.1 * g p.2) := by
  apply Summable.of_eNorm
  have ht := path_finite hL hβ A
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ht (ENNReal.coe_ne_top (r := b*d))) ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun ⟨E,C⟩ => ?_
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [pathWeight]
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [pathWeight, Auxiliary93.edge]
  rw [eNorm_mul, Auxiliary93.enorm_real _ (ne_top_of_le_ne_top ht (le_tsum _ (E,C)))]
  exact mul_le_mul_right (test_atom_bound hf hg ⟨C,hC⟩ ⟨E,hE⟩) _

private theorem contact_row {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℂ) (d : ℝ≥0)
    (hf : ∀ E : Shape, ‖F E.1‖ ≤ d) (A : Finset Site) :
    contactOperator L β F A =
      (∑' E : Finset Site, ((Auxiliary93.edge L β A E).toReal : ℂ) * F E) /
      ((flowG L β * chiReal L β * A.card : ℝ) : ℂ) := by
  have ht := (Auxiliary93.edge_row_le hL β A).trans_lt (ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ))
  have hb : (∑' E : Finset Site, Auxiliary93.edge L β A E * ‖F E‖ₑ) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ht (ENNReal.coe_lt_top (r := d)))
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun E => ?_
    rcases E.eq_empty_or_nonempty with rfl | hE
    · simp [Auxiliary93.edge]
    · exact mul_le_mul_right ((ofReal_norm _).symm.le.trans
        (by simpa using ENNReal.ofReal_le_ofReal (hf ⟨E,hE⟩))) _
  rw [contactOperator, finLift_coe]
  change _ * (∫ ω, ∑' E : clustersOff A ω, Auxiliary93.contactIntegrand L A F E.1 ∂percolationMeasure L β) = _
  rw [(Auxiliary93.contact_integral hL β A F hb).2.2, div_eq_mul_inv, mul_comm]

private theorem contact_uniform {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℂ) (d : ℝ≥0)
    (hf : ∀ E : Shape, ‖F E.1‖ ≤ d) (A : Shape) :
    ‖contactOperator L β F A.1‖ ≤ d / flowG L β := by
  let F' (E : Set Site) := if E.Finite ∧ E.Nonempty then F E else 0
  have hF (E : Set Site) : ‖F' E‖ ≤ d := by
    dsimp only [F']
    split_ifs with h
    · simpa only [h.1.coe_toFinset] using hf ⟨h.1.toFinset, h.1.toFinset_nonempty.mpr h.2⟩
    · simp
  have he : contactOperator L β F A.1 = contactOperator L β F' A.1 := by
    rw [contact_row hL hβ F d hf, contact_row hL hβ F' d (fun E => hF E.1)]
    congr 1
    refine tsum_congr fun E => ?_
    rcases E.eq_empty_or_nonempty with rfl | hE
    · simp [Auxiliary93.edge]
    · simp [F', hE]
  rw [he, div_eq_mul_inv]
  exact Auxiliary417.contactOperator_bound' hL hβ F' hF A.1

private theorem product_actual {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A : Shape)
    (f g : Set Site → ℂ) (b d : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d) :
    contactOperator L β (fun E => f E * contactOperator L β g E) A.1 =
      (∑' C : Finset Site, ∑' E : Finset Site, ((pathWeight L β A.1 E C).toReal : ℂ) *
        (f E * g C)) / ((flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card : ℝ) : ℂ) := by
  have hb (E : Shape) : ‖f E.1 * contactOperator L β g E.1‖ ≤ b * (d / flowG L β) := by
    rw [norm_mul]
    exact mul_le_mul (hf E) (contact_uniform hL hβ g d hg E) (norm_nonneg _) b.coe_nonneg
  rw [contact_row hL hβ _ ⟨_, mul_nonneg b.coe_nonneg (div_nonneg d.coe_nonneg hG.le)⟩ hb,
    (path_summable hL hβ A.1 f g b d hf hg).tsum_comm, ← tsum_div_const, ← tsum_div_const]
  refine tsum_congr fun E => ?_
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [Auxiliary93.edge, pathWeight]
  rw [contact_row hL hβ g d hg, ← tsum_div_const, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_div_const, ← tsum_div_const]
  refine tsum_congr fun C => ?_
  simp only [pathWeight, Auxiliary93.edge, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  have he : (E.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  field_simp

private noncomputable def inc (L : ℕ) (β : ℝ≥0) (A C E : Finset Site) : ℝ :=
  Real.exp ((β : ℝ) * (mergeRate L E ((A : Set Site) ∩ C)).toReal)

private theorem tilt_product {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C E : Finset Site) :
    (Auxiliary93.shapeProb L β A E).toReal * (Auxiliary93.shapeProb L β E C).toReal =
      (Auxiliary93.shapeProb L β ∅ C).toReal * (Auxiliary93.shapeProb L β (A ∪ C) E).toReal * inc L β A C E := by
  by_cases ha : Disjoint E A
  · by_cases hc : Disjoint E C
    · have hac := Finset.disjoint_union_right.mpr ⟨ha, hc⟩
      let W (D : Set Site) := (mergeRate L E D).toReal
      have hdel (U D : Finset Site) (hd : Disjoint D U) :
          (Auxiliary93.shapeProb L β U D).toReal = (Auxiliary93.shapeProb L β ∅ D).toReal *
            Real.exp ((β : ℝ) * (mergeRate L D U).toReal) := by
        rw [Auxiliary93.shapeProb_delete hL β hd, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul, Real.exp_neg]
        field_simp
      rw [hdel A E ha, hdel E C hc.symm, hdel (A ∪ C) E hac, Auxiliary45.mergeRate_symm L C E]
      have hW : W A + W C = W ((A : Set Site) ∪ C) + W ((A : Set Site) ∩ C) := by
        have hfin (S : Set Site) : mergeRate L E S ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL E S)
        simpa only [W, ENNReal.toReal_add (hfin _) (hfin _)] using
          congrArg ENNReal.toReal (Auxiliary93.merge_union_inter L E (A : Set Site) C)
      change _ * Real.exp (β * W A) * (_ * Real.exp (β * W C)) =
        _ * (_ * Real.exp (β * W (↑(A ∪ C : Finset Site)))) * Real.exp (β * W ((A : Set Site) ∩ C))
      rw [Finset.coe_union]
      have he := congrArg (fun x : ℝ => Real.exp ((β : ℝ) * x)) hW
      simp only [mul_add, Real.exp_add] at he
      linear_combination (Auxiliary93.shapeProb L β ∅ E).toReal * (Auxiliary93.shapeProb L β ∅ C).toReal * he
    · rw [Auxiliary93.shapeProb_eq_zero (fun h => hc h.symm),
        Auxiliary93.shapeProb_eq_zero (fun h => hc (Finset.disjoint_union_right.mp h).2)]
      simp
  · rw [Auxiliary93.shapeProb_eq_zero ha,
      Auxiliary93.shapeProb_eq_zero (fun h => ha (Finset.disjoint_union_right.mp h).1)]
    simp

private noncomputable def denom (L : ℕ) (β : ℝ≥0) (A C : Shape) : ℝ :=
  flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card

private noncomputable def normalizedSum (L : ℕ) (β : ℝ≥0) (A C : Shape) (H : Finset Site → ℂ) : ℂ :=
  (∑' z : Site, H (z +ᵥ C.1)) / (denom L β A C : ℂ)

private theorem normalize_root_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Shape) (H : Finset Site → ℂ) (k : ℝ≥0∞) (hk : k ≠ ⊤)
    (hN : ∀ C : Shape, (∑' z : Site, ‖H (z +ᵥ C.1)‖ₑ) ≤ k * C.1.card) :
    (∑' C : Shape, ((Auxiliary1208.prob L β C).toReal : ℂ) * normalizedSum L β A C H) =
      (∑' C : Finset Site, ((Auxiliary93.shapeProb L β ∅ C * C.card).toReal : ℂ) * H C) /
        ((flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card : ℝ) : ℂ) := by
  have hf : (∑' C : Finset Site, ∑' z : Site, Auxiliary93.rootProb L β C * ‖H (C.image (· + z))‖ₑ) < ⊤ := by
    simp_rw [ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' C : Finset Site, Auxiliary93.rootedMass L β C * k := by
        apply tsum_le_tsum
        intro C
        rcases C.eq_empty_or_nonempty with rfl | hC
        · have he : Auxiliary93.rootProb L β ∅ = 0 := (Auxiliary93.rootProb_eq L β ∅).trans (ite_eq_right (Finset.notMem_empty _))
          simp [he, Auxiliary93.rootedMass]
        · have hu := hN ⟨C, hC⟩
          simp only [Auxiliary257.finset_vadd_eq_image] at hu
          exact (mul_le_mul_right hu _).trans_eq (by unfold Auxiliary93.rootedMass; ac_rfl)
      _ < ⊤ := by rw [ENNReal.tsum_mul_right, Auxiliary93.root_mass_total hβ]
                  exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) hk.lt_top
  rw [← Auxiliary93.sum_shift_rooted L β H hf, ← tsum_div_const]
  rw [← Auxiliary1208.sum_shape (fun C : Finset Site =>
    ((Auxiliary93.rootProb L β C).toReal * (∑' z : Site, H (C.image (· + z)))) /
      ((flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card : ℝ) : ℂ)) (by simp [Auxiliary93.rootProb])]
  refine tsum_congr fun C => ?_
  simp only [Auxiliary1208.prob, Auxiliary93.rootProb, normalizedSum, denom, Auxiliary257.finset_vadd_eq_image,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, ← chiReal_coe]
  have hc : (C.1.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.2.card_pos.ne'
  simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
  field_simp

private noncomputable abbrev closedW (L : ℕ) (β : ℝ≥0) (A E C : Finset Site) : ℝ :=
  (Auxiliary93.shapeProb L β ∅ C * C.card).toReal * (Auxiliary1208.kernelWeight L β A C E).toReal

private theorem closed_le_path {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A E C : Finset Site) :
    closedW L β A E C ≤ (pathWeight L β A E C).toReal := by
  have he : (pathWeight L β A E C).toReal = closedW L β A E C * inc L β A C E := by
    simp only [pathWeight, Auxiliary93.edge, closedW, Auxiliary1208.kernelWeight, ENNReal.toReal_mul,
      Auxiliary45.mergeRate_symm L (C : Set Site) E]
    linear_combination (C.card : ℝ≥0∞).toReal * (mergeRate L A E).toReal *
      (mergeRate L E C).toReal * tilt_product hL β A C E
  rw [he]
  exact le_mul_of_one_le_right (by unfold closedW; positivity) (Real.one_le_exp_iff.mpr (by positivity))

variable {L : ℕ} {β : ℝ≥0}
private theorem block_actual (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} (A : Shape) {f g : Mark} {b d : ℝ≥0}
    (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d) (hgc : IsCovariant θ g)
    (hgs : Auxiliary1208.sq L β g < ⊤) :
    markedBlock L β (fun _ E _ _ => f E) g A.1 =
      (∑' C : Finset Site, ∑' E : Finset Site, (closedW L β A.1 E C : ℂ) * (f E * g C)) /
      ((flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card : ℝ) : ℂ) := by
  let H (C : Finset Site) := markedContactKernel L β (fun _ E _ _ => f E) A.val C * g C
  let k := ((b*d : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (chiReal L β * A.1.card)
  have hN (C : Shape) : (∑' z : Site, ‖H (z +ᵥ C.1)‖ₑ) ≤ k * C.1.card := by
    have hshift (z : Site) : ‖((Auxiliary93.kernel L β A.1 (C.1.image (· + z))).toReal : ℂ)‖ₑ =
        Auxiliary93.kernel L β A.1 (z +ᵥ C.1) := by
      rw [Auxiliary257.finset_vadd_eq_image, Auxiliary93.enorm_real _]
      rw [Auxiliary93.kernel_expand hβ]; exact Auxiliary1208.kernel_finite hβ _ _
    have hK := Auxiliary93.kernel_shift_majorant hL hβ A.1 C.1
    simp_rw [hshift] at hK
    rw [ENNReal.ofReal_mul (mul_nonneg (Auxiliary140.chi_pos hβ).le (Nat.cast_nonneg _)),
      ENNReal.ofReal_natCast] at hK
    unfold k
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right hK _)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    have hc : (z +ᵥ C.1 : Finset Site).Nonempty := by simpa using C.2
    have hu := (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hg ⟨_,hc⟩))
    rw [ENNReal.ofReal_coe_nnreal] at hu
    rw [eNorm_mul, ENNReal.coe_mul]
    exact (mul_le_mul' (Auxiliary1208.kernel_norm hL hβ A.1 _ f b hf) hu).trans_eq (by ac_rfl)
  rw [Auxiliary1208.block_sum hL hβ hf hgc hgs]
  refine Eq.trans ?_ ((normalize_root_sum hβ A H k
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hN).trans ?_)
  · refine tsum_congr fun C => ?_
    rw [mul_assoc]
    congr 1
    rw [Auxiliary1208.coef, normalizedSum, div_mul_eq_mul_div, ← tsum_mul_right]
    unfold denom
    congr 1
    refine tsum_congr fun z => ?_
    simp only [H,Finset.coe_vadd_finset,hgc C.1 C.1.finite_toSet z]
    ring
  · congr 1
    refine tsum_congr fun C => ?_
    unfold H
    rw [Auxiliary1208.kernel_series hL hβ _ _ f b hf, ← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr fun E => by rw [closedW,Complex.ofReal_mul]; ring

end Path

namespace Path
open Auxiliary1208 (Shape Mark Freq absMark)
variable {L : ℕ} {β : ℝ≥0}

private theorem norm_gap {ι ι' : Type} (w k : ι × ι' → ℝ) (v : ι × ι' → ℂ) (g : ι × ι' → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hk : ∀ p, 0 ≤ k p) (hw : ∀ p, k p ≤ w p) (hg : ∀ p, 0 ≤ g p)
    (h : Summable (fun p => w p * g p)) (hv : ∀ p, w p ≠ 0 → ‖v p‖ ≤ b * g p) :
    let S (a : ι × ι' → ℝ) (f : ι × ι' → ℂ) := ∑' y, ∑' x, (a (x,y) : ℂ) * f (x,y)
    ‖S w v - S k v‖ ≤ b * ‖S w (fun p => (g p : ℂ)) - S k (fun p => (g p : ℂ))‖ := by
  intro S
  have hw0 p := (hk p).trans (hw p)
  have hsum (a : ι × ι' → ℝ) (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ w p) :
      Summable (fun p => a p * g p) ∧ Summable (fun p => (a p : ℂ) * v p) := by
    have hr := Summable.of_nonneg_of_le (fun p => mul_nonneg (ha p) (hg p))
      (fun p => mul_le_mul_of_nonneg_right (ha' p) (hg p)) h
    refine ⟨hr,Summable.of_norm_bounded (hr.mul_left b) fun p => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha p), mul_left_comm b]
    by_cases hw' : w p = 0
    · simp [le_antisymm ((ha' p).trans_eq hw') (ha p)]
    exact mul_le_mul_of_nonneg_left (hv p hw') (ha p)
  obtain ⟨hr,hm⟩ := hsum w hw0 (fun _ => le_rfl)
  obtain ⟨hr',hm'⟩ := hsum k hk hw
  have eq (a : ι × ι' → ℝ) (f : ι × ι' → ℂ)
      (hs : Summable fun p => (a p : ℂ) * f p) :
      S a f = ∑' p, (a p : ℂ) * f p := by
    rw [hs.tsum_prod' (fun i => hs.prod_factor i), ← hs.tsum_comm]
  rw [eq w v hm, eq k v hm', eq w (fun p => (g p : ℂ)) (by simpa using Complex.summable_ofReal.mpr hr), eq k (fun p => (g p : ℂ)) (by simpa using Complex.summable_ofReal.mpr hr'),
    ← hm.tsum_sub hm']
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_sub,Complex.norm_real]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hb)
  rw [← hr.tsum_sub hr', ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (hm.sub hm').norm).trans ((hm.sub hm').norm.tsum_le_tsum ?_ ((hr.sub hr').mul_left b))
  intro p
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (hw p)), ← sub_mul,mul_left_comm b]
  by_cases hw' : w p = 0
  · simp [le_antisymm ((hw p).trans_eq hw') (hk p),hw']
  exact mul_le_mul_of_nonneg_left (hv p hw') (sub_nonneg.mpr (hw p))

private noncomputable abbrev gap (L : ℕ) (β : ℝ≥0) (f g : Mark) (A : Set Site) :=
  contactOperator L β (fun E => f E * contactOperator L β g E) A -
    markedBlock L β (fun _ E _ _ => f E) g A

private theorem norm_gap_le (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} (A : Shape) {f g : Mark} {b d : ℝ≥0}
    (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d)
    (hgc : IsCovariant θ g) (hgs : Auxiliary1208.sq L β g < ⊤) :
    ‖gap L β f g A.1‖ ≤ b * ‖gap L β (fun _ => 1) (absMark g) A.1‖ := by
  have ha : ∀ E : Shape, ‖absMark g E.1‖ ≤ d := fun E => by simpa [absMark] using hg E
  have hsa : Auxiliary1208.sq L β (absMark g) < ⊤ := by simpa [absMark, Auxiliary1208.sq, ← ofReal_norm] using hgs
  have hon : ∀ E : Shape, ‖(fun _ : Set Site => (1:ℂ)) E.1‖ ≤ ((1:ℝ≥0):ℝ) := by simp
  have hG := Auxiliary243.flowG_pos hL hβ
  rw [gap,gap,product_actual hL hβ hG A f g b d hf hg, block_actual hL hβ A hf hg hgc hgs,
    product_actual hL hβ hG A _ _ 1 d hon ha,block_actual hL hβ A hon ha (Auxiliary1208.absMark_cov hgc) hsa,
    ← sub_div, ← sub_div, norm_div, norm_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  simp only [one_mul]
  refine norm_gap (fun p => (pathWeight L β A.1 p.1 p.2).toReal) (fun p => closedW L β A.1 p.1 p.2)
    (fun p => f p.1 * g p.2) (fun p => ‖g p.2‖) b.coe_nonneg
    (fun p => by unfold closedW; positivity) (fun p => closed_le_path hL β _ _ _)
    (fun _ => norm_nonneg _) ?_ ?_
  · apply Complex.summable_ofReal.mp
    simpa only [Complex.ofReal_mul,absMark,one_mul] using path_summable hL hβ A.1 (fun _ => 1) (absMark g) 1 d hon ha
  · rintro ⟨E,C⟩ hp
    rcases E.eq_empty_or_nonempty with rfl | he
    · simp [pathWeight] at hp
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hf ⟨E,he⟩) (norm_nonneg _)
end Path

open Auxiliary1208
variable {L : ℕ} {β : ℝ≥0}
private theorem join_sq (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {r : ℝ} (_hr : 0 ≤ r) {F G H : Mark} {X : ℝ≥0∞}
    (hf : sq L β (fun A => F A - H A) ≤ ENNReal.ofReal (r^2) * X)
    (hg : sq L β (fun A => G A - H A) ≤ ENNReal.ofReal (r^2) * X) :
    sq L β (fun A => F A - G A) ≤ ENNReal.ofReal ((2*r)^2) * X := by
  have hh := Auxiliary265.nsq_add_le (L := L) hb (fun A => F A - H A) (fun A => -(G A - H A))
  simp only [show ∀ a b c : ℂ, (a-c) + -(b-c) = a-b by intros; ring] at hh
  change _ ≤ 2 * sq L β _ + 2 * sq L β (fun A => -(G A - H A)) at hh
  rw [sq_neg hb (fun A => G A - H A)] at hh
  exact hh.trans ((add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hg _)).trans_eq (by
    rw [mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]; ring))

private theorem gap_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {a : ℝ≥0∞} {r : ℝ} (_hr : 0 ≤ r) (hz : ∀ w ∈ clusterHilbert L β 0,
      sq L β (cut L β a (Path.gap L β (fun _ => 1) (cut L β a w))) ≤
        ENNReal.ofReal (r^2) * sq L β w)
    {θ : Freq} {v f : Mark} (hv : v ∈ clusterHilbert L β θ)
    {b d : ℝ≥0} (hf : ∀ A : Shape, ‖f A.1‖ ≤ b) (hg : ∀ A : Shape, ‖cut L β a v A.1‖ ≤ d) :
    sq L β (cut L β a (Path.gap L β f (cut L β a v))) ≤
      ENNReal.ofReal ((b * r)^2) * sq L β v := by
  have heq : sq L β (absMark v) = sq L β v := by simp [Auxiliary1208.sq, absMark, ← ofReal_norm]
  have h := hz (absMark v) ⟨absMark_cov hv.1,heq.trans_lt hv.2⟩
  rw [heq] at h
  rw [mul_pow,ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow b.coe_nonneg, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [sq_sum hb, sq_sum hb, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm, ← mul_pow]
  apply mul_le_mul_right; apply pow_le_pow_left'
  rw [show cut L β a (absMark v) = absMark (cut L β a v) by
    funext C; by_cases h : boundaryOverlapWeight L β C ≤ a <;> simp [cut,absMark,h]]
  by_cases ha : boundaryOverlapWeight L β A.val ≤ a
  · simp only [cut,ha,ite_true]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul b.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (Path.norm_gap_le hL hb A hf hg (cut_cov a hv.1)
      ((cut_le a v).trans_lt hv.2))
  · simp [cut,ha]

private theorem zero_gap (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {a : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (hw : F22.operatorProfileError L β 0 ≤ ENNReal.ofReal r)
    (hP : ∀ w ∈ clusterHilbert L β 0,
      sq L β (fun A => cut L β a (contactOperator L β (contactOperator L β (cut L β a w))) A -
        cut L β a (normalizedMark L β 0) A * clusterInner L β (cut L β a (normalizedMark L β 0)) w) ≤
      ENNReal.ofReal (r^2) * sq L β w) :
    ∀ w ∈ clusterHilbert L β 0, sq L β (cut L β a (Path.gap L β (fun _ => 1) (cut L β a w))) ≤
      ENNReal.ofReal ((2*r)^2) * sq L β w := by
  intro w h
  let Q := cut L β a
  let B := markedBlock L β (fun _ _ _ _ => 1) (Q w)
  let u := normalizedMark L β 0
  have he := Auxiliary2974.WideBallTraceWordExpansion.profile_square hL hb₀ hb 0 hr hw (Q w)
    ⟨cut_cov a h.1,(cut_le a w).trans_lt h.2⟩
  rw [← Auxiliary727.psi_eq,show F22.psiAtFrequency L β 0 = 1 by
    simp [F22.psiAtFrequency,torusFreqNorm,profilePsi], one_pow,Complex.ofReal_one] at he
  have eq : cut L β a (Path.gap L β (fun _ => 1) (Q w)) = fun A =>
      cut L β a (contactOperator L β (contactOperator L β (Q w))) A - Q B A := by
    funext A; simp only [Path.gap,Q,B,cut,one_mul]; split_ifs <;> simp
  rw [eq]
  refine join_sq hb hr (hP w h) (le_trans ?_ (he.trans (mul_le_mul_right (cut_le a w) _)))
  apply Auxiliary265.volumeBiased_mono'; intro A
  rw [← inner_cut hb a ((mark_fin hb 0).trans_lt ENNReal.one_lt_top) h.2]
  by_cases hA : boundaryOverlapWeight L β A ≤ a
  · simp only [B,Q,cut,hA, ite_true, one_mul, markProjection]
    rw [mul_comm (normalizedMark ..)]
  · simp [Q,cut,hA]

end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
