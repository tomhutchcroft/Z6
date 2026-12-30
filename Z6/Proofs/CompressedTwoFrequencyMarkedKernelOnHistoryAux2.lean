module
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
import Z6.Proofs.LargeContactLowFrequencyCap
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.AlternatingExposureBoundaryIdentity
public import Z6.Defs.Sec8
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
public import Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Assembly.EntryDeletionSpectrumBounds
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Proofs.EntryDyadicPositivePiecesAux6
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.EntryWalkHeatKernel
import all Z6.Proofs.EntryCoarseSquareStopCloses
import all Z6.Proofs.EntryCoarseBootstrapSetup
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import Z6.Assembly.StoppedHistoryComparisons
import all Z6.Evolution.StoppedHistoryComparisons
import Z6.Foundations.SmallFrequency
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Assembly.AttachmentNormalization
import all Z6.Proofs.WideBallOperatorProfile
import all Z6.Proofs.WideBallOperatorTail
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.StoppedCoarseOperatorProfile
import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.MixedContactTranslationKernelBound
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelOnHistoryAux

/-! # Contact contraction on a history: the compression step -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2699

open Auxiliary265
abbrev Site := Fin 6 → ℤ
abbrev Mark := Set Site → ℂ
abbrev Freq := UnitAddTorus (Fin 6)

variable {L : ℕ} {β : ℝ≥0} {θ : Freq} {f : Mark}

open Auxiliary257 in
private theorem schur (L : ℕ) (β : ℝ≥0) (f : Mark) : ‖∫ q, conj (f q.2.1) * f q.2.2 * ((1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)) : ℝ) : ℂ) ∂boundaryMeasure L β‖ₑ ≤
    ∫⁻ q, ‖f q.2.1‖ₑ ^ 2 * overlapFactor L β q ∂boundaryMeasure L β := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_; have hs := lintegral_swap L β (fun A => ‖f A‖ₑ ^ 2); rw [lintegral_boundaryMeasure, lintegral_boundaryMeasure] at hs ⊢
  rw [← ENNReal.mul_le_mul_iff_right (two_ne_zero) ENNReal.ofNat_ne_top (a := 2), two_mul (∑' q, cM L β q * (‖f q.2.1‖ₑ ^ 2 * overlapFactor L β q))]; conv_rhs => rhs; rw [← hs]
  rw [← tsum_add, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun q => ?_; have hc : ‖conj (f q.2.1)‖ₑ = ‖f q.2.1‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  rw [eNorm_mul, eNorm_mul, hc, ← ofReal_norm ((_ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (bw_nonneg L β _ _ _), ← mul_add, ← add_mul, mul_left_comm, ← mul_assoc 2]
  exact mul_le_mul_right (mul_le_mul_left (two_mul_le_sq_add _ _) _) _
/-- Schur's inequality for the difference between the product and the
alternating block, for arbitrary square-integrable covariant tests. -/
theorem boundary_form (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) :
    let bd := fun A => contactOperator L β (contactOperator L β f) A -
      markedBlock L β (fun _ _ _ _ => 1) f A
    Integrable (fun ω => let A := cluster ω 0; ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (f A) * bd A) (percolationMeasure L β) ∧
    ‖clusterInner L β f bd‖ₑ ≤ volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖f A‖ₑ ^ 2) := by
  intro bd; have hc := Auxiliary257.fFin_cov hf.1; have hfin : volumeBiased L β (fun A => (‖Auxiliary257.fFin f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by convert hf.2 using 1; exact Auxiliary257.volumeBiased_congr hβ fun A hA _ => by rw [Auxiliary257.fFin_of_finite hA]
  obtain ⟨-, -, -, hi, -, he⟩ := alternating_exposure_boundary_identity hL hβ θ _ hc hfin; beta_reduce at hi he; rw [Auxiliary257.block_eq L β θ _ hc, ← Auxiliary257.markedBlock_fFin L β _ f, ← Auxiliary257.contactOperator_fFin L β f] at hi he
  constructor
  · refine hi.congr (Filter.Eventually.of_forall fun ω => ?_); dsimp only [bd]; rw [mul_assoc]; exact Auxiliary257.enc_mul_eq fun h => by rw [Auxiliary257.fFin_of_finite h]
  have hg (A : Set Site) (x : Site) : ‖Auxiliary257.fFin f (x +ᵥ A)‖ₑ ^ 2 = ‖Auxiliary257.fFin f A‖ₑ ^ 2 := by rw [Auxiliary257.fFin_vadd hf.1, eNorm_mul, ← ofReal_norm (mFourier _ _), Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one, one_mul]
  have h := schur L β (Auxiliary257.fFin f); rw [← he, ← volumeBiased_boundaryOverlapWeight_mul hβ (fun A => ‖Auxiliary257.fFin f A‖ₑ ^ 2) hg] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (Auxiliary257.volumeBiased_congr hβ fun A hA _ => by rw [Auxiliary257.fFin_of_finite hA])); congr 1; unfold clusterInner volumeBiasedComplex
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_); exact Auxiliary257.enc_mul_eq fun h => by dsimp only; rw [Auxiliary257.fFin_of_finite h]
private theorem contact_mem (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) : contactOperator L β f ∈ clusterHilbert L β θ :=
  ⟨Auxiliary437.contact_covariant hL hβ f hf.1 hf.2, Auxiliary437.contact_fin hL hβ hf.1 hf.2⟩
private theorem contact_sq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) :
    nsq L β (contactOperator L β f) = ENNReal.ofReal (clusterInner L β f (contactOperator L β (contactOperator L β f))).re := by
  have ht := contact_mem hL hβ hf; rw [Auxiliary437.contact_symm hL hβ f _ hf.1 ht.1 hf.2 ht.2, Auxiliary504.self_inner hβ, Complex.ofReal_re]; exact (ENNReal.ofReal_toReal ht.2.ne).symm
theorem form_split (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) : let B := markedBlock L β (fun _ _ _ _ => 1) f; let TT := contactOperator L β (contactOperator L β f)
    clusterInner L β f TT = clusterInner L β f B + clusterInner L β f (fun A => TT A - B A) := by
  intro B TT; have ht := contact_mem hL hβ (contact_mem hL hβ hf); have hi := integrable_inner hβ (f := f) (g := TT) hf.2.ne ht.2.ne; have hd := (boundary_form hL hβ hf).1
  have hb : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * (conj (f (cluster ω 0)) * B (cluster ω 0))) (percolationMeasure L β) := by
    refine (hi.sub hd).congr (Filter.Eventually.of_forall fun ω => ?_); dsimp only [Pi.sub_apply, TT, B]; ring
  rw [← sub_eq_iff_eq_add', clusterInner, clusterInner, clusterInner, volumeBiasedComplex, volumeBiasedComplex, volumeBiasedComplex, ← sub_div, ← integral_sub hi hb]; congr 2; funext ω; ring
private theorem centered_block (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hc : clusterInner L β (fourierMark θ) f = 0) {τ : ℝ} (hτ : 0 ≤ τ) (hop : F22.clusterOperatorNorm L β θ
      (fun v => markedBlock L β (fun _ _ _ _ => 1) (v - markProjection L β θ v)) ≤ ENNReal.ofReal τ ∨ F22.operatorProfileError L β θ ≤ ENNReal.ofReal τ) :
    ‖clusterInner L β f (markedBlock L β (fun _ _ _ _ => 1) f)‖ₑ ≤ ENNReal.ofReal τ * nsq L β f := by
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal (show nsq L β f ≠ ⊤ from hf.2.ne), ← ENNReal.ofReal_mul hτ]; apply ENNReal.ofReal_le_ofReal; apply Auxiliary1020.inner_block_centered hβ hf.1 hf.2 hc hτ; intro g hgc hn hz
  have hg : g ∈ clusterHilbert L β θ := by
    refine ⟨hgc, lt_top_iff_ne_top.mpr fun h => ?_⟩; change nsq L β g ^ (1 / 2 : ℝ) ≤ 1 at hn; rw [show nsq L β g = ⊤ from h, ENNReal.top_rpow_of_pos (by norm_num)] at hn; exact ENNReal.one_ne_top (top_le_iff.mp hn)
  have he : markProjection L β θ g = 0 := by funext A; rw [markProjection, normalizedMark_eq, inner_const_mul_left, hz, mul_zero, zero_mul]; rfl
  rcases hop with hop|hop
  · unfold F22.clusterOperatorNorm at hop; simpa only [he, sub_zero] using iSup₂_le_iff.mp hop (⟨g, hg⟩ : clusterHilbert L β θ) hn
  unfold F22.operatorProfileError F22.clusterOperatorNorm at hop; simpa only [he, smul_zero, sub_zero] using iSup₂_le_iff.mp hop (⟨g, hg⟩ : clusterHilbert L β θ) hn
/-- The estimate needed for compression uses only the upper Rayleigh bound
on vectors orthogonal to the mark. -/
theorem block_of_bounds (hβ : (β : ℝ≥0∞) < criticalIntensity L) {τ : ℝ} (hτ : 0 ≤ τ) (hop : F22.clusterOperatorNorm L β θ (fun v => markedBlock L β (fun _ _ _ _ => 1) (v - markProjection L β θ v)) ≤ ENNReal.ofReal τ ∨
      F22.operatorProfileError L β θ ≤ ENNReal.ofReal τ) :
    ∀ g ∈ clusterHilbert L β θ, clusterInner L β (fourierMark θ) g = 0 → ENNReal.ofReal (clusterInner L β g (markedBlock L β (fun _ _ _ _ => 1) g)).re ≤ ENNReal.ofReal τ * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2) := by
  intro g hg hc; refine le_trans ?_ (centered_block hβ hg hc hτ hop); rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)
/-- On the orthogonal complement the only cost beyond the alternating
operator error is the weighted boundary form. -/
theorem centered (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hc : clusterInner L β (fourierMark θ) f = 0)
    {τ : ℝ} (hop : ∀ g ∈ clusterHilbert L β θ, clusterInner L β (fourierMark θ) g = 0 → ENNReal.ofReal (clusterInner L β g (markedBlock L β (fun _ _ _ _ => 1) g)).re ≤
        ENNReal.ofReal τ * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) :
    volumeBiased L β (fun A => ‖contactOperator L β f A‖ₑ ^ 2) ≤ ENNReal.ofReal τ * volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) + volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖f A‖ₑ ^ 2) := by
  change nsq L β (contactOperator L β f) ≤ _; rw [contact_sq hL hβ hf, form_split hL hβ hf]; rw [Complex.add_re]
  refine ENNReal.ofReal_add_le.trans (add_le_add (hop f hf hc) (le_trans ?_ (boundary_form hL hβ hf).2)); rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)
private theorem rows (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) : Auxiliary142.ContactRows L β f := by
  intro A; have h := Auxiliary93.contact_at hL hβ f (Auxiliary437.cov_finset hf.1) (Auxiliary93.energy_finite hβ f hf.2) A; exact ⟨h.1, h.2.1⟩
theorem sq_inner (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : Mark} (hf : nsq L β f ≠ ⊤) (hg : nsq L β g ≠ ⊤) : ‖clusterInner L β f g‖ₑ ^ 2 ≤ nsq L β f * nsq L β g := by
  have h := norm_inner_le hβ hf hg; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h; have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg, ← ENNReal.toReal_mul] at h'; exact (ENNReal.ofReal_le_ofReal h').trans ENNReal.ofReal_toReal_le
private theorem projection_data (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ) :
    ∃ b : ℂ, markProjection L β θ f = (fun A => b * fourierMark θ A) ∧ ‖b‖ₑ ^ 2 ≤ nsq L β f * ENNReal.ofReal (phi L β θ)⁻¹ := by
  refine ⟨_, Auxiliary437.proj_eq hφ f, ?_⟩; have h := sq_inner hβ (Auxiliary437.x_fin hβ θ).ne hf.2.ne; rw [(nsq_fourierMark hβ θ).1] at h; rw [div_eq_mul_inv, eNorm_mul, mul_pow, ← Complex.ofReal_inv,
    ← ofReal_norm (((phi L β θ)⁻¹ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_left h _).trans_eq ?_; rw [mul_comm _ (nsq L β f), mul_assoc, sq, ← mul_assoc (ENNReal.ofReal (phi L β θ)), ← ENNReal.ofReal_mul hφ.le, mul_inv_cancel₀ hφ.ne', ENNReal.ofReal_one, one_mul]
theorem perp_data (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ) : let p := fun A => f A - markProjection L β θ f A
    p ∈ clusterHilbert L β θ ∧ clusterInner L β (fourierMark θ) p = 0 ∧ nsq L β p ≤ 4 * nsq L β f := by
  intro p; have hp : nsq L β p < ⊤ := Auxiliary437.sub_fin hβ hf.2 (Auxiliary437.proj_fin hβ hφ f); refine ⟨⟨Auxiliary437.q_cov hφ hf.1, hp⟩, Auxiliary437.q_orth hβ hφ hf.2, ?_⟩; refine le_trans (b := nsq L β f) ?_ (le_mul_of_one_le_left' (by norm_num))
  apply (ENNReal.toReal_le_toReal hp.ne hf.2.ne).mp; exact (Real.sqrt_le_sqrt_iff ENNReal.toReal_nonneg).mp (Auxiliary437.q_le hβ hφ hf.2)
private theorem contact_decomp (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) {b : ℂ} (hb : markProjection L β θ f = (fun A => b * fourierMark θ A)) :
    let p := fun A => f A - markProjection L β θ f A; (fun A => contactOperator L β f A - markRayleigh L β θ * markProjection L β θ f A) = fun A => contactOperator L β p A + b * markResidual L β θ A := by
  intro p; have hx : fourierMark θ ∈ clusterHilbert L β θ := ⟨isCovariant_fourierMark _, (nsq_fourierMark_le_one hβ θ).trans_lt ENNReal.one_lt_top⟩; have hp : p = fun A => f A + -b * fourierMark θ A := by
    simp only [p, hb, neg_mul, sub_eq_add_neg]
  have ht : contactOperator L β p = fun A =>
      contactOperator L β f A + -b * contactOperator L β (fourierMark θ) A := by
    rw [hp]; exact Auxiliary142.contact_add_mul (rows hL hβ hf) (rows hL hβ hx) (-b)
  rw [ht, hb]; funext A; dsimp only [markResidual]; ring
private theorem good_weight {t : ℝ≥0∞} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : ∀ A, ¬ boundaryOverlapWeight L β A ≤ t → f A = 0) :
    volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖f A‖ₑ ^ 2) ≤ t * nsq L β f := by
  unfold nsq; rw [← volumeBiased_const_mul hβ]; apply volumeBiased_mono'; intro A; by_cases h : boundaryOverlapWeight L β A ≤ t
  · exact mul_le_mul_left h _
  · simp [hs A h]
private theorem perp_weight (hβ : (β : ℝ≥0∞) < criticalIntensity L) {b : ℂ} (hb : markProjection L β θ f = (fun A => b * fourierMark θ A)) {t : ℝ≥0∞} (hs : ∀ A, ¬ boundaryOverlapWeight L β A ≤ t → f A = 0) :
    volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖f A - markProjection L β θ f A‖ₑ ^ 2) ≤ 2 * (t * nsq L β f) + 2 * ‖b‖ₑ ^ 2 * volumeBiased L β (boundaryOverlapWeight L β) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_right (good_weight hβ hs) 2) le_rfl); rw [← volumeBiased_const_mul hβ, ← volumeBiased_const_mul hβ, ← volumeBiased_add' hβ]; apply volumeBiased_mono'; intro A
  have hx : ‖fourierMark θ A‖ₑ ≤ 1 := by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (norm_fourierMark_le θ A)
  have he : ‖f A - markProjection L β θ f A‖ₑ ≤ ‖f A‖ₑ + ‖b‖ₑ := by rw [hb]; refine eNorm_sub_le.trans (add_le_add le_rfl ?_); rw [eNorm_mul]; exact mul_le_of_le_one_right' hx
  have hsq : (‖f A‖ₑ + ‖b‖ₑ) ^ 2 ≤ 2 * (‖f A‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by rw [add_sq, mul_assoc, two_mul (‖f A‖ₑ ^ 2 + ‖b‖ₑ ^ 2)]; refine (add_le_add (add_le_add le_rfl (Auxiliary257.two_mul_le_sq_add _ _)) le_rfl).trans_eq ?_; ring
  refine (mul_le_mul_right ((pow_le_pow_left' he 2).trans hsq) _).trans_eq ?_; ring
/-- Quantitative compression at one frequency. The unnormalized projection
coefficient costs one inverse power of the Fourier profile φ. -/
private theorem compress (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ) {τ : ℝ} (hop : ∀ g ∈ clusterHilbert L β θ, clusterInner L β (fourierMark θ) g = 0 →
      ENNReal.ofReal (clusterInner L β g (markedBlock L β (fun _ _ _ _ => 1) g)).re ≤ ENNReal.ofReal τ * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2))
    {t : ℝ≥0∞} (hs : ∀ A, ¬ boundaryOverlapWeight L β A ≤ t → f A = 0) : nsq L β (fun A => contactOperator L β f A - markRayleigh L β θ * markProjection L β θ f A) ≤
      (8 * ENNReal.ofReal τ + 4 * t + 4 * ENNReal.ofReal (phi L β θ)⁻¹ * volumeBiased L β (boundaryOverlapWeight L β) + 2 * ENNReal.ofReal (phi L β θ)⁻¹ * markVariance L β θ) * nsq L β f := by
  obtain ⟨b, hb, hbn⟩ := projection_data hβ hf hφ; obtain ⟨hp, hpc, hpn⟩ := perp_data hβ hf hφ; have hc := centered hL hβ hp hpc hop
  have hw := perp_weight hβ hb hs; rw [contact_decomp hL hβ hf hb]; refine (nsq_add_le hβ _ _).trans ?_; rw [nsq_const_mul hβ b]; have hr : nsq L β (markResidual L β θ) = markVariance L β θ := rfl; rw [hr]
  refine (add_le_add (mul_le_mul_right (hc.trans (add_le_add (mul_le_mul_right hpn _) hw)) 2) (mul_le_mul_right (mul_le_mul_left hbn _) 2)).trans ?_; refine (add_le_add (mul_le_mul_right (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_left (mul_le_mul_right hbn 2) _))) 2) le_rfl).trans_eq ?_
  ring

private theorem rates {d A B D E φ : ℝ} {mass var : ℝ≥0∞} (hd : 0 < d) (hd₁ : d ≤ 1) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hE : 0 < E) (hp : φ⁻¹ ≤ 2 * A * d ^ (-(5 / 64 : ℝ))) (hm : mass ≤ ENNReal.ofReal (B * d ^ (3 / 5 : ℝ)))
    (hv : var ≤ ENNReal.ofReal (E * d)) : let C := 8 * D + 4 + 8 * A * B + 4 * A * E; 8 * ENNReal.ofReal (D * d ^ (1 / 288 : ℝ)) + 4 * ENNReal.ofReal (d ^ (1 / 100 : ℝ)) + 4 * ENNReal.ofReal φ⁻¹ * mass + 2 * ENNReal.ofReal φ⁻¹ * var ≤
      ENNReal.ofReal (C ^ 2 * d ^ (1 / 288 : ℝ)) := by
  intro C; have hp' := ENNReal.ofReal_le_ofReal hp; have hc : 1 ≤ C := by dsimp [C]; linarith only [hD, hA, mul_pos hA hB, mul_pos hA hE]
  have hx : 4 * ENNReal.ofReal φ⁻¹ * mass ≤ ENNReal.ofReal (8 * A * B * d ^ (1 / 288 : ℝ)) := by
    refine (mul_le_mul' (mul_le_mul_right hp' 4) hm).trans ?_; rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]; apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (1 / 288 : ℝ) ≤ -(5 / 64) + 3 / 5)) (by positivity))
    rw [Real.rpow_add hd]; exact le_of_eq (by ring)
  have hy : 2 * ENNReal.ofReal φ⁻¹ * var ≤ ENNReal.ofReal (4 * A * E * d ^ (1 / 288 : ℝ)) := by
    refine (mul_le_mul' (mul_le_mul_right hp' 2) hv).trans ?_; rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]; apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (1 / 288 : ℝ) ≤ -(5 / 64) + 1)) (by positivity))
    rw [Real.rpow_add hd, Real.rpow_one]; exact le_of_eq (by ring)
  have hz := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (show (1 / 288 : ℝ) ≤ 1 / 100 by norm_num)); refine (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right hz 4)) hx) hy).trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : (2 : ℕ) ≠ 0)) (by positivity))
  dsimp only [C]; exact le_of_eq (by ring)

/-- The compression step at one intensity: the first conjunct of the contraction. -/
theorem contraction_first {A B D E d : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hE : 0 < E)
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hv : ∀ θ, markVariance L β θ ≤ ENNReal.ofReal (E * d))
    (hm : volumeBiased L β (boundaryOverlapWeight L β) ≤ ENNReal.ofReal (B * d ^ (3 / 5 : ℝ)))
    (hs : ∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
      (phi L β θ)⁻¹ ≤ 2 * A * d ^ (-(5 / 64 : ℝ)))
    (hop : ∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
      ∀ g ∈ clusterHilbert L β θ, clusterInner L β (fourierMark θ) g = 0 →
        ENNReal.ofReal (clusterInner L β g (markedBlock L β (fun _ _ _ _ => 1) g)).re ≤
          ENNReal.ofReal (D * d ^ (1 / 288 : ℝ)) * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) :
    ∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
      ∀ v ∈ clusterHilbert L β θ,
        volumeBiased L β (fun K => ‖contactOperator L β
            (fun K => if boundaryOverlapWeight L β K ≤ ENNReal.ofReal (d ^ (1 / 100 : ℝ)) then v K else 0) K -
          markRayleigh L β θ * markProjection L β θ
            (fun K => if boundaryOverlapWeight L β K ≤ ENNReal.ofReal (d ^ (1 / 100 : ℝ)) then v K else 0) K‖ₑ ^ 2) ≤
          ENNReal.ofReal ((8 * D + 4 + 8 * A * B + 4 * A * E) ^ 2 * d ^ (1 / 288 : ℝ)) *
            volumeBiased L β (fun K => ‖v K‖ₑ ^ 2) := by
  intro θ hh v hmem
  have hφ : 0 < phi L β θ := (phi_bounds hL hβ θ).2.2.1.trans_le (phi_bounds hL hβ θ).2.2.2
  let Q : Mark := fun K => if boundaryOverlapWeight L β K ≤ ENNReal.ofReal (d ^ (1 / 100 : ℝ)) then v K else 0
  have hq : nsq L β Q ≤ nsq L β v := by
    apply volumeBiased_mono'; intro K
    by_cases h : boundaryOverlapWeight L β K ≤ ENNReal.ofReal (d ^ (1 / 100 : ℝ))
    · rw [show Q K = v K by simp only [Q, h, ↓reduceIte]]
    · rw [show Q K = 0 by simp only [Q, h, ↓reduceIte]]; simp
  have hcov : Q ∈ clusterHilbert L β θ := by
    refine ⟨?_, hq.trans_lt hmem.2⟩; intro K hK x
    have hg : boundaryOverlapWeight L β (x +ᵥ K) ≤ ENNReal.ofReal (d ^ (1 / 100 : ℝ)) ↔
        boundaryOverlapWeight L β K ≤ ENNReal.ofReal (d ^ (1 / 100 : ℝ)) := by
      simp only [boundaryOverlapWeight, translationClass_vadd]
    simp only [Q, hg, hmem.1 K hK x]; split <;> simp
  have hsupport : ∀ K, ¬ boundaryOverlapWeight L β K ≤ ENNReal.ofReal (d ^ (1 / 100 : ℝ)) → Q K = 0 :=
    fun K h => ite_eq_right h
  have hpi := hs θ hh
  exact (compress hL hβ hcov hφ (hop θ hh) hsupport).trans
    (mul_le_mul' (rates hd hd₁ hA hB hD hE hpi hm (hv θ)) hq)

end Auxiliary2699

end Z6
