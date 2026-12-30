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
/-! The wide-ball operator input (eq:wide-operator) bounds the alternating block on vectors orthogonal
to the mark; the positive two-contact kernel input (cyc:kernel-bound) supplies the mean boundary
weight and the boundary mass bound. The alternating exposure identity and Schur's inequality give
the boundary form on all square-integrable covariant tests, and a reciprocal-Fourier lower bound
propagated from the stopped variance controls the projection coefficient. -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary2669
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
/-- The two boundary assertions for supported vectors hold at all frequencies
without any entry or profile hypothesis. -/
theorem good_boundary (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) {t : ℝ≥0∞} (hs : ∀ A, ¬ boundaryOverlapWeight L β A ≤ t → f A = 0) :
    let bd := fun A => contactOperator L β (contactOperator L β f) A -
      markedBlock L β (fun _ _ _ _ => 1) f A
    Integrable (fun ω => let A := cluster ω 0; ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (f A) * bd A) (percolationMeasure L β) ∧ ‖clusterInner L β f bd‖ₑ ≤ t * volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) := by
  obtain ⟨hi, hb⟩ := boundary_form hL hβ hf; exact ⟨hi, hb.trans (good_weight hβ hs)⟩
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
private theorem rates {d A B D φ : ℝ} {mass var : ℝ≥0∞} (hd : 0 < d) (hd₁ : d ≤ 1) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hp : φ⁻¹ ≤ 2 * A * d ^ (-(5 / 64 : ℝ))) (hm : mass ≤ ENNReal.ofReal (B * d ^ (3 / 5 : ℝ)))
    (hv : var ≤ ENNReal.ofReal d) : let C := 8 * D + 4 + 8 * A * B + 4 * A; 8 * ENNReal.ofReal (D * d ^ (1 / 288 : ℝ)) + 4 * ENNReal.ofReal (d ^ (1 / 100 : ℝ)) + 4 * ENNReal.ofReal φ⁻¹ * mass + 2 * ENNReal.ofReal φ⁻¹ * var ≤
      ENNReal.ofReal (C ^ 2 * d ^ (1 / 288 : ℝ)) := by
  intro C; have hp' := ENNReal.ofReal_le_ofReal hp; have hc : 1 ≤ C := by dsimp [C]; linarith only [hD, hA, mul_pos hA hB]
  have hx : 4 * ENNReal.ofReal φ⁻¹ * mass ≤ ENNReal.ofReal (8 * A * B * d ^ (1 / 288 : ℝ)) := by
    refine (mul_le_mul' (mul_le_mul_right hp' 4) hm).trans ?_; rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]; apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (1 / 288 : ℝ) ≤ -(5 / 64) + 3 / 5)) (by positivity))
    rw [Real.rpow_add hd]; exact le_of_eq (by ring)
  have hy : 2 * ENNReal.ofReal φ⁻¹ * var ≤ ENNReal.ofReal (4 * A * d ^ (1 / 288 : ℝ)) := by
    refine (mul_le_mul' (mul_le_mul_right hp' 2) hv).trans ?_; rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]; apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (1 / 288 : ℝ) ≤ -(5 / 64) + 1)) (by positivity))
    rw [Real.rpow_add hd, Real.rpow_one]; exact le_of_eq (by ring)
  have hz := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (show (1 / 288 : ℝ) ≤ 1 / 100 by norm_num)); refine (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right hz 4)) hx) hy).trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : (2 : ℕ) ≠ 0)) (by positivity))
  dsimp only [C]; exact le_of_eq (by ring)
/-- The fixed-intensity step of the good-shape argument, with uniform constants
from the scalar lower bound, boundary mass and wide-ball operator estimate. -/
theorem at_intensity {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β) (hd₁ : flowLambda L β ≤ 1)
    (hv : ∀ θ, markVariance L β θ ≤ ENNReal.ofReal (flowLambda L β)) (hm : volumeBiased L β (boundaryOverlapWeight L β) ≤ ENNReal.ofReal (B * flowLambda L β ^ (3 / 5 : ℝ)))
    (hs : ∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * flowLambda L β ^ (-(1 / 128 : ℝ)) → (phi L β θ)⁻¹ ≤ 2 * A * flowLambda L β ^ (-(5 / 64 : ℝ)))
    (hop : ∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * flowLambda L β ^ (-(1 / 128 : ℝ)) → ∀ g ∈ clusterHilbert L β θ, clusterInner L β (fourierMark θ) g = 0 →
      ENNReal.ofReal (clusterInner L β g (markedBlock L β (fun _ _ _ _ => 1) g)).re ≤ ENNReal.ofReal (D * flowLambda L β ^ (1 / 288 : ℝ)) * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)) : let C₀ := 8 * D + 4 + 8 * A * B + 4 * A
        let lam := flowLambda L β; let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2); let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0; let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * lam ^ (-1 / 128 : ℝ); let T := contactOperator L β; let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ, sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤ ENNReal.ofReal (C₀ ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ, (∀ A, ¬ good A → v A = 0) → let perp := fun A => v A - markProjection L β θ v A; let bd := fun A => T (T v) A - markedBlock L β (fun _ _ _ _ => 1) v A
          Integrable (fun ω => let A := cluster ω 0; ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (v A) * bd A) (percolationMeasure L β) ∧ ‖clusterInner L β v bd‖ₑ ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ)) * sq v ∧
          sq (T perp) ≤ ENNReal.ofReal (C₀ * lam ^ (1 / 288 : ℝ)) * sq perp + volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖perp A‖ₑ ^ 2) := by
  intro C₀ lam sq good Q near T r; have hφ (θ : Freq) : 0 < phi L β θ := (phi_bounds hL hβ θ).2.2.1.trans_le (phi_bounds hL hβ θ).2.2.2
  have hnear (θ : Freq) (hk : near θ) : torusFreqNorm θ * corrLength L β ≤ 2 * flowLambda L β ^ (-(1 / 128 : ℝ)) := by norm_num [near, lam] at hk ⊢; exact hk
  constructor
  · intro θ hk v hmem; have hq : nsq L β (Q v) ≤ nsq L β v := by
      apply volumeBiased_mono'; intro K; by_cases h : good K <;> simp [Q, h]
    have hcov : Q v ∈ clusterHilbert L β θ := by
      refine ⟨?_, hq.trans_lt hmem.2⟩; intro K hK x; have hg : good (x +ᵥ K) ↔ good K := by simp only [good, boundaryOverlapWeight, translationClass_vadd]
      simp only [Q, hg, hmem.1 K hK x]; split <;> simp
    have hsupport : ∀ K, ¬ good K → Q v K = 0 := fun K h => ite_eq_right h; have hh := hnear θ hk; have hpi := hs θ hh
    exact (compress hL hβ hcov (hφ θ) (hop θ hh) hsupport).trans (mul_le_mul' (rates hd hd₁ hA hB hD hpi hm (hv θ)) hq)
  · intro θ hk v hmem hgood perp bd; obtain ⟨hi, hb⟩ := good_boundary hL hβ hmem hgood; refine ⟨hi, hb, ?_⟩; obtain ⟨hp, hc, -⟩ := perp_data hβ hmem (hφ θ)
    have hDC : D ≤ C₀ := by dsimp [C₀]; linarith only [hA, hD, mul_pos hA hB]
    exact (centered hL hβ hp hc (hop θ (hnear θ hk))).trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDC (by positivity))) _) le_rfl)
/-! ### A lower bound for the scalar transform from the stopped variance alone -/
private theorem weighted_mark (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) : volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) *
      ‖fourierMark θ A‖ₑ ^ 2) ≤ ENNReal.ofReal (5 / 4) * ENNReal.ofReal (phi L β θ) + eta1 L β := by
  rw [← (nsq_fourierMark hβ θ).1, nsq, eta1, (attachment_normalization hL hβ).2.2.2.1, ← volumeBiased_const_mul hβ, ← volumeBiased_add' hβ]
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]; refine ENNReal.div_le_div_right (tsum_le_tsum fun A => mul_le_mul_right ?_ _) _; rw [finLift_coe, finLift_coe]; let x := ‖fourierMark θ A‖; let d := attachRate L β 1 A
  have hd : 0 ≤ d := by simpa only [finLift_coe] using (Auxiliary45.finLift_attachRate_one_bounds hL hβ (Auxiliary243.flowG_pos hL hβ) A).1
  have hx : x ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_fourierMark_le _ _); have h : d * x ^ 2 ≤ 5 / 4 * x ^ 2 + (d - 1) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (d - 1)), mul_nonneg (sq_nonneg (d - 3 / 2)) (sq_nonneg x), sq_nonneg x]
  have he := ENNReal.ofReal_le_ofReal h; rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hd, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at he
  exact mul_le_mul_right he _
private theorem pair_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hc : ∀ (z : Site) (A : Set Site), f ((· + z) '' A) = mFourier z θ * f A) (hf : nsq L β f < ⊤) :
    ‖clusterInner L β f (contactOperator L β f)‖ₑ ≤ 2 * volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) * ‖f A‖ₑ ^ 2) := by
  let F (A : Set Site) := ‖f A‖ₑ ^ 2; let D := flowG L β * chiReal L β ^ 2; have hD : 0 < D := mul_pos (Auxiliary243.flowG_pos hL hβ) (sq_pos_of_pos (chiReal_pos (by simpa using hβ)))
  obtain ⟨-, -, -, -, h₁, h₂⟩ := attachment_normalization hL hβ; have hF (z : Site) (A : Set Site) : F ((· + z) '' A) = F A := by
    simp only [F, hc, eNorm_mul, ← ofReal_norm (mFourier z θ), Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one, one_mul]
  rw [clusterInner, (contactOperator_self_adjoint hL hβ θ f f hc hc hf hf).2]; change ‖(D : ℂ)⁻¹ * rootBracketComplex L β (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, Auxiliary45.pairTerm L f f A B)‖ₑ ≤ _
  rw [Auxiliary45.rootBracketComplex_pairTerm_eq_row hβ, eNorm_mul, ← ofReal_norm ((D : ℂ)⁻¹), norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le, ENNReal.ofReal_inv_of_pos hD,
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hD) ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_; have h := Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun A B => F A + F B); simp only [mul_add] at h
  rw [Auxiliary45.rootBracket_pair_add hβ (fun A B => ((A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B) * F A) (fun A B => ((A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B) * F B),
    h₁ F, h₂ F hF, ← mul_add, ← two_mul] at h
  refine le_trans ?_ h.le; refine lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun B => ?_)
  rw [eNorm_mul, ← ofReal_norm ((_ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_add, mul_assoc]; exact mul_le_mul' ENNReal.ofReal_toReal_le (Auxiliary45.pairKernel_norm_le_sq _ _ _ _ _)
private theorem lower_slope (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) {d : ℝ} (hd : 0 < d) (hη : eta1 L β ≤ ENNReal.ofReal (2 * d)) :
    -(7 / 2) * (phi L β θ + 2 * d) ≤ ((markRayleigh L β θ).re - 1) * phi L β θ := by
  have hc (z : Site) (A : Set Site) : fourierMark θ ((· + z) '' A) = mFourier z θ * fourierMark θ A := by
    let e := (Equiv.addRight z).image A; rw [fourierMark, show ((· + z) '' A) = (Equiv.addRight z) '' A from rfl, (Equiv.addRight z).injective.encard_image, ← e.tsum_eq]
    change _ * (∑' x : A, mFourier (x.1 + z) θ) = _; simp only [fourierMark, mFourier_add]; rw [tsum_mul_right]; ring
  have hp := (phi_bounds hL hβ θ).2.2.1.trans_le (phi_bounds hL hβ θ).2.2.2; have hb := (pair_bound hL hβ hc ((nsq_fourierMark_le_one hβ θ).trans_lt
    ENNReal.one_lt_top)).trans (mul_le_mul_right ((weighted_mark hL hβ θ).trans (add_le_add le_rfl hη)) _)
  rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  have hr : ‖markRayleigh L β θ‖ * phi L β θ ≤ 2 * (5 / 4 * phi L β θ + 2 * d) := by rw [markRayleigh, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_mul_cancel₀ _ hp.ne']; exact hb
  linarith only [hr, hd, mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (Complex.abs_re_le_norm (markRayleigh L β θ))) hp.le]
private theorem propagate_lower (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (θ : Freq) {d : ℝ} (hd : 0 < d) (hη : ∀ b ∈ Set.Icc s t, eta1 L b ≤ ENNReal.ofReal (2 * d)) :
    Real.exp ((7 / 2) * (flowTime L s - flowTime L t)) * (phi L s θ + 2 * d) ≤ phi L t θ + 2 * d := by
  let p (x : ℝ) := phi L x.toNNReal θ; let w (x : ℝ) := Real.exp ((7 / 2) * (flowTime L x - flowTime L t)); let F (x : ℝ) := w x * (p x + 2 * d)
  have hder (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) t) : DifferentiableAt ℝ F x ∧ 0 ≤ deriv F x := by
    have hx₀ := (NNReal.coe_pos.mpr hs).trans_le hx.1; have hxc : ENNReal.ofReal x < criticalIntensity L := (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using ht)
    have hx' : x.toNNReal ∈ Set.Icc s t := ⟨by simpa using Real.toNNReal_le_toNNReal hx.1, by simpa using Real.toNNReal_le_toNNReal hx.2⟩
    have hg := Auxiliary243.flowG_pos hL (β := x.toNNReal) hxc; rw [Real.coe_toNNReal _ hx₀.le] at hg; have htime : 0 < deriv (flowTime L) x := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_flowTime hx₀.le hxc]; exact mul_pos hg (chiReal_pos hxc)
    have htime' := (differentiableAt_of_deriv_ne_zero htime.ne').hasDerivAt; obtain ⟨hp, he⟩ := phi_time_derivative_rayleigh hL (β := x.toNNReal) hxc θ; unfold timeDeriv at he; rw [Real.coe_toNNReal _ hx₀.le] at hp he
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_of_mem_nhds (Ici_mem_nhds hx₀)] at he; have hle : -(7 / 2) * (p x + 2 * d) * deriv (flowTime L) x ≤ deriv p x :=
      (le_div_iff₀ htime).mp ((lower_slope hL (β := x.toNNReal) hxc θ hd (hη _ hx')).trans_eq he.symm)
    have hD : HasDerivAt F (w x * (7 / 2 * deriv (flowTime L) x) * (p x + 2 * d) + w x * deriv p x) x :=
      ((htime'.sub_const (flowTime L t)).const_mul (7 / 2)).exp.mul ((hp.differentiableAt (Ici_mem_nhds hx₀)).hasDerivAt.add_const (2 * d))
    refine ⟨hD.differentiableAt, le_trans ?_ hD.deriv.ge⟩; linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ w x from (Real.exp_pos _).le)]
  have hm : MonotoneOn F (Set.Icc (s : ℝ) t) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hder x hx).1.continuousAt.continuousWithinAt) (fun x hx => (hder x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hder x (interior_subset hx)).2)
  have hst' : (s : ℝ) ≤ t := hst; simpa only [F, w, p, Real.toNNReal_coe, sub_self, mul_zero, Real.exp_zero, one_mul] using hm (Set.left_mem_Icc.mpr hst') (Set.right_mem_Icc.mpr hst') hst'
private theorem start_window {s t : ℝ≥0} (hξ : 0 < xiSqReal L t) {d : ℝ} (hd : 0 < d) (hk : torusFreqNorm θ * corrLength L t ≤ 2 * d ^ (-(1 / 128 : ℝ))) (he : flowTime L s = flowTime L t - 1 / 64 * Real.log (1 / d))
    (hr : |xiSqReal L s / (xiSqReal L t * Real.exp (-(flowTime L t - flowTime L s))) - 1| ≤ 1) : torusFreqNorm θ ^ 2 * xiSqReal L s ≤ 8 := by
  have hw : Real.exp (-(flowTime L t - flowTime L s)) = d ^ (1 / 64 : ℝ) := by rw [he, Real.rpow_def_of_pos hd, one_div d, Real.log_inv]; congr 1; ring
  have hh := (abs_le.mp hr).2; rw [hw, sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ (by positivity)] at hh; have hk' : torusFreqNorm θ ^ 2 * xiSqReal L t ≤ 4 * d ^ (-(1 / 64 : ℝ)) := by
    have h := pow_le_pow_left₀ (by unfold torusFreqNorm corrLength; positivity) hk 2; rw [mul_pow, corrLength_sq, mul_pow, ← Real.rpow_mul_natCast hd.le] at h; norm_num at h; exact h
  have hsmall : torusFreqNorm θ ^ 2 * xiSqReal L s ≤ 8 := by
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_; rw [show ∀ a b c : ℝ, a * (2 * (b * c)) = 2 * (a * b) * c from fun _ _ _ => by ring]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by norm_num)) (by positivity)).trans_eq ?_; rw [mul_assoc, mul_assoc, ← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero]; norm_num
  exact hsmall
private theorem xi_mono (hL : 1 ≤ L) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hu : ∀ b ∈ Set.Icc s t, uRate L b ≠ 0 ∧ |uRate L b| ≤ 1) : xiSqReal L s ≤ xiSqReal L t := by
  have ht' := Auxiliary269.time_mono hst (susceptibility_lt_top ht).ne; have hr (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) t) : uRate L x ≠ 0 ∧ |uRate L x| ≤ 1 := by
    have h := hu x.toNNReal ⟨by simpa using Real.toNNReal_le_toNNReal hx.1, by simpa using Real.toNNReal_le_toNNReal hx.2⟩
    rwa [Real.coe_toNNReal _ (s.coe_nonneg.trans hx.1)] at h
  have hlog : |Real.log (flowS L s) - Real.log (flowS L t)| ≤ 1 * (flowTime L t - flowTime L s) := history_log_secant hst hs ht' (f := fun x => Real.log (flowS L x)) (r := uRate L)
      (fun x hx he => (hr x hx).1 (by rw [uRate, timeDeriv, he, div_zero])) (fun x hx => history_hasDerivAt (lt_of_lt_of_le hs hx.1) (hr x hx).1) (fun x hx => (hr x hx).2)
  have hs' : ENNReal.ofReal (s : ℝ) < criticalIntensity L := by simpa using (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have ht'' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := (by simpa using ht); have hh (x : ℝ) (hx : 0 < x) (hc : ENNReal.ofReal x < criticalIntensity L) :
      Real.log (flowS L x) + flowTime L x = Real.log (xiSqReal L x) ∧ 0 < xiSqReal L x := by
    have h := flowS_pos hL hx hc; have hχ := chiReal_pos hc; have he : flowS L x * chiReal L x = xiSqReal L x := div_mul_cancel₀ _ hχ.ne'; rw [flowTime, ← Real.log_mul h.ne' hχ.ne', he]; exact ⟨rfl, he ▸ mul_pos h hχ⟩
  obtain ⟨e₁, hx⟩ := hh s hs hs'; obtain ⟨e₂, hy⟩ := hh t (hs.trans_le hst) ht''; exact (Real.log_le_log_iff hx hy).mp (by linarith only [e₁, e₂, (abs_le.mp hlog).2])
private theorem small_power {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (htiny : d ^ (1 / 1152 : ℝ) ≤ 1 / 48) : (2*d) ^ (1 / 16 : ℝ) + 2*d ≤ d ^ (7 / 128 : ℝ) / 3 ∧ d ^ (1 / 16 : ℝ) ≤ 1 / 3 := by
  have h : d ^ (1 / 16 : ℝ) ≤ d ^ (7 / 128 : ℝ) * (1 / 48) := by
    nth_rw 1 [show (1 / 16 : ℝ) = 7 / 128 + 1 / 128 by norm_num, Real.rpow_add hd]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)).trans htiny) (by positivity)
  have h₂ := Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 16 : ℝ) ≤ 1)
  rw [Real.mul_rpow (by norm_num) hd.le]; constructor
  · linarith only [h, mul_le_mul_of_nonneg_right h₂ (Real.rpow_pos_of_pos hd (1 / 16)).le, Real.self_le_rpow_of_le_one hd.le hd₁ (by norm_num : (1 / 16 : ℝ) ≤ 1), hd]
  · exact (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)).trans (htiny.trans (by norm_num))
/-- The lower bound persists back to entry for a frequency in the terminal ball. -/
theorem history_phi (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) : ∀ᶠ L in atTop, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * flowLambda L β ^ (-(1 / 128 : ℝ)) →
        ∀ b : ℝ≥0, b ≤ β → entryS0 L ≤ flowTime L b → flowLambda L b ^ (1 / 16 : ℝ) ≤ phi L b θ := by
  obtain ⟨_, -, _, -, W, -, _, -, L₁, hw⟩ := stopped_scale_window (1 / 64) 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₁; obtain ⟨η, hη, hsmall⟩ := Auxiliary435.thresholds W 1
  obtain ⟨n, hn₁, hn⟩ := exists_entryJ_small c₀ (η / 2) (by positivity); filter_upwards [eventually_ge_atTop n, eventually_ge_atTop L₁] with L hl hl₁; intro T H β hβ hs hT k hk b hb hbe; have hL := hn₁.trans hl
  obtain ⟨-, hwin, hall⟩ := hw L hl₁ T H; have hr (x : ℝ≥0) (hx : x ≤ β) (he : entryS0 L ≤ flowTime L x) : 0 < x ∧ uRate L x ≠ 0 ∧ |uRate L x| ≤ 1 ∧ flowLambda L x ^ (1 / 16 : ℝ) ≤ 1 / 3 := by
    have hxc := (ENNReal.coe_le_coe.mpr hx).trans_lt hβ; have hxT := (Auxiliary269.time_mono hx (susceptibility_lt_top hβ).ne).trans hT; have hδ := H.1.2.1; have hu := (hwin x hxc he hxT).1
    obtain ⟨hp, hle⟩ := Auxiliary269.lambda_le_of_stopped hL H hxc he hxT; have hd := (Auxiliary269.stopped_facts hL hxc hp).2.1; obtain ⟨h₁, -, h₂, -⟩ := hsmall _ hd (hle.trans_lt ((hn L hl).trans_lt (half_lt_self hη)))
    refine ⟨by exact_mod_cast (show (0 : ℝ) < x by linarith only [hp]), ?_, ?_, (small_power hd h₁.le h₂).2⟩
    · intro hz; rw [hz, zero_div, zero_add, abs_of_pos (by norm_num)] at hu; linarith
    · have ha : |uRate L x / flowLambda L x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [hδ, (abs_le.mp hu).1, (abs_le.mp hu).2]
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul] at ha; exact ha.trans h₁.le
  let d := flowLambda L β; obtain ⟨hp, hle⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ hs hT; have hd : 0 < d := (Auxiliary269.stopped_facts hL hβ hp).2.1
  obtain ⟨h₁, hlog, h₂, -⟩ := hsmall _ hd (hle.trans_lt ((hn L hl).trans_lt (half_lt_self hη))); obtain ⟨-, -, -, hcomp, s, hsβ, hsl, he⟩ := hwin β hβ hs hT
  have hsc := (ENNReal.coe_le_coe.mpr hsβ).trans_lt hβ; have hsp := (Auxiliary1098.positive hL hsc hsl).1; have hξ := (Auxiliary1098.positive hL hβ (hsl.trans (Auxiliary269.time_mono hsβ (susceptibility_lt_top hβ).ne))).2.2.2
  have hstart := start_window hξ hd hk he ((hcomp s hsβ (by linarith only [he])).2.2.1.trans (hlog.trans (by norm_num))); have hbc := (ENNReal.coe_le_coe.mpr hb).trans_lt hβ; rcases le_total b s with hbs | hsb
  · have hxi := xi_mono hL (hr b hb hbe).1 hbs hsc fun x hx => by
      have hxc := (ENNReal.coe_le_coe.mpr hx.2).trans_lt hsc; have h := (hr x (hx.2.trans hsβ) (hbe.trans (Auxiliary269.time_mono hx.1 (susceptibility_lt_top hxc).ne))).2; exact ⟨h.1, h.2.1⟩
    refine (hr b hb hbe).2.2.2.trans ?_; linarith only [one_sub_phi_le hL hbc k, hstart, mul_le_mul_of_nonneg_left hxi (sq_nonneg (torusFreqNorm k))]
  have hw' (x : ℝ≥0) (hx : x ∈ Set.Icc s b) : flowLambda L x ≤ 2 * d ∧ eta1 L x ≤ ENNReal.ofReal (2 * d) := by
    have hxβ := hx.2.trans hb; have hxc := (ENNReal.coe_le_coe.mpr hxβ).trans_lt hβ; have hxs := Auxiliary269.time_mono hx.1 (susceptibility_lt_top hxc).ne; have hxt := (Auxiliary269.time_mono hxβ (susceptibility_lt_top hβ).ne).trans hT
    have hv := (H.1.2.2.2 x x.coe_nonneg (by simpa using hxc) (hsl.trans hxs) hxt).2.2.2.1; rw [Real.toNNReal_coe] at hv; have h := (hcomp x hxβ (by linarith only [he, hxs])).1
    exact ⟨h, (le_self_add.trans (le_self_add.trans hv)).trans (ENNReal.ofReal_le_ofReal h)⟩
  have hlo := propagate_lower hL hsp hsb hbc k hd (fun x hx => (hw' x hx).2); have hexp : d ^ (7 / 128 : ℝ) ≤ Real.exp (7 / 2 * (flowTime L s - flowTime L b)) := by
    rw [Real.rpow_def_of_pos hd, Real.exp_le_exp]; rw [one_div (flowLambda L _), Real.log_inv] at he; unfold d; linarith only [he, Auxiliary269.time_mono hb (susceptibility_lt_top hβ).ne]
  have hφ : 1 / 3 ≤ phi L s k := (by linarith only [hstart, one_sub_phi_le hL hsc k]); refine (Real.rpow_le_rpow (flowLambda_pos hL (hr b hb hbe).1 (by simpa using hbc)).le
    (hw' b ⟨hsb, le_rfl⟩).1 (by norm_num : (0 : ℝ) ≤ 1 / 16)).trans ?_
  linarith only [hlo, (small_power hd h₁.le h₂).1, hexp, mul_le_mul_of_nonneg_left (show 1 / 3 ≤ phi L s k + 2*d by linarith only [hφ, hd]) (Real.exp_pos (7 / 2 * (flowTime L s - flowTime L b))).le]
/-- The cycle profiles at a larger moment order contain those at order zero. -/
theorem cycle_zero {Klook C Cmark : ℝ} {Cform : ℕ → ℝ} {m : ℕ}
    (h : EntryCycleProfiles Klook m C Cmark Cform L) : EntryCycleProfiles Klook 0 C Cmark Cform L := by
  intro b hb h₁ h₂
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := h b hb h₁ h₂
  exact ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, fun n hn => e₈ n (hn.trans (Nat.zero_le m))⟩
end Auxiliary2669
open Auxiliary2669

set_option linter.unusedVariables false in
theorem good_shape_orthogonal_contact_contraction_of_inputs_v2
    (h_positive_two_contact_kernel_and_boundary : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let normal := fun (A C : Sh) => G ^ 2 * chiReal L β * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.val (z +ᵥ C.val) / (normal A C : ℂ)
        let B₀ := fun A C => ∑' z, term 0 (fun _ => 1) A C z
        let residualTerm := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
            (A C : Sh) (p : (Fin 6 → ℤ) × Sh) =>
          let C' := p.1 +ᵥ C.val
          let E := p.2.val
          let μ := percolationMeasure L β {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A.val ∪ C') ω}
          let wt := μ * mergeRate L A.val E * mergeRate L E C'
          let extra := Real.exp ((β : ℝ) * (mergeRate L E (A.val ∩ C')).toReal) - 1
          mFourier p.1 θ * f E * (wt.toReal : ℂ) * (extra : ℂ) / (normal A C : ℂ)
        let R := fun θ f A C => ∑' p, residualTerm θ f A C p
        let R₀ := R 0 (fun _ => 1)
        (∀ A C, (B₀ A C).im = 0 ∧ 0 ≤ (B₀ A C).re ∧ (B₀ A C).re ≤
            G⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val)) ∧
        (∑' (A : Sh) (C : Sh), prob A * prob C * ‖B₀ A C‖ₑ ^ 2) ≤ ENNReal.ofReal (C₀ / G) ∧
        (∀ A C, (R₀ A C).im = 0 ∧ 0 ≤ (R₀ A C).re ∧ R₀ A C = R₀ C A) ∧
        (∀ A : Sh, 0 < prob A →
          (∑' C, prob C * ENNReal.ofReal (R₀ A C).re) = boundaryOverlapWeight L β A.val) ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)) ∧
        ∀ (θ₁ θ₂ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (b d : ℝ≥0),
          (∀ A : Sh, ‖f A.val‖ ≤ b ∧ ‖g A.val‖ ≤ d) →
          IsCovariant (θ₁ - θ₂) f → IsCovariant θ₂ g →
          (∀ A C, Summable (term θ₂ f A C) ∧ Summable (residualTerm θ₂ f A C) ∧
            ‖R θ₂ f A C‖ ≤ b * (R₀ A C).re) ∧
          ∀ A : Sh,
            let error := fun C : Sh => ((prob C).toReal : ℂ) * R θ₂ f A C * g C.val
            Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.val =
              contactOperator L β (fun E => f E * contactOperator L β g E) A.val - ∑' C, error C)
    (h_wide_ball_operator_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let err := F22.operatorProfileError L
    ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
      err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
    |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
    ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
        let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
        let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * lam ^ (-1 / 128 : ℝ)
        let u := normalizedMark L β
        let T := contactOperator L β
        let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
            ENNReal.ofReal (C₀ ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ, (∀ A, ¬ good A → v A = 0) →
          let perp := fun A => v A - markProjection L β θ v A
          let bd := fun A => T (T v) A - markedBlock L β (fun _ _ _ _ => 1) v A
          Integrable (fun ω => let A := cluster ω 0
            ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (v A) * bd A) (percolationMeasure L β) ∧
          ‖clusterInner L β v bd‖ₑ ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ)) * sq v ∧
          sq (T perp) ≤ ENNReal.ofReal (C₀ * lam ^ (1 / 288 : ℝ)) * sq perp +
            volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖perp A‖ₑ ^ 2) := by
  -- The kernel input fixes the tolerance; its constant gives the boundary mass bound.
  obtain ⟨τ₀, hτ₀, hK⟩ := h_positive_two_contact_kernel_and_boundary Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀, hτ₀, fun τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨B, hB, N₁, hbnd⟩ := hK τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  -- The wide-ball input bounds the operator profile error on the terminal wide ball.
  obtain ⟨D, hD, N₂, hwide⟩ := h_wide_ball_operator_profile δ M c₀ K K' hδ hc₀ hc₁ Cb CopAbs Klook
    Cop Cprofile Cmark Cform
  obtain ⟨n, hn⟩ := Auxiliary269.exists_entryJ_small hc₀ one_pos
  refine ⟨8 * D + 4 + 8 * 1 * B + 4 * 1, by positivity, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (max n 1), eventually_ge_atTop N₁, eventually_ge_atTop N₂,
    history_phi δ M c₀ K K' hc₀ hc₁] with L hl h₁ h₂ hφ
  intro T H β hβ hs hT
  have hL : 1 ≤ L := le_of_max_le_right hl
  obtain ⟨hhalf, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL H.1 hβ hs hT
  have hd : 0 < flowLambda L β := (Auxiliary269.stopped_facts hL hβ hhalf).2.1
  have hd₁ : flowLambda L β ≤ 1 := hlam.trans (hn L (le_of_max_le_left hl) hL)
  obtain ⟨-, -, -, -, hvol, hbound, -⟩ := hbnd L h₁ T H β hβ hs hT
  refine at_intensity (A := 1) one_pos hB hD hL hβ hd hd₁ ?_ (hvol.trans_le hbound) ?_ ?_
  · intro θ
    have hh : entryS0 L / 2 ≤ flowTime L β := by linarith only [hs, Auxiliary269.one_le_entryS0 hL]
    have hv := (H.1.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hh hT).2.2.2.1
    rw [Real.toNNReal_coe] at hv
    exact (le_iSup (markVariance L β) θ).trans (le_add_self.trans hv)
  · intro θ hk
    have h := hφ T H.1 β hβ hs hT θ hk β le_rfl hs
    refine (inv_anti₀ (by positivity) h).trans ?_
    rw [← Real.rpow_neg hd.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : -(5/64 : ℝ) ≤ -(1/16 : ℝ))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · intro θ hk
    apply block_of_bounds hβ (by positivity)
    right
    exact hwide L h₂ T H.1 H.2.2.2.2.1 (cycle_zero H.2.2.2.2.2.2.2) β hβ hs hT θ hk
end Z6
