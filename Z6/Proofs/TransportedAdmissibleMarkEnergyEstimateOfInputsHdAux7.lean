module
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
import Z6.Assembly.BoundedMarksBoundaryPairing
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
/-! # Hilbert-space tools for the gain bound of the transported mark -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary2342
namespace GS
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
theorem contact_mem (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) : contactOperator L β f ∈ clusterHilbert L β θ :=
  ⟨Auxiliary437.contact_covariant hL hβ f hf.1 hf.2, Auxiliary437.contact_fin hL hβ hf.1 hf.2⟩
theorem contact_sq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) :
    nsq L β (contactOperator L β f) = ENNReal.ofReal (clusterInner L β f (contactOperator L β (contactOperator L β f))).re := by
  have ht := contact_mem hL hβ hf; rw [Auxiliary437.contact_symm hL hβ f _ hf.1 ht.1 hf.2 ht.2, Auxiliary504.self_inner hβ, Complex.ofReal_re]; exact (ENNReal.ofReal_toReal ht.2.ne).symm
theorem form_split (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) : let B := markedBlock L β (fun _ _ _ _ => 1) f; let TT := contactOperator L β (contactOperator L β f)
    clusterInner L β f TT = clusterInner L β f B + clusterInner L β f (fun A => TT A - B A) := by
  intro B TT; have ht := contact_mem hL hβ (contact_mem hL hβ hf); have hi := integrable_inner hβ (f := f) (g := TT) hf.2.ne ht.2.ne; have hd := (boundary_form hL hβ hf).1
  have hb : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * (conj (f (cluster ω 0)) * B (cluster ω 0))) (percolationMeasure L β) := by
    refine (hi.sub hd).congr (Filter.Eventually.of_forall fun ω => ?_); dsimp only [Pi.sub_apply, TT, B]; ring
  rw [← sub_eq_iff_eq_add', clusterInner, clusterInner, clusterInner, volumeBiasedComplex, volumeBiasedComplex, volumeBiasedComplex, ← sub_div, ← integral_sub hi hb]; congr 2; funext ω; ring
theorem sq_inner (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : Mark} (hf : nsq L β f ≠ ⊤) (hg : nsq L β g ≠ ⊤) : ‖clusterInner L β f g‖ₑ ^ 2 ≤ nsq L β f * nsq L β g := by
  have h := norm_inner_le hβ hf hg; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h; have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg, ← ENNReal.toReal_mul] at h'; exact (ENNReal.ofReal_le_ofReal h').trans ENNReal.ofReal_toReal_le
theorem projection_data (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ) :
    ∃ b : ℂ, markProjection L β θ f = (fun A => b * fourierMark θ A) ∧ ‖b‖ₑ ^ 2 ≤ nsq L β f * ENNReal.ofReal (phi L β θ)⁻¹ := by
  refine ⟨_, Auxiliary437.proj_eq hφ f, ?_⟩; have h := sq_inner hβ (Auxiliary437.x_fin hβ θ).ne hf.2.ne; rw [(nsq_fourierMark hβ θ).1] at h; rw [div_eq_mul_inv, eNorm_mul, mul_pow, ← Complex.ofReal_inv,
    ← ofReal_norm (((phi L β θ)⁻¹ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_left h _).trans_eq ?_; rw [mul_comm _ (nsq L β f), mul_assoc, sq, ← mul_assoc (ENNReal.ofReal (phi L β θ)), ← ENNReal.ofReal_mul hφ.le, mul_inv_cancel₀ hφ.ne', ENNReal.ofReal_one, one_mul]
theorem perp_data (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ) : let p := fun A => f A - markProjection L β θ f A
    p ∈ clusterHilbert L β θ ∧ clusterInner L β (fourierMark θ) p = 0 ∧ nsq L β p ≤ 4 * nsq L β f := by
  intro p; have hp : nsq L β p < ⊤ := Auxiliary437.sub_fin hβ hf.2 (Auxiliary437.proj_fin hβ hφ f); refine ⟨⟨Auxiliary437.q_cov hφ hf.1, hp⟩, Auxiliary437.q_orth hβ hφ hf.2, ?_⟩; refine le_trans (b := nsq L β f) ?_ (le_mul_of_one_le_left' (by norm_num))
  apply (ENNReal.toReal_le_toReal hp.ne hf.2.ne).mp; exact (Real.sqrt_le_sqrt_iff ENNReal.toReal_nonneg).mp (Auxiliary437.q_le hβ hφ hf.2)

/-- A homogeneous operator of norm at most `τ` on `𝓗_k` has Rayleigh form at most `τ ‖f‖²`. -/
theorem inner_op_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : f ∈ clusterHilbert L β θ)
    {τ : ℝ} (hτ : 0 ≤ τ) (F : Mark → Mark)
    (hF : ∀ (s : ℝ) (g : Mark), F (fun K => (s : ℂ) * g K) = fun K => (s : ℂ) * F g K)
    (hop : (⨆ g : clusterHilbert L β θ,
      ⨆ (_ : volumeBiased L β (fun A => ‖g.1 A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1),
        volumeBiased L β (fun A => ‖F g.1 A‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ≤ ENNReal.ofReal τ) :
    ‖clusterInner L β f (F f)‖ ≤ τ * (nsq L β f).toReal := by
  have hfin' : nsq L β f ≠ ⊤ := hf.2.ne
  by_cases hz : nsq L β f = 0
  · rw [inner_eq_zero_of_nsq_zero hβ _ hz, norm_zero, hz]
    simp
  set a := (nsq L β f).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hz hfin'
  set s := Real.sqrt a with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 ha0
  have hss : s * s = a := Real.mul_self_sqrt ha0.le
  set g : Mark := fun K => (((s⁻¹ : ℝ)) : ℂ) * f K with hg
  have hgcov : IsCovariant θ g := by
    intro A hA x
    simp only [hg]
    rw [hf.1 A hA x]
    ring
  have hnf : nsq L β f = ENNReal.ofReal a := (ENNReal.ofReal_toReal hfin').symm
  have hgn : nsq L β g = 1 := by
    rw [hg, nsq_const_mul hβ, hnf]
    rw [show (‖(((s⁻¹ : ℝ)) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖(((s⁻¹ : ℝ)) : ℂ)‖ from
      (ofReal_norm _).symm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_pow, hsdef, Real.sq_sqrt ha0.le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le), inv_mul_cancel₀ ha0.ne']
    simp
  have hgH : g ∈ clusterHilbert L β θ := by
    refine ⟨hgcov, ?_⟩
    change nsq L β g < ⊤
    rw [hgn]
    exact ENNReal.one_lt_top
  have hsz : volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 := by
    change (nsq L β g) ^ (1 / 2 : ℝ) ≤ 1
    rw [hgn]; simp
  have hBg : volumeBiased L β (fun K => ‖F g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal τ :=
    le_trans (le_iSup₂_of_le (f := fun (g : clusterHilbert L β θ) (_ : volumeBiased L β
      (fun A => ‖g.1 A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1) =>
        volumeBiased L β (fun A => ‖F g.1 A‖ₑ ^ 2) ^ (1 / 2 : ℝ))
      (⟨g, hgH⟩ : clusterHilbert L β θ) hsz le_rfl) hop
  change (nsq L β (F g)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal τ at hBg
  have hBgfin : nsq L β (F g) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hBg
    exact absurd (top_le_iff.1 hBg) ENNReal.ofReal_ne_top
  have hfg : f = fun K => ((s : ℝ) : ℂ) * g K := by
    funext K
    simp only [hg]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne']
    simp
  have hBf : F f = fun K => ((s : ℝ) : ℂ) * F g K := by
    conv_lhs => rw [hfg]
    exact hF s g
  have hnBf : nsq L β (F f) = ENNReal.ofReal (s ^ 2) * nsq L β (F g) := by
    rw [hBf, nsq_const_mul hβ, show (‖((s : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖((s : ℝ) : ℂ)‖
      from (ofReal_norm _).symm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have hBffin : nsq L β (F f) ≠ ⊤ := by
    rw [hnBf]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBgfin
  have hcs := norm_inner_le hβ hfin' hBffin
  set b := (nsq L β (F g)).toReal with hbdef
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbτ : b ^ (1 / 2 : ℝ) ≤ τ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBg
    rw [ENNReal.toReal_ofReal hτ, ← ENNReal.toReal_rpow] at this
    exact this
  have h1 : (nsq L β (F f)).toReal = s ^ 2 * b := by
    rw [hnBf, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have e1 : (s ^ 2) ^ (1 / 2 : ℝ) = s := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  have e2 : (nsq L β f).toReal ^ (1 / 2 : ℝ) = s := by
    rw [← ha, hsdef, Real.sqrt_eq_rpow]
  rw [h1, Real.mul_rpow (by positivity) hb0, e1, e2] at hcs
  calc _ ≤ s * (s * b ^ (1 / 2 : ℝ)) := hcs
    _ ≤ s * (s * τ) := by gcongr
    _ = τ * a := by rw [← hss]; ring

/-- Cauchy–Schwarz and Young for the attachment form: if the marked block has Rayleigh form at most
`‖f‖²/16`, then `Re (f, T f) ≤ ‖f‖²/2 + R² ε` for a mark bounded by `R`. -/
theorem gain_le (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) {R : ℝ≥0}
    (hR : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ R)
    (hB : (clusterInner L β f (markedBlock L β (fun _ _ _ _ => 1) f)).re ≤
      (nsq L β f).toReal / 16) :
    (clusterInner L β f (contactOperator L β f)).re ≤
      (nsq L β f).toReal / 2 + (R : ℝ) ^ 2 * (boundaryMass L β).toReal := by
  obtain ⟨-, -, -, hpair⟩ := bounded_marks_boundary_pairing hL hβ θ f f R R hf.1 hf.1 hR hR
  have hp : ‖clusterInner L β f (fun A => contactOperator L β (contactOperator L β f) A -
      markedBlock L β (fun _ _ _ _ => 1) f A)‖ ≤ (boundaryMass L β).toReal * R * R := hpair
  have hsplit := form_split hL hβ hf
  dsimp only at hsplit
  have hsq := contact_sq hL hβ hf
  have hT := contact_mem hL hβ hf
  set n := (nsq L β f).toReal with hn
  set ε := (boundaryMass L β).toReal with hε
  have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg
  have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
  have hx : (clusterInner L β f (contactOperator L β (contactOperator L β f))).re ≤
      n / 16 + (R : ℝ) ^ 2 * ε := by
    rw [hsplit, Complex.add_re]
    have := (Complex.re_le_norm _).trans hp
    nlinarith
  have ht : (nsq L β (contactOperator L β f)).toReal ≤ n / 16 + (R : ℝ) ^ 2 * ε := by
    rw [hsq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (ENNReal.ofReal_le_ofReal hx)
  have hcs := sq_inner hβ hf.2.ne hT.2.ne
  have hcs' : ‖clusterInner L β f (contactOperator L β f)‖ ^ 2 ≤
      n * (nsq L β (contactOperator L β f)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hT.2.ne) hcs
    rwa [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_mul] at h
  have ht0 : 0 ≤ (nsq L β (contactOperator L β f)).toReal := ENNReal.toReal_nonneg
  have hre := Complex.re_le_norm (clusterInner L β f (contactOperator L β f))
  have hy : 0 ≤ n / 2 + (R : ℝ) ^ 2 * ε := by positivity
  have hsq2 : ‖clusterInner L β f (contactOperator L β f)‖ ^ 2 ≤
      (n / 2 + (R : ℝ) ^ 2 * ε) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht hn0, sq_nonneg n, sq_nonneg ((R : ℝ) ^ 2 * ε),
      mul_nonneg hn0 (mul_nonneg (sq_nonneg (R : ℝ)) hε0)]
  have hfin := (pow_le_pow_iff_left₀ (norm_nonneg _) hy two_ne_zero).1 hsq2
  linarith

/-- The projection of a mark orthogonal to the Fourier mark vanishes. -/
theorem proj_zero (hc : clusterInner L β (fourierMark θ) f = 0) :
    markProjection L β θ f = 0 := by
  funext A
  rw [markProjection, normalizedMark_eq, inner_const_mul_left, hc, mul_zero, zero_mul]
  rfl

/-- A mark orthogonal to the Fourier mark is orthogonal to every projection. -/
theorem inner_proj_zero (hc : clusterInner L β (fourierMark θ) f = 0) (h : Mark) :
    clusterInner L β f (markProjection L β θ h) = 0 := by
  have hX : clusterInner L β f (fourierMark θ) = 0 := by
    have e := Auxiliary45.volumeBiasedComplex_conj L β (fun _ K => conj (fourierMark θ K) * f K)
    unfold clusterInner at hc ⊢
    rw [hc, map_zero] at e
    rw [← e]
    congr 1
    funext ω K
    simp [mul_comm]
  change clusterInner L β f (fun K => clusterInner L β (normalizedMark L β θ) h *
    normalizedMark L β θ K) = 0
  rw [inner_const_mul_right, normalizedMark_eq, inner_const_mul_right, hX, mul_zero, mul_zero]

/-- The marked-block Rayleigh integrand of a square-integrable covariant mark is integrable. -/
theorem block_integrable (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) :
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * markedBlock L β (fun _ _ _ _ => 1) f (cluster ω 0)))
      (percolationMeasure L β) := by
  have ht := contact_mem hL hβ (contact_mem hL hβ hf)
  have hi := integrable_inner hβ (f := f)
    (g := contactOperator L β (contactOperator L β f)) hf.2.ne ht.2.ne
  have hd := (boundary_form hL hβ hf).1
  refine (hi.sub hd).congr (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [Pi.sub_apply]
  ring

/-- On marks orthogonal to the Fourier mark, the doubly projected block has the same Rayleigh
form as the block. -/
theorem inner_both (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : f ∈ clusterHilbert L β θ) (hφ : 0 < phi L β θ)
    (hc : clusterInner L β (fourierMark θ) f = 0) :
    clusterInner L β f ((fun g : Mark => g - markProjection L β θ g)
      (markedBlock L β (fun _ _ _ _ => 1) ((fun g : Mark => g - markProjection L β θ g) f))) =
      clusterInner L β f (markedBlock L β (fun _ _ _ _ => 1) f) := by
  dsimp only
  rw [proj_zero hc, sub_zero]
  have h1 := block_integrable hL hβ hf
  have h2 := integrable_inner hβ hf.2.ne
    (Auxiliary437.proj_fin hβ hφ (markedBlock L β (fun _ _ _ _ => 1) f)).ne
  have h0 := inner_proj_zero hc (markedBlock L β (fun _ _ _ _ => 1) f)
  simp only [clusterInner, volumeBiasedComplex] at h0 ⊢
  rw [← sub_eq_zero, ← sub_div, ← integral_sub (by
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring) h1]
  rw [← neg_eq_zero, ← neg_div, ← integral_neg] at h0
  rw [← h0]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply]
  ring

end GS
end Auxiliary2342
end Z6
