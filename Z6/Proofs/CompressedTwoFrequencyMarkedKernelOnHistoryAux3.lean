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
import all Z6.Evolution.StoppedHistoryComparisons
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2

/-!
# A lower bound for the scalar transform on a history

The window lookback of the stopped argument is replaced by the history clauses on the flow rates.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Aux10H

open Auxiliary265

abbrev Site := Fin 6 → ℤ
abbrev Mark := Set Site → ℂ
abbrev Freq := UnitAddTorus (Fin 6)

variable {L : ℕ} {β : ℝ≥0} {θ : Freq} {f : Mark}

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

/-- The scalar transform stays bounded below at the end of a history window.
The flow rate is at most `C₀ j` on the window, so the scale `xi²` moves by a bounded factor
over a lookback of `log (1/j) / 64`; the starting window then gives `phi ≥ 1/3` there, and the
lower slope propagates this to the terminal time. -/
theorem phi_lower {a b j C₀ : ℝ} (hL : 1 ≤ L) (hC₀ : 0 < C₀) (hj : 0 < j) (hj1 : j < 1)
    (hsmall₁ : C₀ * j * (1 / 64 * Real.log (1 / j)) ≤ 1 / 2)
    (hsmall₂ : C₀ * j ≤ j ^ (7 / 128 : ℝ) / 6)
    (hS : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L → flowTime L x ∈ Set.Icc a b →
      1 / 2 ≤ (x : ℝ) ∧ |uRate L x| ≤ C₀ * j ∧ eta1 L x ≤ ENNReal.ofReal (C₀ * j))
    {βa : ℝ≥0} (hβa : (βa : ℝ≥0∞) < criticalIntensity L) (hβaT : flowTime L βa = a)
    (hab : a ≤ b) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβT : flowTime L β ∈ Set.Icc a b)
    (hgap : a + Real.log (1 / j) ≤ flowTime L β) :
    ∀ θ : Freq, torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
      (phi L β θ)⁻¹ ≤ 6 * j ^ (-(7 / 128 : ℝ)) := by
  intro θ hk
  have hlogpos : 0 < Real.log (1 / j) := Real.log_pos (by rw [lt_div_iff₀ hj]; linarith)
  have hcrit : ∀ x : ℝ≥0, x ≤ β → (x : ℝ≥0∞) < criticalIntensity L :=
    fun x hx => (ENNReal.coe_le_coe.mpr hx).trans_lt hβ
  have htm : ∀ {x y : ℝ≥0}, x ≤ y → (y : ℝ≥0∞) < criticalIntensity L →
      flowTime L x ≤ flowTime L y :=
    fun hxy hy => Auxiliary269.time_mono hxy (susceptibility_lt_top hy).ne
  have hβa1 : 1 / 2 ≤ (βa : ℝ) := (hS βa hβa (by rw [hβaT]; exact ⟨le_rfl, hab⟩)).1
  have hβaβ : βa ≤ β := by
    by_contra h
    rw [not_le] at h
    have := htm h.le hβa
    linarith only [hgap, this, hβaT, hlogpos]
  have hcont : ContinuousOn (flowTime L) (Set.Icc (βa : ℝ) β) := by
    intro x hx
    have hx0 : 0 < x := by linarith only [hx.1, hβa1]
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hβ)
    exact (Auxiliary616.hasDerivAt_flowTime hx0 hxc).continuousAt.continuousWithinAt
  have htgt : flowTime L β - 1 / 64 * Real.log (1 / j) ∈
      Set.Icc (flowTime L (βa : ℝ)) (flowTime L (β : ℝ)) := by
    refine ⟨?_, ?_⟩
    · linarith only [hgap, hlogpos, hβaT]
    · linarith only [hlogpos]
  obtain ⟨s0, hs0, hs0e⟩ := intermediate_value_Icc (show (βa : ℝ) ≤ β from hβaβ) hcont htgt
  have hs0pos : 0 < s0 := by linarith only [hs0.1, hβa1]
  let s : ℝ≥0 := s0.toNNReal
  have hsR : (s : ℝ) = s0 := Real.coe_toNNReal _ hs0pos.le
  have hsβ : s ≤ β := by rw [← NNReal.coe_le_coe, hsR]; exact hs0.2
  have hsT : flowTime L s = flowTime L β - 1 / 64 * Real.log (1 / j) := by rw [hsR]; exact hs0e
  have hsc := hcrit s hsβ
  have hsp : 0 < s := by rw [← NNReal.coe_pos, hsR]; exact hs0pos
  have hwin : ∀ x : ℝ≥0, s ≤ x → x ≤ β → flowTime L x ∈ Set.Icc a b := by
    intro x h1 h2
    constructor
    · have := htm h1 (hcrit x h2)
      linarith only [this, hsT, hgap, hlogpos]
    · exact (htm h2 hβ).trans hβT.2
  have hGχ : ∀ x : ℝ, (s : ℝ) ≤ x → x ≤ β →
      0 < x ∧ ENNReal.ofReal x < criticalIntensity L ∧ 0 < flowG L x * chiReal L x := by
    intro x h1 h2
    have hx0 : 0 < x := by linarith only [h1, hsR, hs0pos]
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal h2).trans_lt (by simpa using hβ)
    have hg := Auxiliary243.flowG_pos hL (β := x.toNNReal) hxc
    rw [Real.coe_toNNReal x hx0.le] at hg
    exact ⟨hx0, hxc, mul_pos hg (chiReal_pos hxc)⟩
  have hlogS : |Real.log (flowS L s) - Real.log (flowS L β)| ≤
      C₀ * j * (flowTime L β - flowTime L s) := by
    refine history_log_secant (a := (s : ℝ)) (b := (β : ℝ)) (C := C₀ * j)
      (f := fun x => Real.log (flowS L x)) (r := uRate L) (by exact_mod_cast hsβ)
      (by rw [hsR]; exact hs0pos) (htm hsβ hβ) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx0, hxc, hpos⟩ := hGχ x hx.1 hx.2
      rw [derivWithin_flowTime hx0.le hxc]
      exact hpos.ne'
    · intro x hx
      obtain ⟨hx0, hxc, hpos⟩ := hGχ x hx.1 hx.2
      have hSpos : 0 < flowS L x := flowS_pos hL hx0 hxc
      have hd := ((Auxiliary645.differentiableAt_flowS hx0 hxc).log hSpos.ne').hasDerivAt
      have hu : uRate L x * (flowG L x * chiReal L x) =
          deriv (fun y => Real.log (flowS L y)) x := by
        rw [uRate, timeDeriv_eq _ hx0.le hxc, derivWithin_of_mem_nhds (Ici_mem_nhds hx0),
          div_mul_cancel₀ _ hpos.ne']
      rw [derivWithin_flowTime hx0.le hxc, hu]
      exact hd
    · intro x hx
      obtain ⟨hx0, hxc, hpos⟩ := hGχ x hx.1 hx.2
      have h1 : s ≤ x.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0.le]; exact hx.1
      have h2 : x.toNNReal ≤ β := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0.le]; exact hx.2
      have := (hS x.toNNReal (hcrit _ h2) (hwin _ h1 h2)).2.1
      rwa [Real.coe_toNNReal x hx0.le] at this
  have hΔ : flowTime L β - flowTime L s = 1 / 64 * Real.log (1 / j) := by rw [hsT]; ring
  have hy : |Real.log (flowS L s) - Real.log (flowS L β)| ≤ 1 / 2 := by
    refine hlogS.trans ?_
    rw [hΔ]
    exact hsmall₁
  have hlogxi (x : ℝ≥0) (hx : 0 < x) (hc : (x : ℝ≥0∞) < criticalIntensity L) :
      Real.log (flowS L x) + flowTime L x = Real.log (xiSqReal L x) ∧ 0 < xiSqReal L x := by
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hc' : ENNReal.ofReal (x : ℝ) < criticalIntensity L := by simpa using hc
    have h := flowS_pos hL hx' hc'
    have hχ := chiReal_pos hc'
    have he : flowS L x * chiReal L x = xiSqReal L x := div_mul_cancel₀ _ hχ.ne'
    rw [flowTime, ← Real.log_mul h.ne' hχ.ne', he]
    exact ⟨rfl, he ▸ mul_pos h hχ⟩
  obtain ⟨hs1, hs2⟩ := hlogxi s hsp hsc
  obtain ⟨hb1, hb2⟩ := hlogxi β (by rw [← NNReal.coe_pos]; linarith only [hsR, hs0pos, hsβ, show (s : ℝ) ≤ β from hsβ]) hβ
  have hr : |xiSqReal L s / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L s))) - 1| ≤ 1 := by
    have hratio : xiSqReal L s / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L s))) =
        Real.exp (Real.log (flowS L s) - Real.log (flowS L β)) := by
      rw [← Real.exp_log hs2, ← Real.exp_log hb2, ← hs1, ← hb1, ← Real.exp_add,
        ← Real.exp_sub]
      congr 1
      ring
    rw [hratio]
    have hy' := abs_le.mp hy
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith only [h2, Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
    rw [abs_le]
    constructor
    · linarith only [Real.exp_pos (Real.log (flowS L s) - Real.log (flowS L β))]
    · linarith only [Real.exp_le_exp.mpr hy'.2, hexp]
  have hstart := start_window (θ := θ) (s := s) (t := β) hb2 hj hk hsT hr
  have hphis : 1 / 3 ≤ phi L s θ := by linarith only [hstart, one_sub_phi_le hL hsc θ]
  have hd' : 0 < C₀ * j / 2 := by positivity
  have hprop := propagate_lower hL hsp hsβ hβ θ hd' (fun x hx => by
    have := (hS x (hcrit x hx.2) (hwin x hx.1 hx.2)).2.2
    rwa [show 2 * (C₀ * j / 2) = C₀ * j by ring])
  have hexp : Real.exp (7 / 2 * (flowTime L s - flowTime L β)) = j ^ (7 / 128 : ℝ) := by
    rw [Real.rpow_def_of_pos hj, hsT]
    congr 1
    rw [show Real.log (1 / j) = - Real.log j by rw [one_div, Real.log_inv]]
    ring
  rw [hexp] at hprop
  have hjp : 0 < j ^ (7 / 128 : ℝ) := Real.rpow_pos_of_pos hj _
  have hphi : j ^ (7 / 128 : ℝ) / 6 ≤ phi L β θ := by
    have h1 : j ^ (7 / 128 : ℝ) * (1 / 3) ≤ j ^ (7 / 128 : ℝ) * (phi L s θ + 2 * (C₀ * j / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hjp.le
      linarith only [hphis, hd']
    linarith only [h1, hprop, hsmall₂]
  have hpos : 0 < j ^ (7 / 128 : ℝ) / 6 := by positivity
  calc (phi L β θ)⁻¹ ≤ (j ^ (7 / 128 : ℝ) / 6)⁻¹ := inv_anti₀ hpos hphi
    _ = 6 * j ^ (-(7 / 128 : ℝ)) := by
      rw [Real.rpow_neg hj.le]
      field_simp

end Aux10H

end Z6
