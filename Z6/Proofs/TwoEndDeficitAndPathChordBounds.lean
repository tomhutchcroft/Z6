module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EntryDeletionSpectrumBounds
import Z6.Proofs.EntryDeletionOperatorSpectralSupport
import Z6.Proofs.EntryPairEnergyTreeBound
import Z6.Proofs.EntryDeletionIncrementKernel
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Assembly.BetaLeFlowB
import Z6.Proofs.ContactOperatorBoundaryForm
import Z6.Proofs.BoundedMarksBoundaryPairing
import all Z6.Proofs.AlternatingKernelRayleighError
import Z6.Proofs.AlternatingExposureBoundaryIdentity
import Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.ClusterConditioning
import Z6.External.WeakLp

/-!
# Two-end deficits and path chord losses
The rank controls the cutoff, and the weighted pair bound supplies the exponent.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical intervalIntegral
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary536

private theorem rayleigh_sq_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    {u : ℝ} (hu : 0 ≤ u)
    (hOp : F22.clusterOperatorNorm L b θ (markedBlock L b (fun _ _ _ _ => 1)) ≤ ENNReal.ofReal u) :
    ‖markRayleigh L b θ‖ ^ 2 * phi L b θ ≤ u * phi L b θ + (boundaryMass L b).toReal := by
  let X := fourierMark θ
  let T := contactOperator L b
  let B := markedBlock L b (fun _ _ _ _ => 1)
  let φ := phi L b θ
  have hφ : 0 < φ := (phi_bounds hL hb θ).2.2.1.trans_le (phi_bounds hL hb θ).2.2.2
  have hX : ∀ A, ‖X A‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ
  have hT := Auxiliary417.contactOperator_bound' hL hb X hX
  have hTT := Auxiliary417.contactOperator_bound' hL hb (T X) hT
  have hN : Auxiliary265.nsq L b (T X) < ⊤ := sqFinite_of_bound hb hT
  have hAlt := fun L' hL' b' hb' θ' =>
    alternating_cluster_kernel_of_inputs cluster_conditioning_indep
      (fun _ _ h k => fourier_mark_norm h k) (fun _ hL'' _ h k => phi_bounds hL'' h k)
      (L := L') hL' (β := b') hb' θ'
  have hForm := fun L' hL' b' hb' θ' f hc hf =>
    contact_operator_boundary_form_of_inputs (fun _ hL'' _ hb'' θ'' f' hc' hf' =>
      alternating_exposure_boundary_identity_of_inputs hAlt hL'' hb'' θ'' f' hc' hf')
      (L := L') hL' (β := b') hb' θ' f hc hf
  let D := T (T X) - B X
  obtain ⟨_, hD, _, hErr⟩ := bounded_marks_boundary_pairing_of_inputs hForm hAlt hL hb θ X X 1 1
    (Auxiliary265.isCovariant_fourierMark θ) (Auxiliary265.isCovariant_fourierMark θ) (fun A _ => hX A) (fun A _ => hX A)
  have hCov : IsCovariant θ (T X) := by
    intro A _ z
    have hs : (z +ᵥ A) = (· + z) '' A := by
      ext x
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, add_comm _ _⟩
    rw [hs]
    exact Auxiliary417.contactOperator_fourierMark_cov hL hb θ z A
  have hi : Integrable (fun q => conj (X q.1) * B X q.1) (rootedLaw L b) := by
    refine ((rootedPairIntegrable hb hX hTT).sub hD).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply, X, T, B]
    ring
  have hsum : (fun A => B X A + D A) = T (T X) := by
    funext A
    exact add_sub_cancel (B X A) (T (T X) A)
  have hadd := pairing_add_right hb X (B X) D hi hD
  have hpair : clusterInner L b X (T (T X)) = (Auxiliary265.nsq L b (T X)).toReal :=
    (contact_pairing hL hb (Auxiliary265.isCovariant_fourierMark θ) hCov hX hT).trans (pairing_self hb _)
  rw [hsum, hpair] at hadd
  have hre := congrArg Complex.re hadd
  rw [Complex.ofReal_re, Complex.add_re] at hre
  have hboundary : (clusterInner L b X D).re ≤ (boundaryMass L b).toReal :=
    (Complex.re_le_norm _).trans (by simpa only [NNReal.coe_one, mul_one] using hErr)
  let U := normalizedMark L b θ
  have hUno : Auxiliary265.nsq L b U = 1 := Auxiliary265.nsq_normalizedMark hb θ hφ
  have hSize : (Auxiliary265.nsq L b U) ^ (1 / 2 : ℝ) ≤ 1 := by rw [hUno]; simp
  have hBU : (Auxiliary265.nsq L b (B U)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal u :=
    (le_iSup₂_of_le (⟨U, Auxiliary265.normalizedMark_mem hb θ hφ⟩ : clusterHilbert L b θ) hSize le_rfl).trans hOp
  have hBUfin : Auxiliary265.nsq L b (B U) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos (by norm_num)] at hBU
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hBU
  have hn := Auxiliary265.norm_inner_le hb (show Auxiliary265.nsq L b U ≠ ⊤ by simp [hUno]) hBUfin
  have hnorm : ‖clusterInner L b U (B U)‖ ≤ u := by
    rw [hUno, ENNReal.toReal_one, Real.one_rpow, one_mul] at hn
    exact hn.trans (by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBU
      rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hu] at he)
  have hXU : X = fun A => (Real.sqrt φ : ℂ) * U A := by
    funext A
    simp only [X, U, φ, Auxiliary265.normalizedMark_eq, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hφ).ne', Complex.ofReal_one, one_mul]
  have hblock : (clusterInner L b X (B X)).re ≤ u * φ := by
    dsimp only [B]
    rw [hXU, Auxiliary265.markedBlock_const_mul, Auxiliary265.inner_const_mul_left, Auxiliary265.inner_const_mul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hφ.le,
      Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hnorm) hφ.le).trans_eq (mul_comm _ _)
  exact (Auxiliary265.rayleigh_sq_mul_le hb θ hN.ne).trans (hre.trans_le (add_le_add hblock hboundary))

private theorem standing_of_rayleigh
    {L : ℕ} {δ M c₀ T Cb CopAbs Klook Cop Cprofile Cmark CI Cweak τ₀ R₁ a₁ : ℝ}
    {K K' Cform : ℕ → ℝ} {profileOrder h r N : ℕ}
    {ε ς W P wide R₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv : ℝ}
    (H : EntryStanding L δ M c₀ K K' T Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak
      τ₀ R₁ a₁ ε ς W P wide h r N R₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv)
    {τ R a : ℝ} (hτ : 0 < τ) (hR : 0 < R) (ha : 0 < a)
    (hray : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L b → flowTime L b ≤ entryS0 L →
      ∀ θ, R ≤ torusFreqNorm θ * corrLength L b →
      (a * entryJ L ^ 2 ≤ phi L b θ ∨ a * flowLambda L b ^ (3 / 5 : ℝ) ≤ phi L b θ) →
      ‖markRayleigh L b θ‖ ≤ τ) :
    EntryStanding L δ M c₀ K K' T Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak
      τ R a ε ς W P wide h r N R a cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv := by
  obtain ⟨hh, hg, he, hw, ho, _, hrows, hcyc⟩ := H
  refine ⟨hh, hg, he, hw, ho, ⟨hτ, hR, ha, ?_⟩, ?_, hcyc⟩
  · intro b hb hleft hright θ hθ hp
    exact hray b hb hleft hright θ hθ (Or.inr hp)
  · intro b hb hleft hright
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hf, ht, hp, hsrc, hcontact⟩ := hrows b hb hleft hright
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, ?_, ht, hp, hsrc, hcontact⟩
    intro θ
    exact ⟨fun hθ hp => hray b hb hleft hright θ hθ (Or.inl hp), (hf θ).2⟩

private theorem rayleigh_le_of_earlyDeletionError {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    ‖markRayleigh L b θ‖ ≤ (earlyDeletionError L b + phi L b θ) / flowG L b := by
  obtain ⟨_, _, h⟩ := entry_deletion_spectrum_bounds_of_inputs (fun _ hL' _ hb' =>
    entry_deletion_operator_spectral_support_of_inputs.{0, 0}
      (fun _ hL'' _ hb'' θ' => entry_deletion_increment_kernel hL'' hb'' θ')
      (fun _ _ hb'' t ht => entry_pair_energy_tree_bound hb'' t ht)
      (fun _ _ _ _ _ _ D hD F => spectral_measure_support D hD F) hL' hb')
  let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
  have hG := Auxiliary243.flowG_pos hL hb
  have hspec : ‖markRayleigh L b θ - Jhat * (phi L b θ / flowG L b : ℝ)‖ ≤
      earlyDeletionError L b / flowG L b := ((h L hL b hb).2.2.2.2 θ).2.2.2.2.1
  have hphi : 0 ≤ phi L b θ := ((h L hL b hb).2.2.2.2 θ).1.le
  calc
    _ ≤ ‖markRayleigh L b θ - Jhat * (phi L b θ / flowG L b : ℝ)‖ +
        ‖Jhat * (phi L b θ / flowG L b : ℝ)‖ := norm_le_norm_sub_add _ _
    _ ≤ earlyDeletionError L b / flowG L b + phi L b θ / flowG L b := by
      refine add_le_add hspec ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hphi hG.le)]
      exact mul_le_of_le_one_left (div_nonneg hphi hG.le) (Auxiliary616.norm_Jhat_le_one hL θ)
    _ = _ := by rw [add_div]

private theorem power_mass_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    {M K u : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hmass : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal M)
    (htail : ∀ t > 0, μ {x | t < f x ^ (3 / 2 : ℝ)} ≤ ENNReal.ofReal (K / t)) :
    ∫⁻ x, ENNReal.ofReal (f x ^ (3 / 2 : ℝ)) ∂μ ≤
      ENNReal.ofReal (3 * M * u ^ (1 / 3 : ℝ) + K * Real.log (1 / u)) := by
  let F := fun x => f x ^ (3 / 2 : ℝ)
  have hF₀ (x : X) : 0 ≤ F x := Real.rpow_nonneg (hf₀ x) _
  have hF₁ (x : X) : F x ≤ 1 := Real.rpow_le_one (hf₀ x) (hf₁ x) (by norm_num)
  have hF : Measurable F := hf.pow_const _
  have hlo (t : ℝ) (ht : 0 < t) :
      μ {x | t < F x} ≤ ENNReal.ofReal (M * t ^ (-(2 / 3) : ℝ)) := by
    let s := t ^ (2 / 3 : ℝ)
    let S := {x | t < F x}
    have hs : 0 < s := Real.rpow_pos_of_pos ht _
    have hS : MeasurableSet S := measurableSet_lt measurable_const hF
    have hpoint (x : X) (hx : x ∈ S) : s ≤ f x := by
      have he : s < F x ^ (2 / 3 : ℝ) :=
        Real.rpow_lt_rpow ht.le hx (by norm_num)
      dsimp [F] at he
      rw [← Real.rpow_mul (hf₀ x), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one] at he
      exact he.le
    have h : ENNReal.ofReal s * μ S ≤ ENNReal.ofReal M := by
      rw [← lintegral_indicator_const hS]
      exact (lintegral_mono fun x => by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (hpoint x hx)
        · rw [Set.indicator_of_notMem hx]
          exact bot_le).trans hmass
    have he : (ENNReal.ofReal s) ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
    have hd : μ S ≤ ENNReal.ofReal M / ENNReal.ofReal s :=
      (ENNReal.le_div_iff_mul_le (Or.inl he) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rw [mul_comm]; exact h)
    rwa [← ENNReal.ofReal_div_of_pos hs, div_eq_mul_inv, ← Real.rpow_neg ht.le] at hd
  have hhigh : ∫⁻ t in Ioi (1 : ℝ), μ {x | t < F x} = 0 := by
    apply setLIntegral_eq_zero measurableSet_Ioi
    intro t ht
    have h : {x | t < F x} = ∅ := by
      ext x
      simp [not_lt_of_ge ((hF₁ x).trans ht.le)]
    simp [h]
  change (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ _
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hF₀) hF.aemeasurable]
  have hlowInt : ∫⁻ t in Ioc (0 : ℝ) u, ENNReal.ofReal (M * t ^ (-(2 / 3) : ℝ)) =
      ENNReal.ofReal (3 * M * u ^ (1 / 3 : ℝ)) := by
    have hi := (intervalIntegrable_rpow' (a := 0) (b := u) (r := -(2 / 3 : ℝ))
      (by norm_num)).const_mul M
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp hi)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        exact mul_nonneg hM (Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
    ring_nf
  have htopInt : ∫⁻ t in Ioc u (1 : ℝ), ENNReal.ofReal (K / t) =
      ENNReal.ofReal (K * Real.log (1 / u)) := by
    have hi : IntervalIntegrable (fun t : ℝ => K * t⁻¹) volume u 1 :=
      ((continuousOn_inv₀.mono fun t ht =>
        (hu.trans_le ((uIcc_of_le hu₁ ▸ ht : t ∈ Icc u 1).1)).ne').intervalIntegrable).const_mul K
    simp_rw [div_eq_mul_inv]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu₁).mp hi)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        mul_nonneg hK (inv_nonneg.mpr (hu.trans ht.1).le)),
      ← intervalIntegral.integral_of_le hu₁, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hu one_pos]
    rw [one_mul, one_div]
  calc
    _ ≤ (∫⁻ t in Ioc (0 : ℝ) u, μ {x | t < F x}) + ∫⁻ t in Ioi u, μ {x | t < F x} := by
      rw [← Ioc_union_Ioi_eq_Ioi hu.le]
      exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (3 * M * u ^ (1 / 3 : ℝ)) +
        (ENNReal.ofReal (K * Real.log (1 / u)) + 0) := by
      refine add_le_add ((setLIntegral_mono' measurableSet_Ioc fun t ht => hlo t ht.1).trans_eq hlowInt) ?_
      calc
        _ ≤ (∫⁻ t in Ioc u (1 : ℝ), μ {x | t < F x}) + ∫⁻ t in Ioi (1 : ℝ), μ {x | t < F x} := by
          rw [← Ioc_union_Ioi_eq_Ioi hu₁]
          exact lintegral_union_le _ _ _
        _ ≤ _ := add_le_add ((setLIntegral_mono' measurableSet_Ioc fun t ht => htail t (hu.trans ht.1)).trans_eq htopInt)
          hhigh.le
    _ = _ := by rw [add_zero, ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg hK (Real.log_nonneg ((le_div_iff₀ hu).mpr (by simpa using hu₁))))]

private theorem small_coupling_mass {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < (b : ℝ))
    (ht : flowTime L b ≤ entryS0 L) (hV : 1 / 16 ≤ flowV L b)
    (hlam : flowLambda L b ≤ entryJ L ^ 2) {C : ℝ}
    (hw : latticeWeakNorm L b (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L b (x - y)) ≤ ENNReal.ofReal C) :
    (∑' x, smoothed L b x ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal (earlyMass C L) := by
  let p := smoothed L b
  let χ := chiReal L b
  let ξ := corrLength L b
  let S := flowS L b
  let V := flowV L b
  let j := entryJ L
  let K := max 1 C
  let F (x : Site536) := ∑' y, interaction L y * normalizedTwoPoint L b (x - y)
  have hχ : 0 < χ := chiReal_pos (by simpa using hb)
  have hχ1 : 1 ≤ χ := one_le_chiReal (by simpa using hb)
  have hS : 0 < S := flowS_pos hL hb₀ (by simpa using hb)
  have hξsq : 0 < xiSqReal L b := ((div_pos_iff.mp hS).resolve_right (fun h => not_lt_of_gt hχ h.2)).1
  have hξ : 0 < ξ := Real.sqrt_pos.2 hξsq
  have hξ2 : ξ ^ 2 = S * χ := by
    unfold ξ corrLength S flowS
    rw [Real.sq_sqrt hξsq.le, div_mul_cancel₀ _ hχ.ne']
  have hV₀ : 0 < V := (by norm_num : (0 : ℝ) < 1 / 16).trans_le hV
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hj := entryJ_pos hL
  have hj1 := (Auxiliary521.entryJ_lt_one hL).le
  have hK : 0 ≤ K := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hKP : 0 ≤ weakConstant C := by unfold weakConstant; positivity
  have hscale : S ^ (-(3 / 2) : ℝ) ≤ (16 / Real.sqrt continuumC4) * j := by
    have h := Real.sqrt_le_sqrt hlam
    rw [Real.sqrt_sq hj.le] at h
    have hS3 : Real.sqrt (S ^ 3) = S ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hS.le]
      norm_num
    have he : Real.sqrt (flowLambda L b) =
        Real.sqrt continuumC4 * V * S ^ (-(3 / 2) : ℝ) := by
      change Real.sqrt (continuumC4 * (V ^ 2 / S ^ 3)) = _
      rw [Real.sqrt_mul hc4.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hV₀.le, hS3,
        Real.rpow_neg hS.le, div_eq_mul_inv, mul_assoc]
    rw [he] at h
    have ht := mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hS.le (-(3 / 2)))
    rw [show (16 / Real.sqrt continuumC4) * j = j / (Real.sqrt continuumC4 * (1 / 16)) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg continuumC4)]
  obtain ⟨hp₁, hmass, hp⟩ := smoothed_data hL hb
  have hTail (t : ℝ) (ht₀ : 0 < t) :
      Measure.count {x | t < (p x).toReal ^ (3 / 2 : ℝ)} ≤ ENNReal.ofReal (weakConstant C * j / t) := by
    let a := ξ ^ 6
    let m := Real.toNNReal a⁻¹ • (Measure.count : Measure Site536)
    have : SigmaFinite m := MeasureTheory.SMul.sigmaFinite _
    let u := (a / χ) * t ^ (2 / 3 : ℝ)
    have ha : 0 < a := by positivity
    have hu : 0 < u := by positivity
    have hk : weakK m (3 / 2) (fun x => a * F x) ≤ ENNReal.ofReal K :=
      (Auxiliary24.weakK_le_weakN (by norm_num) (measurable_of_countable _)).trans
        (hw.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    have heq : {x | u < |a * F x|} = {x | t < (p x).toReal ^ (3 / 2 : ℝ)} := by
      ext x
      change (u < |a * F x|) ↔ t < (p x).toReal ^ (3 / 2 : ℝ)
      have hf : 0 ≤ F x := (mul_nonneg_iff_of_pos_left hχ).mp
        (hp x ▸ ENNReal.toReal_nonneg (a := p x))
      rw [abs_of_nonneg (mul_nonneg ha.le hf)]
      have hpx : (p x).toReal = χ * F x := hp x
      have hx : a * F x = (a / χ) * (p x).toReal := by rw [hpx]; field_simp
      rw [hx]
      change (a / χ) * t ^ (2 / 3 : ℝ) < (a / χ) * (p x).toReal ↔ _
      rw [mul_lt_mul_iff_of_pos_left (div_pos ha hχ), ← Real.rpow_lt_rpow_iff
        (Real.rpow_nonneg ht₀.le _) ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) < 3 / 2),
        ← Real.rpow_mul ht₀.le, show (2 / 3 * (3 / 2) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hh := Auxiliary24.meas_lt_le_of_weakK (by norm_num : (0 : ℝ) < 3 / 2)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk) hu
    rw [heq, smul_apply, Measure.nnreal_smul_coe_apply] at hh
    have hKbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
    rw [ENNReal.toReal_ofReal hK] at hKbound
    have hh' := hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hKbound (by norm_num)) (Real.rpow_nonneg hu.le _)))
    have hh'' := mul_le_mul_right hh' (ENNReal.ofReal a)
    change ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * _) ≤ _ at hh''
    rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one,
      one_mul, ← ENNReal.ofReal_mul ha.le] at hh''
    refine hh''.trans (ENNReal.ofReal_le_ofReal ?_)
    have haS : a * (a / χ) ^ (-(3 / 2) : ℝ) = S ^ (-(3 / 2) : ℝ) := by
      change ξ ^ 6 * (ξ ^ 6 / χ) ^ (-(3 / 2) : ℝ) = _
      rw [← div_eq_iff hχ.ne'] at hξ2
      rw [← hξ2, Real.div_rpow (by positivity) hχ.le, Real.div_rpow (by positivity) hχ.le,
        ← Real.rpow_natCast_mul hξ.le, ← Real.rpow_natCast_mul hξ.le,
        ← mul_div_assoc, ← Real.rpow_natCast ξ 6, ← Real.rpow_add hξ]
      norm_num
    rw [show u = (a / χ) * t ^ (2 / 3 : ℝ) from rfl, Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul ht₀.le, show (2 / 3 * -(3 / 2) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, show a * (K ^ (3 / 2 : ℝ) * ((a / χ) ^ (-(3 / 2) : ℝ) * t⁻¹)) =
        K ^ (3 / 2 : ℝ) * (a * (a / χ) ^ (-(3 / 2) : ℝ)) * t⁻¹ by ring, haS]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hK _)).trans_eq (by unfold weakConstant; ring))
      (inv_nonneg.mpr ht₀.le)
  let u := (j / χ) ^ 3
  have hu : 0 < u := by positivity
  have hu₁ : u ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hχ).mpr (hj1.trans hχ1))
  have hmassR : ∫⁻ x, ENNReal.ofReal ((p x).toReal) ∂(Measure.count : Measure Site536) ≤
      ENNReal.ofReal χ := by
    rw [lintegral_count]
    have heq (x : Site536) : ENNReal.ofReal (p x).toReal = p x :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hp₁ x))
    simp_rw [heq]
    rw [hmass, show χ = _ from chiReal_coe L b, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hMoment := power_mass_bound Measure.count (fun x => (p x).toReal) (measurable_of_countable _)
    (fun _ => ENNReal.toReal_nonneg) (fun x => by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hp₁ x))
    hχ.le (mul_nonneg hKP hj.le) hu hu₁ hmassR hTail
  rw [lintegral_count] at hMoment
  have heq (x : Site536) : ENNReal.ofReal ((p x).toReal ^ (3 / 2 : ℝ)) = p x ^ (3 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg (a := p x))
      (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hp₁ x))]
  simp_rw [heq] at hMoment
  refine hMoment.trans (ENNReal.ofReal_le_ofReal ?_)
  have hroot : u ^ (1 / 3 : ℝ) = j / χ := by
    dsimp [u]
    rw [← Real.rpow_natCast_mul (by positivity), show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hlog : Real.log (1 / u) ≤ 6 * entryR L ^ 4 := by
    rw [one_div, Real.log_inv]
    dsimp [u]
    rw [Real.log_pow, Real.log_div hj.ne' hχ.ne']
    have hR := one_le_entryR hL
    have hpw : entryR L ^ 2 ≤ entryR L ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have hpw' : entryR L ≤ entryR L ^ 4 := by simpa using pow_le_pow_right₀ hR (by norm_num : 1 ≤ 4)
    have htime : Real.log χ ≤ entryR L ^ 2 := ht
    have hjR : Real.log j = 1 - entryR L := by rw [entryR, Real.log_inv]; ring
    rw [hjR]
    push_cast
    linarith only [hpw, hpw', htime, hR]
  have hR4 : 1 ≤ entryR L ^ 4 := one_le_pow₀ (one_le_entryR hL)
  rw [hroot]
  calc
    _ = 3 * j + weakConstant C * j * Real.log (1 / u) := by field_simp [hχ.ne']; ring
    _ ≤ 3 * (j * entryR L ^ 4) + weakConstant C * j * (6 * entryR L ^ 4) :=
      add_le_add (by nlinarith [mul_le_mul_of_nonneg_left hR4 hj.le])
        (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = _ := by unfold earlyMass; ring

private theorem early_rayleigh_thresholds (Cb Cabs Klook Cop Cweak : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ R > 0, ∃ a > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG Cb L → EntryWeakThreeHalves Cb Cweak L → EntryOperatorProfiles Cb Cabs Klook Cop L →
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L b → flowTime L b ≤ entryS0 L →
        ∀ θ, R ≤ torusFreqNorm θ * corrLength L b →
          (a * entryJ L ^ 2 ≤ phi L b θ ∨ a * flowLambda L b ^ (3 / 5 : ℝ) ≤ phi L b θ) →
          ‖markRayleigh L b θ‖ ≤ τ := by
  let R := Real.sqrt (12 * (1 + max 0 Cop / τ))
  let a := 2 * max 1 Cabs / τ ^ 2
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have ha : 0 < a := by positivity
  have hj := Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds
  have hy {r : ℝ} (hr : 0 < r) : Tendsto (fun L => entryJ L ^ r) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ r) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hr.ne'] using (Real.continuous_rpow_const hr.le).continuousAt (x := 0).tendsto
    exact h.comp hj
  have hm : Tendsto (earlyMass Cweak) atTop (𝓝 0) :=
    Auxiliary616.tendsto_mul_entryJ_entryR_pow_four (3 + 6 * weakConstant Cweak)
  have hmp : Tendsto (fun L => 27 * earlyMass Cweak L ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    have h := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hm)
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero] using h.const_mul 27
  have hOpLim : Tendsto (fun L => Cop * entryJ L ^ (1 / 288 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hy (by norm_num : (0 : ℝ) < 1 / 288)).const_mul Cop
  have hTinyLim : Tendsto (fun L => a * entryJ L ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using (hj.pow 2).const_mul a
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_log_rangeCount.eventually_gt_atTop (32 * (|Cb| + 2))).and
      ((hOpLim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < τ ^ 2 / 2))).and
        ((hTinyLim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < τ / 4))).and
          ((hm.eventually (Iic_mem_nhds zero_lt_one)).and
            (hmp.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < τ / 4))))))))
  refine ⟨R, hR, a, ha, L₀, fun L hL Hg Hw Ho b hb hs ht θ hw htest => ?_⟩
  obtain ⟨hL1, hLarge, hOp, hTiny, hM₁, hM₂⟩ := hL₀ L hL
  have hR₀ : 32 * (|Cb| + 2) ≤ entryR L := by rw [entryR_eq]; linarith
  have hs₁ : Cb * entryR L ≤ entryS0 L / 32 := by
    rw [entryS0]
    have h : 32 * Cb ≤ entryR L := by linarith only [le_abs_self Cb, hR₀]
    nlinarith [mul_le_mul_of_nonneg_right h (zero_le_one.trans (one_le_entryR hL1))]
  have hg : 1 / 2 ≤ flowG L b := Hg b hb (hs₁.trans hs) ht
  have hWeak := Hw b hb (hs₁.trans hs) ht
  have hJ := entryJ_pos hL1
  have hJ₁ := (Auxiliary521.entryJ_lt_one hL1).le
  have hb₁ : (1 / 2 : ℝ) ≤ b := by
    by_contra! hb₁
    have hfin : susceptibility L (1 / 2 : ℝ≥0) ≠ ⊤ := by
      rw [Bridge.susceptibility_eq_chi]
      exact (PercLib.Percolation.Bond.chi_intensity_lt_top (Bridge.boxKernel L) 1
        (Auxiliary269.rowSum_boxKernel_le hL1) (1 / 2 : ℝ≥0) (by
          rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
          simp [ENNReal.inv_lt_one]) 0).ne
    have htime : flowTime L b < 1 :=
      (Auxiliary269.time_mono (show b ≤ (1 / 2 : ℝ≥0) by exact_mod_cast hb₁.le) hfin).trans_lt
      (by simpa using Auxiliary269.flowTime_half_lt hL1)
    have hR8 : 8 ≤ entryR L := by linarith only [hR₀, abs_nonneg Cb]
    have hs' : 1 ≤ entryS0 L / 32 := by
      rw [entryS0, le_div_iff₀ (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hR8 2]
    exact (not_lt_of_ge (hs'.trans hs)) htime
  have hV := flowV_pos (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hB := (le_div_iff₀ (by linarith : 0 < flowG L b)).mp (beta_le_flowB hL1 hb)
  have hb₂ : (b : ℝ) ≤ 2 := by
    have h := Real.sqrt_le_sqrt (Auxiliary521.flowV_le_one hb)
    nlinarith [mul_le_mul_of_nonneg_left hg b.coe_nonneg, Real.sqrt_one]
  have hV₀ : 1 / 16 ≤ flowV L b := by
    have h := (mul_le_mul hb₁ hg (by norm_num) b.coe_nonneg).trans hB
    nlinarith [Real.sq_sqrt hV.le]
  obtain ⟨_, hMass, hLow, _, hHigh, _, _, _⟩ := Ho b hb hs ht
  let Ω := entryJ L ^ (-(1 / 128 : ℝ))
  let w := torusFreqNorm θ * corrLength L b
  have hΩ : 1 ≤ Ω := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hJ hJ₁
      (by norm_num : (-(1 / 128 : ℝ)) ≤ 0)
  by_cases hwide : Ω < w
  · by_cases hφ : a * entryJ L ^ 2 ≤ phi L b θ
    · have hE := rayleigh_sq_le hL1 hb θ (by positivity : 0 ≤ τ ^ 2 / 2)
        ((hHigh θ hwide).trans (ENNReal.ofReal_le_ofReal hOp))
      have hMass' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hMass.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_right 1 Cabs) (sq_nonneg _))))
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ max 1 Cabs * entryJ L ^ 2)] at hMass'
      have hA : max 1 Cabs * entryJ L ^ 2 ≤ (τ ^ 2 / 2) * phi L b θ := by
        have h := mul_le_mul_of_nonneg_left hφ (by positivity : 0 ≤ τ ^ 2 / 2)
        dsimp [a] at h
        field_simp at h
        nlinarith
      have hφ₀ : 0 < phi L b θ := (mul_pos ha (sq_pos_of_pos hJ)).trans_le hφ
      have hsq := le_of_mul_le_mul_right (show ‖markRayleigh L b θ‖ ^ 2 * phi L b θ ≤
        τ ^ 2 * phi L b θ by linarith) hφ₀
      nlinarith [norm_nonneg (markRayleigh L b θ)]
    · have hlam : flowLambda L b ≤ entryJ L ^ 2 := by
        by_contra! hh
        have hp : entryJ L ^ 2 ≤ flowLambda L b ^ (3 / 5 : ℝ) := by
          calc
            _ ≤ entryJ L ^ (6 / 5 : ℝ) := by
              rw [← Real.rpow_two]
              exact Real.rpow_le_rpow_of_exponent_ge hJ hJ₁ (by norm_num)
            _ ≤ _ := by
              rw [show (6 / 5 : ℝ) = 2 * (3 / 5) by norm_num, Real.rpow_mul hJ.le, Real.rpow_two]
              exact Real.rpow_le_rpow (sq_nonneg _) hh.le (by norm_num)
        exact hφ (htest.elim id (fun ht' => (mul_le_mul_of_nonneg_left hp ha.le).trans ht'))
      have hM₀ : 0 ≤ earlyMass Cweak L :=
        mul_nonneg (by unfold weakConstant; positivity) (by positivity)
      have he := Auxiliary536.deletion_error_le hL1 hb hb₂ hM₀
        hM₁ (small_coupling_mass hL1 hb (by linarith) ht hV₀ hlam hWeak)
      have he' : earlyDeletionError L b ≤ τ / 4 := by
        have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
        rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.rpow_nonneg hM₀ _))] at he'
        exact he'.trans hM₂
      refine (rayleigh_le_of_earlyDeletionError hL1 hb θ).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < flowG L b)]
      linarith [mul_le_mul_of_nonneg_left hg hτ.le, (not_le.mp hφ).trans_le hTiny]
  · have hwΩ : max 1 w ≤ 4 * Ω := (max_le hΩ (not_lt.mp hwide)).trans (by linarith)
    have hlow := (hLow θ hwΩ).2.2.2.1
    refine hlow.trans ?_
    have hn : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) w) : EuclideanSpace ℝ (Fin 6))‖ =
      ‖w‖ := PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 w
    rw [F22.psiAtFrequency, profilePsi, hn, Real.norm_eq_abs, sq_abs, mul_one_div, div_le_iff₀ (by positivity)]
    have hww := pow_le_pow_left₀ hR.le hw 2
    have hR₂ : R ^ 2 = 12 * (1 + max 0 Cop / τ) := Real.sq_sqrt (by positivity)
    rw [hR₂] at hww
    have hh : max 0 Cop / τ * τ = max 0 Cop := div_mul_cancel₀ _ hτ.ne'
    nlinarith [mul_le_mul_of_nonneg_left hww hτ.le, le_max_right 0 Cop]

private theorem chord_unit {L : ℕ} {β : ℝ≥0} {n : ℕ} [NeZero n]
    {e a C₁ C₂ : ℝ} (hLam : 0 < flowLambda L β) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (ha : 0 < a) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (m : ℕ+) (mark : (Fin n → Finset Site536) → ℝ≥0∞)
    (h : ∀ j l : Fin n, j < l →
      chordAt L β j l m mark / ENNReal.ofReal (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * a) ≤
        ENNReal.ofReal C₁ * ENNReal.ofReal (C₂ * flowLambda L β ^ (1 + e))) :
    chordTotal L β m mark ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 * (C₁ * C₂) * flowG L β * chiReal L β *
        cycleUnitU L β (n + 1) * flowLambda L β ^ e * a) := by
  let G := flowG L β
  let χ := chiReal L β
  let lam := flowLambda L β
  let N := G ^ (n + 2) * χ ^ (n + 3) * a
  have hN : 0 < N := by positivity
  have hpos : 0 ≤ C₁ * (C₂ * lam ^ (1 + e)) := by positivity
  have heq : G * χ * cycleUnitU L β (n + 1) * lam ^ e * a = N * lam ^ (1 + e) := by
    dsimp only [cycleUnitU, N]
    change G * χ * (χ * (G * χ) ^ (n + 1) * lam) * lam ^ e * a = _
    rw [mul_pow, pow_succ G (n + 1), pow_succ χ (n + 2), pow_succ χ (n + 1),
      Real.rpow_add hLam, Real.rpow_one]
    ring
  have hN' : ENNReal.ofReal N ≠ 0 := (ENNReal.ofReal_pos.mpr hN).ne'
  have hAt (j l : Fin n) (hj : j < l) : chordAt L β j l m mark ≤
      ENNReal.ofReal (C₁ * (C₂ * lam ^ (1 + e)) * N) := by
    have hmul := mul_le_mul_left (h j l hj) (ENNReal.ofReal N)
    change chordAt L β j l m mark / ENNReal.ofReal N * ENNReal.ofReal N ≤
      ENNReal.ofReal C₁ * ENNReal.ofReal (C₂ * lam ^ (1 + e)) * ENNReal.ofReal N at hmul
    rw [ENNReal.div_mul_cancel hN' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul hpos] at hmul
    exact hmul
  refine (chord_total_le L β m mark _ hAt).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = (n : ℝ) ^ 2 * (C₁ * C₂) * (N * lam ^ (1 + e)) := by ring
    _ = _ := by rw [← heq]; ring
set_option linter.unusedVariables false in
theorem two_end_deficit_and_path_chord_bounds_of_inputs
    (h_volume_weighted_two_end_deficit_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let pair (f : Set Site → Set Site → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
          let Md (m : ℕ+) (A F : Set Site) :=
            ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)
          let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
          let D := finLift (attachRateSum L β)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          (∀ m : ℕ+, (m = 1 ∨ m = 2) →
            let bound := (pair (fun A F => Y A F ^ 2 * ENNReal.ofReal (D A * D F)) *
              pair (Md m)) ^ (1 / 2 : ℝ)
            pair (fun A F => Y A F * Md m A F) ≤ bound ∧
              bound ≤ ENNReal.ofReal (C * lam ^ (1 + 3 * κ / 8))) ∧
          pair (fun A F => Y A F * (Md 1 A F + Md 2 A F + (Z A + Z F) * Md 1 A F)) ≤
            ENNReal.ofReal (C * lam ^ (1 + 5 * κ / 16)))
    (h_fixed_path_chord_two_contact_reduction :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (n : ℕ)
    (_inst : NeZero n) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ), ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∀ (α P : ℝ), 0 < α → α * (n - 2 : ℕ) ≤ c → 0 < P →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
              (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                  (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                    f ω A F v w (fun j => x j) (fun j => y j)) /
              ENNReal.ofReal (G ^ 2 * χ ^ 3)
          let ζ := zetaReal L β
          let N := G ^ (n + 2) * χ ^ (n + 3)
          let chord (j l : Fin n) (m : ℕ+) (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
            rootBracket L β fun ω K =>
              ∑' A : {A : Fin n → Finset Site //
                  (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
                pathWeight L A.val * mark A.val * mergeRate L (A.val j) (A.val l) *
                  ENNReal.ofReal (pathEndDeficit L β (A.val 0) (A.val (Fin.rev 0))
                    (pathUnion A.val) 1 m)
          let distance (ω : Bond → Bool) (b c : Site) (x y : Fin 2 → Site) :=
            ((pivotalDist ω (x 0) b + pivotalDist ω (y 0) c : ℕ) : ℝ) / clockScale L β
          let density (m : ℕ+) (mark : Bool) (ω : Bond → Bool) (A F : Set Site)
              (b c : Site) (x y : Fin 2 → Site) :=
            let ends := finLift (fun A' => finLift (fun F' =>
              ∑' u : Site, ∑' v : Site, interaction L (u - b) * interaction L (v - c) *
                offDeficit L β (A' ∪ F') 1 m u v) F) A
            ENNReal.ofReal (ends / ((G * χ) ^ 2 * ζ ^ ((m : ℕ) - 1)) *
              (1 + distance ω b c x y) ^ (n - 2) *
              (if mark then normalizedVolume L β A + normalizedVolume L β F else 1))
          (∀ (m : ℕ+) (mark : Bool), (m = 1 ∨ (m = 2 ∧ mark = false)) →
            two (fun ω A F b c x y => if distance ω b c x y ≤ lam ^ (-α)
              then density m mark ω A F b c x y else 0) ≤ ENNReal.ofReal (C * lam ^ (1 + c)) ∧
            two (fun ω A F b c x y => if lam ^ (-α) < distance ω b c x y
              then density m mark ω A F b c x y else 0) ≤ ENNReal.ofReal (C * lam ^ P)) ∧
          ∀ j l : Fin n, j < l →
            chord j l 1 (fun _ => 1) / ENNReal.ofReal N ≤ ENNReal.ofReal C * two (density 1 false) ∧
            chord j l 2 (fun _ => 1) / ENNReal.ofReal (N * ζ) ≤ ENNReal.ofReal C * two (density 2 false) ∧
            chord j l 1 (fun _ => 1) ≤ ENNReal.ofReal (C * G * χ * cycleUnitU L β (n + 1) * lam ^ c) ∧
            chord j l 2 (fun _ => 1) ≤ ENNReal.ofReal (C * G * χ * cycleUnitU L β (n + 1) * ζ * lam ^ c) ∧
            ∀ i : Fin n,
              chord j l 1 (fun A => (A i).card) / ENNReal.ofReal (N * ζ) ≤
                ENNReal.ofReal C * two (density 1 true) ∧
              chord j l 1 (fun A => (A i).card) ≤
                ENNReal.ofReal (C * G * χ * cycleUnitU L β (n + 1) * ζ * lam ^ c))
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (n : ℕ) [NeZero n],
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let ζ := zetaReal L β
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Md (m : ℕ+) (A F : Set Site) :=
          ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let chord (m : ℕ+) (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
          rootBracket L β fun ω K =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              pathWeight L A.val * mark A.val *
                ENNReal.ofReal (pathEndDeficit L β (A.val 0) (A.val (Fin.rev 0))
                  (pathUnion A.val) 1 m) *
                ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), mergeRate L (A.val j) (A.val l)
        let unit := C * G * χ * cycleUnitU L β (n + 1) * lam ^ c
        pair (fun A F => Y A F * (Md 1 A F + Md 2 A F + (Z A + Z F) * Md 1 A F)) ≤
          ENNReal.ofReal (C * lam ^ (1 + c)) ∧
        chord 1 (fun _ => 1) ≤ ENNReal.ofReal unit ∧
        chord 2 (fun _ => 1) ≤ ENNReal.ofReal (unit * ζ) ∧
        ∀ i : Fin n, chord 1 (fun A => (A i).card) ≤ ENNReal.ofReal (unit * ζ) := by
  let e : ℝ := 1 / 12800
  refine ⟨e, by norm_num [e], ?_⟩
  intro M
  obtain ⟨Cp, hCp, Lp, hpair⟩ :=
    h_volume_weighted_two_end_deficit_bound δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨1, one_pos, ?_⟩
  intro τe hτe _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst n inst
  obtain ⟨d, hd, hChord⟩ :=
    h_fixed_path_chord_two_contact_reduction Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ n inst
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τn, hτn, hRank⟩ := hChord M
  let τ := min τe τn
  have hτ : 0 < τ := lt_min hτe hτn
  obtain ⟨R, hR, a, haPos, Lu, htail⟩ := early_rayleigh_thresholds Cb CopAbs Klook Cop Cweak hτ
  let α := min d e / ((n : ℝ) + 1)
  have ha : 0 < α := div_pos (lt_min hd (by norm_num [e])) (by positivity)
  have hα : α * ((n - 2 : ℕ) : ℝ) ≤ min d e := by
    rw [show α * ((n - 2 : ℕ) : ℝ) = min d e * (((n - 2 : ℕ) : ℝ) / ((n : ℝ) + 1)) by
      dsimp [α]
      ring]
    refine mul_le_of_le_one_right (le_of_lt (lt_min hd (by norm_num [e]))) ?_
    exact (div_le_one (by positivity)).mpr
      ((Nat.cast_le.mpr (Nat.sub_le n 2)).trans (by linarith))
  obtain ⟨Cc, hCc, Lc, hFixed⟩ :=
    hRank τ hτ (min_le_right _ _) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      R a R a rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst α (1 + e) ha (hα.trans (min_le_left _ _)) (by norm_num [e])
  let Q := 2 ^ (n - 2) * Cp + Cc
  let D := (n : ℝ) ^ 2 * (Cc * Q)
  let C := Cp + D
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg hCp hD
  refine ⟨C, hC, max 1 (max ⌈c₀⁻¹⌉₊ (max Lu (max Lp Lc))), ?_⟩
  intro L hL T H β hb hs ht
  have hL1 : 1 ≤ L := by omega
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hG := Auxiliary243.flowG_pos hL1 hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have ⟨hLam, hLam1⟩ := Auxiliary242.lambda_le_one hL1 (by omega) H.1 hb hs ht
  have hbpos : 0 < (β : ℝ) := by
    have := (Auxiliary269.lambda_le_of_stopped hL1 H.1 hb hs ht).1
    linarith
  have hclk : 0 ≤ clockScale L β := by
    have hJ := entryJ_pos hL1
    have hex := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hbpos hJ))
    unfold clockScale switchingFactor
    positivity
  have hP : pairBracket L β (weightedPair L β) ≤ ENNReal.ofReal (Cp * flowLambda L β ^ (1 + 2 * e)) := by
    have hp := (hpair L (by omega) T H.1 β hb hs ht).2
    norm_num [e] at hp ⊢
    exact hp
  have hH := standing_of_rayleigh H hτ hR haPos
    (htail L (by omega) H.2.1 H.2.2.2.1 H.2.2.2.2.1)
  have hfix := hFixed L (by omega) T hH β hb hs ht
  have hbnd (m : ℕ+) (b : Bool) (hm : m = 1 ∨ (m = 2 ∧ b = false)) :
      twoBracket L β (pivotalWeight L β n m b) ≤
        ENNReal.ofReal (Q * flowLambda L β ^ (1 + e)) :=
    two_bound hb hG hclk hLam hLam1 ha.le hCp.le hCc.le (hα.trans (min_le_right _ _))
      hm hP (hfix.1 m b hm).2
  have hFirst : ∀ j l : Fin n, j < l →
      chordAt L β j l 1 (fun _ => 1) /
        ENNReal.ofReal (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * 1) ≤
        ENNReal.ofReal Cc * ENNReal.ofReal (Q * flowLambda L β ^ (1 + e)) := by
    intro j l hj
    simpa only [chordAt, mul_one] using (hfix.2 j l hj).1.trans
      (mul_le_mul_right (hbnd 1 false (Or.inl rfl)) _)
  have hSecond (j l : Fin n) (hj : j < l) :
      chordAt L β j l 2 (fun _ => 1) /
        ENNReal.ofReal (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * zetaReal L β) ≤
        ENNReal.ofReal Cc * ENNReal.ofReal (Q * flowLambda L β ^ (1 + e)) :=
    (hfix.2 j l hj).2.1.trans (mul_le_mul_right (hbnd 2 false (Or.inr ⟨rfl, rfl⟩)) _)
  have hMark (i j l : Fin n) (hj : j < l) :
      chordAt L β j l 1 (fun A => (A i).card) /
        ENNReal.ofReal (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * zetaReal L β) ≤
        ENNReal.ofReal Cc * ENNReal.ofReal (Q * flowLambda L β ^ (1 + e)) :=
    ((hfix.2 j l hj).2.2.2.2 i).1.trans (mul_le_mul_right (hbnd 1 true (Or.inl rfl)) _)
  intro Site G χ lam pair ζ Y Md Z chord unit
  change pairBracket L β (weightedPair L β) ≤ ENNReal.ofReal (C * lam ^ (1 + e)) ∧
    chordTotal L β 1 (fun _ : Fin n → Finset Site536 => 1) ≤ ENNReal.ofReal unit ∧
    chordTotal L β 2 (fun _ : Fin n → Finset Site536 => 1) ≤ ENNReal.ofReal (unit * ζ) ∧
    ∀ i : Fin n, chordTotal L β 1 (fun A => (A i).card) ≤ ENNReal.ofReal (unit * ζ)
  have hu₀ : 0 ≤ G * χ * cycleUnitU L β (n + 1) * lam ^ e := by
    dsimp only [G, χ, lam, cycleUnitU]
    positivity
  have hu₁ : D * G * χ * cycleUnitU L β (n + 1) * lam ^ e ≤ unit := by
    dsimp only [unit, C]
    linarith [mul_nonneg hCp.le hu₀]
  refine ⟨hP.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_, fun i => ?_⟩
  · exact mul_le_mul (le_add_of_nonneg_right hD)
      (Real.rpow_le_rpow_of_exponent_ge hLam hLam1 (by norm_num [e]))
      (by positivity) hC.le
  · exact (chord_unit hLam hG hχ one_pos hCc.le hQ.le 1 _ hFirst).trans
      (ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using hu₁))
  · exact (chord_unit hLam hG hχ hζ hCc.le hQ.le 2 _ hSecond).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu₁ hζ.le))
  · exact (chord_unit hLam hG hχ hζ hCc.le hQ.le 1 _ (hMark i)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu₁ hζ.le))

end Z6
