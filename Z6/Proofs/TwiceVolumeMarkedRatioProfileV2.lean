module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec8
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw

import all Z6.Proofs.TwiceVolumeMarkedRatioProfileAux
import Z6.Assembly.PhiBounds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux4
import Z6.Proofs.ClockTestedTwoContactBlockProfileAux
import Z6.Foundations.FlowVariables
import Z6.Bridge.Sharpness
import Z6.Evolution.FourierResidualEstimatesAux2
import Z6.Assembly.ExactForcingIdentities
import Z6.Assembly.SigmaTransformEqRayleigh
import all Z6.Proofs.FourierAttachmentReciprocalEvolution
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import all Z6.Evolution.FourierResidualSlope
import all Z6.Evolution.FourierAttachmentFixedSetDerivative
import all Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Assembly.SpatialMomentFlow
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux2
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Foundations.SmallFrequency
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.AttachmentNormalization
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux
import Z6.Proofs.ZeroFrequencyTransformsBoundedByDampedRecursion
import all Z6.Proofs.MarkedKernelRatioProfile
import all Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryAux

/-! base:profiles -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2312

open Set Auxiliary875 Auxiliary388

private theorem drift_loss_bound {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    |driftLoss L b θ| ≤ driftLoss L b 0 := by
  let χ := susceptibility L b
  let g (k : Freq) (A B : Shape) := deletion L b k A B + 2 * deletion L b k B A
  have hg (k : Freq) (A B : Shape) (ha : A.Nonempty) (hB : B.Nonempty) :
      ‖g k A B‖ₑ ≤ (6 * χ) * A.card * B.card := by
    have hl (C D : Shape) : ‖deletion L b k C D‖ₑ ≤ (χ + χ) * C.card := by
      rw [add_mul]
      exact (Auxiliary875.enorm_sub_le ..).trans (add_le_add
        ((attachment_bound hL b k C C).trans_eq (mul_comm ..))
        ((attachment_bound hL b k C (C ∪ D)).trans_eq (mul_comm ..)))
    calc
      _ ≤ (χ+χ) * A.card + (χ+χ) * B.card + (χ+χ) * B.card := by
        rw [show g k A B = deletion L b k A B + deletion L b k B A + deletion L b k B A by
          unfold g; ring]
        exact (eNorm_add_le ..).trans (add_le_add
          ((eNorm_add_le ..).trans (add_le_add (hl A B) (hl B A))) (hl B A))
      _ ≤ (χ+χ) * A.card * B.card + (χ+χ) * B.card * A.card + (χ+χ) * B.card * A.card :=
        add_le_add (add_le_add (le_mul_of_one_le_right' (card_ge_one hB))
          (le_mul_of_one_le_right' (card_ge_one ha))) (le_mul_of_one_le_right' (card_ge_one ha))
      _ = _ := by ring
  have hi (k : Freq) := (Auxiliary876.pairing_int hL hb (amplitude k) (g k) 1 (6 * χ) (by simp)
    (ENNReal.mul_ne_top (by simp) (susceptibility_lt_top hb).ne)
    (fun A => by simpa only [one_mul] using sum_mark_bound k A) (hg k)).re
  unfold driftLoss pairMean
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hi θ).norm (hi 0) ?_)
  intro p
  have hZ (A : Shape) : amplitude 0 A = (A.card : ℂ) := by simp [amplitude, char_zero]
  have hf : ‖amplitude θ p.1‖ ≤ p.1.card := by
    simp only [amplitude]
    exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun z _ => Auxiliary23.norm_mFourier_apply_le θ z).trans_eq (by simp))
  obtain ⟨hl, -⟩ := deletion_bound hb θ p.1 p.2
  obtain ⟨hr, hr₀⟩ := deletion_bound hb θ p.2 p.1
  have hlr : ‖g θ p.1 p.2‖ ≤ (g 0 p.1 p.2).re := by
    unfold g
    calc
      _ ≤ ‖deletion L b θ p.1 p.2‖ + ‖2 * deletion L b θ p.2 p.1‖ := norm_add_le ..
      _ ≤ (deletion L b 0 p.1 p.2).re + 2 * (deletion L b 0 p.2 p.1).re := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        exact add_le_add hl (mul_le_mul_of_nonneg_left hr (by norm_num))
      _ = _ := by rw [Complex.add_re, Complex.mul_re, hr₀, mul_zero, sub_zero]; norm_num
  change ‖(Auxiliary876.pairing (amplitude θ) (g θ) p).re‖ ≤ (Auxiliary876.pairing (amplitude 0) (g 0) p).re
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Auxiliary876.pairing, norm_mul, Complex.norm_conj]
  refine (mul_le_mul hf hlr (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
  unfold Auxiliary876.pairing
  rw [hZ, map_natCast, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

private theorem ratio_slope {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L) (hβ₀ : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    let a (t : ℝ) := attachTransform L θ t / phi L t.toNNReal θ ^ 2
    let loss := driftLoss L b θ / (flowG L b ^ 2 * chiReal L b ^ 3)
    DifferentiableWithinAt ℝ a (Ici 0) (b : ℝ) ∧
    timeDeriv L a b = (2 * (markVariance L b θ).toReal - loss -
      gRate L b * attachTransform L θ b) / phi L b θ ^ 2 := by
  intro a loss
  let G := flowG L b
  let χ := chiReal L b
  let speed := G * χ
  let f (t : ℝ) := phi L t.toNNReal θ
  let N (t : ℝ) := mean L t.toNNReal (amplitude θ) (field L t.toNNReal θ)
  let den (t : ℝ) := flowG L t * (chiReal L t * f t) ^ 2
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hG : 0 < G := (flowG_flowV_bounds hL hb).1
  have hχ : 0 < χ := chiReal_pos hb'
  have hspeed : 0 < speed := mul_pos hG hχ
  have hpF := (phi_bounds hL hb θ).2.2
  have hp : 0 < phi L b θ := hpF.1.trans_le hpF.2
  have hfb : f b = phi L b θ := by simp only [f, Real.toNNReal_coe]
  have hun := uniqueDiffOn_Ici (0 : ℝ) (b : ℝ) b.coe_nonneg
  have hden : 0 < den b := by unfold den; rw [hfb]; change 0 < G * (χ * phi L b θ)^2; positivity
  have hχd := Auxiliary2966.chi_derivative (L := L) (b := b) hspeed.ne'
  obtain ⟨hfd, hfe⟩ := phi_flow hL hb θ
  rw [timeDeriv_eq _ b.coe_nonneg hb', div_eq_iff hspeed.ne'] at hfe
  have hfder : HasDerivWithinAt f ((attachTransform L θ b - phi L b θ) * speed) (Ici 0) (b : ℝ) :=
    hfd.hasDerivWithinAt.congr_deriv hfe
  have hGd := (exact_forcing_identities hL hβ₀ hb).1.1.hasDerivWithinAt
  have hgder : HasDerivWithinAt (flowG L) (gRate L b * speed * G) (Ici 0) (b : ℝ) := by
    apply hGd.congr_deriv
    unfold gRate
    rw [timeDeriv_eq _ b.coe_nonneg hb', (hGd.log hG.ne').derivWithin hun]
    change _ = derivWithin (flowG L) (Ici 0) (b : ℝ) / G / speed * speed * G
    field_simp
  have hder : HasDerivWithinAt den
      ((gRate L b * speed * G) * (χ * phi L b θ) ^ 2 +
        G * (2 * (χ * phi L b θ) * (χ * attachTransform L θ b * speed))) (Ici 0) (b : ℝ) := by
    convert hgder.mul ((hχd.mul hfder).pow 2) using 1
    simp only [Pi.mul_apply, Pi.pow_apply, hfb, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    unfold speed G χ
    ring
  have hRaw := raw_attachment_deriv hL hb θ
  have hnear : (fun t => N t / den t) =ᶠ[𝓝[Ici 0] (b : ℝ)] a := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hb'))] with t ht hts
    have he := (raw_moments hL (show (t.toNNReal : ℝ≥0∞) < criticalIntensity L from hts) θ).1
    simp only [N, den, a, f, Real.coe_toNNReal t ht] at he ⊢
    rw [he]
    have hGt := (flowG_flowV_bounds hL (show (t.toNNReal : ℝ≥0∞) < criticalIntensity L from hts)).1
    rw [Real.coe_toNNReal t ht] at hGt
    field_simp [(chiReal_pos hts).ne', hGt.ne']
  have hSlope := (hRaw.div hder hden.ne').congr_of_eventuallyEq_of_mem hnear.symm b.coe_nonneg
  refine ⟨hSlope.differentiableWithinAt, ?_⟩
  have hpair := ((attachmentTransform_ofReal L b θ).trans (sigma_transform_eq_rayleigh hb θ).2.1).symm
  have hEnergy := (reciprocalEnergy hL hb θ hp.ne' (attachTransform L θ b) hpair
    (hpair.symm.trans (sigma_transform_eq_rayleigh hb θ).2.2)
    (reciprocalSq_lt_top_of_bound hb (Auxiliary214.norm_contactOperator_fourierMark_le hL hb θ))).2
  obtain ⟨hN, hK⟩ := raw_moments hL hb θ
  rw [hEnergy] at hK
  rw [timeDeriv_eq _ b.coe_nonneg hb', hSlope.derivWithin hun]
  simp only [den, f, Real.toNNReal_coe]
  rw [hN, hK]
  have hGn : flowG L b ≠ 0 := hG.ne'
  have hχn : chiReal L b ≠ 0 := hχ.ne'
  unfold loss speed G χ
  field_simp [hGn, hχn, hp.ne']
  ring

private theorem ratio_slope_bound {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L) (hb₀ : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : Freq) {lam : ℝ}
    (hg : |gRate L b| ≤ 4 * lam) (hv : ∀ k, (markVariance L b k).toReal ≤ lam) :
    let a (t : ℝ) := attachTransform L θ t / phi L t.toNNReal θ ^ 2
    DifferentiableWithinAt ℝ a (Ici 0) b ∧
      |timeDeriv L a b| ≤ 12 * lam * (phi L b θ ^ 2)⁻¹ := by
  intro a
  obtain ⟨hd, he⟩ := ratio_slope hL hb₀ hb θ
  refine ⟨hd, ?_⟩
  have hzero {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L) :
      attachTransform L 0 s = 1 := by
    simp only [attachTransform, char_zero, smul_eq_mul, mul_one, ← Complex.ofReal_tsum, Complex.ofReal_re,
      sigma_mass hL hs]
  have hloc : (fun t : ℝ => attachTransform L 0 t / phi L t.toNNReal 0 ^ 2) =ᶠ[𝓝[Ici 0] (b : ℝ)]
      fun _ => (1 : ℝ) := by
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hb'))] with t ht hts
    have hs : (t.toNNReal : ℝ≥0∞) < criticalIntensity L := hts
    rw [Auxiliary2966.phi_at_zero hs, ← Real.coe_toNNReal t ht, hzero hs, one_pow, div_one]
  have hz := (hasDerivWithinAt_const (b : ℝ) (Ici 0) (1 : ℝ)).congr_of_eventuallyEq_of_mem hloc b.coe_nonneg
  have h0 : timeDeriv L (fun t : ℝ => attachTransform L 0 t / phi L t.toNNReal 0 ^ 2) b = 0 := by
    unfold timeDeriv
    rw [hz.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg), zero_div]
  have he₀ := (ratio_slope hL hb₀ hb 0).2
  rw [h0, hzero hb, Auxiliary2966.phi_at_zero hb, one_pow, div_one, mul_one] at he₀
  let den := flowG L b ^ 2 * chiReal L b ^ 3
  have hden : 0 < den := mul_pos (sq_pos_of_pos (flowG_flowV_bounds hL hb).1)
    (pow_pos (chiReal_pos (by simpa using hb)) _)
  have hl : |driftLoss L b θ / den| ≤ 6 * lam := by
    rw [abs_div, abs_of_pos hden]
    have h := div_le_div_of_nonneg_right (drift_loss_bound hL hb θ) hden.le
    change 0 = _ - driftLoss L b 0 / den - _ at he₀
    linarith only [h, he₀, (abs_le.mp hg).1, hv 0]
  have hw := Auxiliary388.omega_bound hL hb θ
  have hgw : |gRate L b * attachTransform L θ b| ≤ 4 * lam := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hg
  rw [he, div_eq_mul_inv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (phi L b θ ^ 2)⁻¹)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change |2 * (markVariance L b θ).toReal - driftLoss L b θ / den -
    gRate L b * attachTransform L θ b| ≤ _
  refine (abs_sub ..).trans ?_
  have hm := abs_sub (2 * (markVariance L b θ).toReal) (driftLoss L b θ / den)
  rw [abs_of_nonneg (show 0 ≤ 2 * (markVariance L b θ).toReal by positivity)] at hm
  linarith only [hm, hgw, hl, hv θ]

private theorem attachment_at_start {L : ℕ} {s : ℝ≥0} (hL : 1 ≤ L) (hs₀ : 0 < s)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (hU : uRate L s ≤ 2) :
    |attachTransform L θ s - phi L s θ ^ 2| ≤ (torusFreqNorm θ * corrLength L s) ^ 2 := by
  obtain ⟨k, hk, hkn⟩ := Auxiliary383.exists_frequency_rep θ
  obtain ⟨_, hs₂, _, _, _, hs₂eq, _⟩ := spatial_moment_flow hL hs₀ hs 2
  have hG := (flowG_flowV_bounds hL hs).1
  let σ := sigmaLaw L s
  have hσ := (sigma_transform_eq_rayleigh hs θ).1
  have hnon := Auxiliary383.sigmaLaw_nonneg' L s hG.le
  have hw := Auxiliary383.summable_sigma_transform hs θ (by simpa using hσ)
  have hre : attachTransform L θ s = ∑' z, σ z * (mFourier z θ).re := by
    rw [attachTransform, Complex.re_tsum hw]
    simp only [smul_eq_mul, Complex.re_ofReal_mul, σ]
  have hf : Summable (fun z => σ z * (mFourier z θ).re) := by
    simpa only [smul_eq_mul, Complex.reCLM_apply, Complex.re_ofReal_mul] using Complex.reCLM.summable hw
  have hdef : HasSum (fun z => σ z * (1 - (mFourier z θ).re)) (1 - attachTransform L θ s) := by
    simp_rw [mul_sub, mul_one]
    rw [hre]
    have hmass : HasSum σ 1 := sigma_mass hL hs ▸ hσ.hasSum
    exact hmass.sub hf.hasSum
  have h2 : Summable fun z : Site => σ z * ∑ i, (z i : ℝ) ^ 2 := by
    simpa only [Auxiliary383.latticeEuclid_sq, mul_comm] using hs₂
  have hbound := hasSum_le (fun x => by
      rw [hk, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (hnon x)
      linarith only [Real.one_sub_sq_div_two_le_cos (x := ∑ i, k i * (x i : ℝ))])
    hdef ((Auxiliary383.hasSum_projected_moment hnon (Auxiliary383.sigmaLaw_reflect L s)
      (Auxiliary383.sigmaLaw_swap L s) h2 k).div_const 2)
  rw [hkn] at hbound
  simp only [← Auxiliary383.latticeEuclid_sq] at hbound
  have hmoment : (∑' x : Site, sigmaLaw L s x * ‖latticeEuclid x‖ ^ 2) = sigmaMoment L s 2 :=
    tsum_congr fun _ => mul_comm _ _
  rw [hmoment] at hbound
  rw [hs₂eq] at hbound
  have hp := phi_bounds hL hs θ
  have hω := Auxiliary388.omega_bound hL hs θ
  have hp' := one_sub_phi_le hL hs θ
  have hρ : 0 ≤ torusFreqNorm θ ^ 2 * xiSqReal L s := by rw [← corrLength_sq]; positivity
  have hφ := mul_le_mul_of_nonneg_left hp.2.1 hp.1
  refine (abs_sub_le _ 1 _).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_abs_le hω)),
    abs_of_nonneg (by linarith only [hφ, hp.2.1] : 0 ≤ 1 - phi L s θ ^ 2), mul_pow, corrLength_sq]
  nlinarith only [hφ, hp', hbound, hρ, mul_nonneg (sub_nonneg.mpr hU) hρ]

end Auxiliary2312

set_option linter.unusedVariables false in
theorem twice_volume_marked_ratio_profile_of_inputs_v2
    (h_twice_volume_marked_ratio_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let ratio (b : ℝ) := (Φ b).toReal / phi L b.toNNReal θ ^ 2
    Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧ Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧ Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧ Φ β < ⊤ ∧ Integrable (fun q => conj (ZX 1 q.1) * contactOperator L β (ZX 1) q.1)
      (rootedLaw L β) ∧ DifferentiableWithinAt ℝ ratio (Set.Ici 0) β ∧ timeDeriv L ratio β + (1 + 2 * vRate L β) * ratio β =
      ((1 + vRate L β / 3) * (markedKernelHat L β θ).re +
        2 * (inner (ZX 1) (contactOperator L β (ZX 1))).re + e₂) / phi L β θ ^ 2)
    (h_marked_attachment_form_on_profile_window : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ → ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ), 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω → ∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b →
    let X := fourierMark θ
    let ZX (A : Set (Fin 6 → ℤ)) := (normalizedVolume L b A : ℂ) * X A
    let F A := conj (ZX A) * contactOperator L b ZX A
    let a := F22.scalarAttachmentRatio L b θ
    Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧ Integrable (fun q => F q.1) (rootedLaw L b) ∧ ‖clusterInner L b ZX (contactOperator L b ZX) -
      (a : ℂ) * markedKernelHat L b θ ^ 2‖ ≤ C * Ω ^ 2 * d ^ (1 / 600 : ℝ))
    (h_marked_kernel_ratio_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T → EntryOperatorProfiles Cb CopAbs Klook Cop L → EntryCycleProfiles Klook 0 Cprofile Cmark Cform L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let R (b : ℝ) := (markedKernelHat L b.toNNReal θ).re / phi L b.toNNReal θ ^ 2
    (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b → Ω ^ (-2 : ℤ) / C ≤ phi L b θ ∧ |timeDeriv L R b| ≤ C * Ω ^ 4 * Real.sqrt d) ∧ (∀ y : ℝ≥0, y ≤ β → flowTime L y = flowTime L β - H → |R y - 1| ≤ C * Ω ^ 2 * d / flowG L β ^ 2) ∧ |R β - 1| ≤ C * d ^ (1 / 32 : ℝ))
    (h_volume_marked_evolution_error_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
    let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧ Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧ Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧ Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧ Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧ |e₁| + |e₂| ≤ C * Real.sqrt (flowLambda L β))
    (h_stopped_normalized_volume_moments
 : ∀    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T → ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n → volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧ volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_unmarked_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ → ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ := ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ err β θ < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧ markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))))
    (h_stopped_scale_window
 : ∀    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1), ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T → (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L → ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T → (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧ (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧ flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧ c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧ (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T → |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧ |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧ (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs → flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧ flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧ (∀ βs : ℝ≥0, βs ≤ βt → flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧ |flowG L βs / flowG L βt - 1| ≤ ε ∧ |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧ |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧ (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧ flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧ ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T → 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧ c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧ (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧ (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧ p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧ (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ → ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ), 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ψ := F22.psiAtFrequency L β
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let Y (b : ℝ) := (Φ b).toReal / phi L b.toNNReal θ ^ 2
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧ (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b → Φ b < ⊤ ∧ |timeDeriv L Y b + Y b - 1 - 2 * phi L b θ ^ 2| ≤
        C * (Ω ^ 6 * d ^ (1 / 600 : ℝ) + d ^ (1 / 32 : ℝ))) ∧ |Y β - 1 - 2 * ψ θ| ≤ C * d ^ (2 / 100000 : ℝ) ∧ ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤
      C * d ^ (2 / 100000 : ℝ)
 := by
  obtain ⟨τa, hτa, forms⟩ := h_marked_attachment_form_on_profile_window Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τu, hτu, unmarked⟩ := h_unmarked_cycle_attachment_profiles Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τa τu, lt_min hτa hτu, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hpo
  obtain ⟨F, hF, Lf, forms⟩ := forms τe hτe (hτe₀.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst hpo
  obtain ⟨U, hU, Lu, unmarked⟩ := unmarked τe hτe (hτe₀.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨D, hD, Lq, qr⟩ :=
    h_marked_kernel_ratio_profile δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨E₀, hE₀, Le, errors⟩ := h_volume_marked_evolution_error_bound δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨B₀, hB₀, Lm, moments⟩ := h_stopped_normalized_volume_moments 3 δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, -, Ct, -, W, hW, Ca, -, Lw, hScaleWindow⟩ :=
    h_stopped_scale_window 1 1 zero_le_one one_pos δ M c₀ K K' hc₀ hc₀₁
  let E := max E₀ Cmark * Real.sqrt (2 / c₀)
  let B := max B₀ (max 1 (K' 3))
  let J := (2 * F + E + 40 * B) * D ^ 2 + 5 * D + 20 * (1 + 5 * D) +
    10 * D * (2 + 5 * D)
  let A := 128 * D ^ 2
  let Q := 2 * J + B * D ^ 2 + 3 + 2 * U
  let C := J + 2 * A + 6 * (Q + U + D)
  have hE : 0 ≤ E := mul_nonneg (hE₀.le.trans (le_max_left ..)) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := hB₀.le.trans (le_max_left ..)
  have hJ : 0 < J := by unfold J; positivity
  have hA : 0 < A := by unfold A; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hC : 0 < C := by unfold C; positivity
  let η := min 1 ((1 / (4 * W)) ^ 2)
  obtain ⟨Ls, small⟩ := Auxiliary269.exists_entryJ_small hc₀ (show 0 < η by unfold η; positivity)
  refine ⟨C, hC, max (max Lf Lq) (max (max Le Lm) (max Lu (max Lw (max Ls 1)))), ?_⟩
  intro L hL T standing β hβ hs ht d Ω H θ hf ψ Φ Y u p
  obtain ⟨hist, -, -, -, op, -, -, cyc⟩ := id standing
  have ⟨⟨hfL, hqL⟩, ⟨heL, hmL⟩, huL, hwL, hsL, hL₁⟩ :
      (Lf ≤ L ∧ Lq ≤ L) ∧ (Le ≤ L ∧ Lm ≤ L) ∧ Lu ≤ L ∧ Lw ≤ L ∧ Ls ≤ L ∧ 1 ≤ L := by
    simpa only [max_le_iff] using hL
  have cyc₀ : EntryCycleProfiles Klook 0 Cprofile Cmark Cform L := by
    intro b hb h1 h2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := cyc b hb h1 h2
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun m hm => a8 m (hm.trans (Nat.zero_le _))⟩
  obtain ⟨-, win, allb⟩ := hScaleWindow L hwL T hist
  obtain ⟨-, -, -, scale, s, hsβ, hshalf, hst⟩ := win β hβ hs ht
  rw [one_mul] at hst
  have hzero := Auxiliary269.one_le_entryS0 hL₁
  have hβhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [hzero, hs]
  obtain ⟨hb₀, -⟩ := allb β hβ hβhalf ht
  have hd : 0 < d := (Auxiliary269.stopped_facts hL₁ hβ hb₀).2.1
  have hdη : d ≤ η := (Auxiliary269.lambda_le_of_stopped hL₁ hist hβ hs ht).2.trans (small L hsL hL₁)
  obtain ⟨hd₁, hdW⟩ := le_min_iff.mp hdη
  have hΩ : 1 ≤ Ω := by
    unfold Ω
    calc
      1 = d ^ (0 : ℝ) := (Real.rpow_zero d).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  have hΩ₀ : 0 < Ω := zero_lt_one.trans_le hΩ
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith only [hd₁]))
  have hsub (b : ℝ≥0) (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have htime {b y : ℝ≥0} (hb : b ≤ y) (hy : y ≤ β) : flowTime L b ≤ flowTime L y :=
    Auxiliary269.time_mono hb (susceptibility_lt_top (hsub y hy)).ne
  have window_half (b : ℝ≥0) (hw : flowTime L β - H ≤ flowTime L b) :
      entryS0 L / 2 ≤ flowTime L b := (hshalf.trans_eq hst).trans hw
  have hβpos (b : ℝ≥0) (hb : b ≤ β) (hw : flowTime L β - H ≤ flowTime L b) :
      0 < b := NNReal.coe_pos.mp ((show (0 : ℝ) < 1 / 2 by norm_num).trans_le
        (allb b (hsub b hb) (window_half b hw) ((htime hb le_rfl).trans ht)).1)
  have hl (b : ℝ≥0) (hb : b ≤ β) (hw : flowTime L β - H ≤ flowTime L b) :
      flowLambda L b ≤ 2 * d := by
    exact (scale b hb (by rw [one_mul]; exact sub_le_comm.mp hw)).1
  obtain ⟨qwindow, -, qend⟩ := qr L hqL T hist op cyc₀ β hβ hs ht θ hf
  let r (b : ℝ) := (markedKernelHat L b.toNNReal θ).re / phi L b.toNNReal θ ^ 2
  let ω (b : ℝ≥0) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
  let S := Ω ^ 6 * d ^ (1 / 600 : ℝ) + d ^ (1 / 32 : ℝ)
  have hS : 0 ≤ S := by unfold S; positivity
  have qClose (b : ℝ≥0) (hb : b ≤ β) (hw : flowTime L β - H ≤ flowTime L b) :
      |r b - 1| ≤ 5 * D * d ^ (1 / 32 : ℝ) := by
    have hmove := Auxiliary388.q_motion hL₁ hβ (hβpos b hb hw) hb θ (B := D * Ω ^ 4 * Real.sqrt d)
      (fun y hy => (qwindow y hy.2 (hw.trans (htime hy.1 hy.2))).2)
    simp only [r, Real.toNNReal_coe] at qend ⊢
    have hmt := mul_le_mul_of_nonneg_right (sub_le_comm.mp hw)
      (by positivity : 0 ≤ D * Ω ^ 4 * Real.sqrt d)
    refine (abs_sub_le _ ((markedKernelHat L β θ).re / phi L β θ ^ 2) _).trans ?_
    rw [abs_sub_comm _ ((markedKernelHat L β θ).re / phi L β θ ^ 2)]
    linarith only [hmove.trans (hmt.trans (Auxiliary388.q_log_bound hd hd₁ hD.le)), qend]
  have hAttach (b : ℝ≥0) (hb : b ≤ β) (hw : flowTime L β - H ≤ flowTime L b) :
      |ω b - phi L b θ ^ 2| ≤ A * S := by
    have hs₀ := hβpos s hsβ hst.ge
    have hsc := hsub s hsβ
    have hsb : s ≤ b := le_of_not_gt fun h =>
      (Auxiliary808.flowTime_strict b.coe_nonneg (NNReal.coe_lt_coe.mpr h) (by simpa using hsc)
        (flowG_flowV_bounds hL₁ (hsub b hb)).1).not_ge (hst.le.trans hw)
    let a (x : ℝ) := Auxiliary388.attachTransform L θ x / phi L x.toNNReal θ ^ 2
    have hmove := Auxiliary1336.motion hL₁ hs₀ hsb (hsub b hb) (f := a) (B := 24 * d * (D ^ 2 * Ω ^ 4))
      (fun y hy => by
        have hyβ := hy.2.trans hb
        have hyw := hst.ge.trans (htime hy.1 hyβ)
        have hyc := hsub y hyβ
        have hscale := hl y hyβ hyw
        have hbl := (Auxiliary269.stopped_facts hL₁ hyc
          (allb y hyc (window_half y hyw) ((htime hyβ le_rfl).trans ht)).1).2.1
        obtain ⟨hg, _, _, hv, _⟩ := hist.1.2.2.2 y y.coe_nonneg (by simpa using hyc)
          (window_half y hyw) ((htime hyβ le_rfl).trans ht)
        have hg' : |gRate L y| ≤ 4 * flowLambda L y := by
          have h : |gRate L y / flowLambda L y| ≤ 4 := by
            rw [abs_le] at hg ⊢
            constructor <;> linarith only [hg.1, hg.2, hδ]
          rw [abs_div, abs_of_pos hbl] at h
          exact (div_le_iff₀ hbl).mp h
        have hv' (k : Auxiliary388.Freq) : (markVariance L y k).toReal ≤ flowLambda L y := by
          have hk := (le_iSup (fun k => markVariance L y k) k).trans
            ((le_add_of_nonneg_left (show 0 ≤ eta1 L y + eta2 L y from bot_le)).trans
              (by simpa only [Real.toNNReal_coe] using hv))
          simpa only [ENNReal.toReal_ofReal hbl.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
        obtain ⟨hda, hea⟩ := Auxiliary2312.ratio_slope_bound hL₁ (hβpos y hyβ hyw) hyc θ hg' hv'
        have hinv := (Auxiliary388.inverse_square hD hΩ₀ (qwindow y hyβ hyw).1).2
        exact ⟨hda, (hea.trans (mul_le_mul (mul_le_mul_of_nonneg_left hscale (by norm_num))
          hinv (by positivity) (by positivity))).trans_eq (by ring)⟩)
    have hlog := Auxiliary383.mul_log_le hd
    have hroot : Real.sqrt d ≤ 1 / (4 * W) := Real.sqrt_le_iff.mpr ⟨by positivity, hdW⟩
    have hεw : W * d * H ≤ 1 / 2 := by
      have ht := mul_le_mul_of_nonneg_left hlog hW.le
      linarith only [ht, (le_div_iff₀ (show 0 < 4 * W by positivity)).mp hroot]
    have hfreq := Auxiliary1202.scale (Auxiliary269.stopped_facts hL₁ hβ hb₀).2.2.1
      (by unfold torusFreqNorm; positivity) hf
      (scale s hsβ (by rw [one_mul, hst, sub_sub_cancel])).2.2.1 hεw
    have hex : Real.exp (-(flowTime L β - flowTime L s)) = d := by
      rw [hst, sub_sub_cancel, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / d), one_div, inv_inv]
    rw [hex] at hfreq
    have hpS := Auxiliary388.inverse_square hD hΩ₀ (qwindow s hsβ hst.ge).1
    have haS : |a s - 1| ≤ 8 * D ^ 2 * (Ω ^ 6 * d) := by
      have he := Auxiliary2312.attachment_at_start hL₁ hs₀ hsc θ (by
        have h := Auxiliary383.uRate_abs_le hL₁ hδ hist hs₀ hsc hshalf ((htime hsβ le_rfl).trans ht)
        linarith only [(abs_le.mp h).2, hl s hsβ hst.ge, hd₁])
      simp only [a, Real.toNNReal_coe]
      rw [div_sub_one (pow_ne_zero _ hpS.1.ne'), div_eq_mul_inv, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (phi L s θ ^ 2)⁻¹)]
      exact (mul_le_mul (he.trans hfreq) hpS.2 (by positivity) (by positivity)).trans_eq (by ring)
    have hmt : |a b - a s| ≤ 48 * D ^ 2 * (Ω ^ 6 * Real.sqrt d) := by
      have htimeH : flowTime L b - flowTime L s ≤ H := by linarith only [htime hb le_rfl, hst]
      refine hmove.trans ((mul_le_mul_of_nonneg_right htimeH (by positivity)).trans ?_)
      have hpow : Ω ^ 4 ≤ Ω ^ 6 := pow_le_pow_right₀ hΩ (by decide)
      calc
        _ = 24 * D ^ 2 * (Ω ^ 4 * (d * H)) := by ring
        _ ≤ 24 * D ^ 2 * (Ω ^ 6 * (2 * Real.sqrt d)) := by gcongr
        _ = _ := by ring
    obtain ⟨hφ, -⟩ := Auxiliary388.inverse_square hD hΩ₀ (qwindow b hb hw).1
    have hφ₁ := (phi_bounds hL₁ (hsub b hb) θ).2.1
    have hsq : phi L b θ ^ 2 ≤ 1 := pow_le_one₀ hφ.le hφ₁
    have he : ω b - phi L b θ ^ 2 = (a b - 1) * phi L b θ ^ 2 := by
      simp only [a, ω, Real.toNNReal_coe]
      field_simp
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg (phi L b θ))]
    refine (mul_le_of_le_one_right (abs_nonneg _) hsq).trans ((abs_sub_le (a b) (a s) 1).trans
      ((add_le_add hmt haS).trans ?_))
    have hsqrt : Real.sqrt d ≤ d ^ (1 / 600 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
    have hds : d ≤ Real.sqrt d :=
      Real.le_sqrt_of_sq_le (by simpa only [pow_two] using mul_le_of_le_one_right hd.le hd₁)
    have hlarge : Ω ^ 6 * Real.sqrt d ≤ S :=
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ 48 * D ^ 2 * S + 8 * D ^ 2 * S := add_le_add
        (mul_le_mul_of_nonneg_left hlarge (by positivity))
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hds (by positivity)).trans hlarge) (by positivity))
      _ ≤ A * S := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by unfold A; linarith only [sq_nonneg D]) hS
  have along (b : ℝ≥0) (hb : b ≤ β) (hw : flowTime L β - H ≤ flowTime L b) :
      Φ b < ⊤ ∧ |Y b| ≤ B * (D ^ 2 * Ω ^ 4) ∧ DifferentiableWithinAt ℝ Y (Set.Ici 0) b ∧
        |timeDeriv L Y b + Y b - 1 - 2 * ω b| ≤ J * S := by
    have hbc := hsub b hb
    have hbt := (htime hb le_rfl).trans ht
    have hh := window_half b hw
    have hbd := hl b hb hw
    have hbl := (Auxiliary269.stopped_facts hL₁ hbc (allb b hbc hh hbt).1).2.1
    obtain ⟨hφ, hinv⟩ := Auxiliary388.inverse_square hD hΩ₀ (qwindow b hb hw).1
    have hrate := (hist.1.2.2.2 b b.coe_nonneg (by simpa using hbc) hh hbt).2.1
    have hv : |vRate L b| ≤ 20 * d := by
      have h : |vRate L b / flowLambda L b| ≤ 10 := by
        rw [abs_le] at hrate ⊢
        constructor <;> linarith only [hrate.1, hrate.2, hδ]
      rw [abs_div, abs_of_pos hbl] at h
      linarith only [(div_le_iff₀ hbl).mp h, hbd]
    have hB₁ : (volumeMoment L b 3).toReal / (chiReal L b * zetaReal L b ^ 2) ≤ B := by
      rcases le_total (entryS0 L) (flowTime L b) with hpost | hpre
      · exact (moments L hmL T hist b hbc hpost hbt 3 (by decide) le_rfl).2.1.trans (le_max_left ..)
      · exact ((hist.2 b hbc hh hpre).2.2.2.2.2.2.2 3 (by decide)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    have hΦ : Φ b ≤ ENNReal.ofReal B := by
      have h := (Auxiliary388.moment hbc θ 2).trans (ENNReal.ofReal_le_ofReal hB₁)
      simpa only [Φ, Real.toNNReal_coe, Nat.reduceAdd] using h
    have hΦfin : Φ b < ⊤ := hΦ.trans_lt ENNReal.ofReal_lt_top
    have hY : |Y b| ≤ B * (D ^ 2 * Ω ^ 4) := by
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΦ
      rw [ENNReal.toReal_ofReal hB] at hreal
      simp only [Y, Real.toNNReal_coe, div_eq_mul_inv]
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul hreal hinv (by positivity) hB
    let X := fourierMark θ
    let Z := normalizedVolume L b
    let ZX (n : ℕ) (A : Set Auxiliary388.Site) := (Z A ^ n : ℂ) * X A
    let f₂ A := Z A ^ 2 * (finLift (attachRate L b 1) A - 1) * ‖X A‖ ^ 2
    let f₃ A := Z A * (finLift (attachRate L b 2) A - 1 - vRate L b / 3) * ‖X A‖ ^ 2
    let e := 2 * volumeBiasedReal L b f₂ + volumeBiasedReal L b f₃ +
      2 * (clusterInner L b (ZX 2) (markResidual L b θ)).re
    have he : |e| ≤ E * Real.sqrt d := by
      have hB' (x : ℝ) (hx : 0 ≤ x) (hxd : x ≤ 2 / c₀ * d) (M : ℝ)
          (hM : M ≤ max E₀ Cmark) (he : |e| ≤ M * Real.sqrt x) :
          |e| ≤ E * Real.sqrt d := by
        refine he.trans ((mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg x)).trans ?_)
        unfold E
        rw [mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ 2 / c₀)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxd) (hE₀.le.trans (le_max_left ..))
      rcases le_total (entryS0 L) (flowTime L b) with hpost | hpre
      · have he := (errors L heL T hist b hbc hpost hbt θ).2.2.2.2.2
        exact hB' _ hbl.le (hbd.trans (mul_le_mul_of_nonneg_right
          (le_div_self (by norm_num) hc₀ hc₀₁) hd.le)) _ (le_max_left ..)
          ((le_add_of_nonneg_left (abs_nonneg _)).trans he)
      · have he := ((cyc b hbc hh hpre).2.2.2.2.2.2.1 θ).2.2.2.2
        have hj := (hist.2 b hbc hh hpre).2.1
        have hxd : entryJ L ≤ 2 / c₀ * d := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc₀, mul_comm (entryJ L)]
          exact hj.trans hbd
        exact hB' _ (entryJ_pos hL₁).le hxd _ (le_max_right ..)
          ((le_add_of_nonneg_left (abs_nonneg _)).trans he)
    let I := clusterInner L b (ZX 1) (contactOperator L b (ZX 1))
    let a := F22.scalarAttachmentRatio L b θ
    have ha : a * phi L b θ ^ 2 = ω b := div_mul_cancel₀ _ (pow_ne_zero _ hφ.ne')
    have hRq : r b * phi L b θ ^ 2 = (markedKernelHat L b θ).re := by
      simp only [r, Real.toNNReal_coe, div_mul_cancel₀ _ (pow_ne_zero _ hφ.ne')]
    have hI : |I.re - a * (r b * phi L b θ ^ 2) ^ 2| ≤ F * Ω ^ 2 * d ^ (1 / 600 : ℝ) := by
      have hh := (forms L hfL T standing β hβ hs ht θ hf b hb hw).2.2
      rw [hRq, Auxiliary388.marked hL₁ hbc θ]
      have hz := (Complex.abs_re_le_norm _).trans hh
      simpa only [I, ZX, Z, X, pow_one, Auxiliary388.marked hL₁ hbc θ, Complex.ofReal_re,
        Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using hz
    obtain ⟨-, -, -, -, -, hdiff, heq⟩ := h_twice_volume_marked_ratio_flow L hL₁ b hbc θ
    have hu : timeDeriv L Y b + (1 + 2 * vRate L b) * Y b =
        (1 + vRate L b / 3) * r b + (2 * I.re + e) / phi L b θ ^ 2 := by
      calc
        _ = ((1 + vRate L b / 3) * (markedKernelHat L b θ).re + 2 * I.re + e) / phi L b θ ^ 2 := heq
        _ = _ := by
          simp only [r, Real.toNNReal_coe]
          rw [← mul_div_assoc, ← add_div]
          congr 1
          ring
    exact ⟨hΦfin, hY, hdiff, Auxiliary388.residual hd hd₁ hΩ hφ hinv hE hF.le hB hD.le
      (qClose b hb hw) (Auxiliary388.omega_bound hL₁ hbc θ) ha hI he hv hY hu⟩
  have hwinβ : flowTime L β - H ≤ flowTime L β := sub_le_self _ hH
  obtain ⟨hpβ, -⟩ := Auxiliary388.inverse_square hD hΩ₀ (qwindow β le_rfl hwinβ).1
  have hpβ₁ := (phi_bounds hL₁ hβ θ).2.1
  have huerr := (unmarked L huL T standing β hβ hs ht θ hf).2.2.1
  have hψeq : ψ θ = 1 / (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12) := Auxiliary738.psi_eq L β θ
  have hφerr : |phi L β θ - ψ θ| ≤ U * d ^ (2 / 100000 : ℝ) := by
    rw [hψeq]
    apply Auxiliary388.reciprocal_to_profile hpβ hpβ₁ (by positivity)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans huerr)
  obtain ⟨-, hYs, -, -⟩ := along s hsβ hst.ge
  have hterminal := Auxiliary388.damp_phi hL₁ (hβpos s hsβ hst.ge) hsβ hβ hd hd₁
    (mul_nonneg hJ.le hS) θ (by rw [hst, sub_sub_cancel])
    (fun b hb => (along b hb.2 (hst.ge.trans (htime hb.1 hb.2))).2.2)
  let ε := d ^ (2 / 100000 : ℝ)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hrε : d ^ (1 / 32 : ℝ) ≤ ε :=
    Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  have hSε : S ≤ 2 * ε := by
    unfold S Ω
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
    rw [two_mul]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) hrε
  have hdΩ : Ω ^ 4 * d ≤ ε := by
    unfold Ω
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add_one hd.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  have hdε : d ≤ ε := (le_mul_of_one_le_left hd.le (one_le_pow₀ hΩ)).trans hdΩ
  have hYerr : |Y β - 1 - 2 * ψ θ| ≤ Q * ε := by
    have he := abs_sub_le (Y β - 1) (2 * phi L β θ) (2 * ψ θ)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at he
    have hds : d * (|Y s| + 3) ≤ (B * D ^ 2 + 3) * ε := by
      refine (mul_le_mul_of_nonneg_left (add_le_add hYs (le_refl (3 : ℝ))) hd.le).trans ?_
      rw [show d * (B * (D ^ 2 * Ω ^ 4) + 3) = (B * D ^ 2) * (Ω ^ 4 * d) + 3 * d by ring, add_mul]
      gcongr
    refine (he.trans (add_le_add (hterminal.trans (add_le_add
      (mul_le_mul_of_nonneg_left hSε hJ.le) hds))
      (mul_le_mul_of_nonneg_left hφerr (by norm_num)))).trans_eq ?_
    unfold Q
    ring
  have hMat (n : ℕ) := Auxiliary388.matrix hβ θ hpβ n
  have hMat1 : p 1 = ((phi L β θ * r β : ℝ) : ℂ) := by
    change clusterInner L β u (fun A => (normalizedVolume L β A ^ (1 : ℕ) : ℂ) * u A) = _
    have hm := congrArg Complex.re (Auxiliary388.marked hL₁ hβ θ)
    simp only [Complex.ofReal_re] at hm
    rw [(hMat 1).2]
    congr 1
    simp only [r, Real.toNNReal_coe, pow_one, ← hm]
    field_simp [hpβ.ne']
  have hMat2 : p 2 = ((phi L β θ * Y β : ℝ) : ℂ) := by
    change clusterInner L β u (fun A => (normalizedVolume L β A ^ (2 : ℕ) : ℂ) * u A) = _
    rw [(hMat 2).2, Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun A => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    simp only [Y, Φ, Real.toNNReal_coe]
    field_simp
  have hψ₀ : 0 ≤ ψ θ := by rw [hψeq]; positivity
  have hψ₁ : ψ θ ≤ 1 := by
    rw [hψeq]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
  let D' := Q + U + D
  have hMatErr : ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ 6 * D' * ε := by
    rw [hMat1, hMat2, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    apply Auxiliary388.endpoints hpβ.le hpβ₁ hψ₀ hψ₁
    · exact qend.trans (mul_le_mul (le_refl D) hrε (by positivity) hD.le |>.trans
        (mul_le_mul_of_nonneg_right (by dsimp [D']; linarith only [hQ, hU]) hε))
    · exact hYerr.trans (mul_le_mul_of_nonneg_right (by dsimp [D']; linarith only [hD, hU]) hε)
    · exact hφerr.trans (mul_le_mul_of_nonneg_right (by dsimp [D']; linarith only [hD, hQ]) hε)
  refine ⟨fun n _ => (hMat n).1, ?_, ?_, ?_⟩
  · intro b hb hw
    obtain ⟨hfin, -, -, he⟩ := along b hb hw
    have ha := hAttach b hb hw
    refine ⟨hfin, ?_⟩
    have h := abs_add_le (timeDeriv L Y b + Y b - 1 - 2 * ω b) (2 * (ω b - phi L b θ ^ 2))
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h
    change _ ≤ C * S
    calc
      _ ≤ J * S + 2 * (A * S) := by
        rw [show timeDeriv L Y b + Y b - 1 - 2 * ω b + 2 * (ω b - phi L b θ ^ 2) =
          timeDeriv L Y b + Y b - 1 - 2 * phi L b θ ^ 2 by ring] at h
        exact h.trans (add_le_add he (mul_le_mul_of_nonneg_left ha (by norm_num)))
      _ ≤ C * S := by
        rw [← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hQ, hD, hU]) hS
  · exact hYerr.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith only [hJ, hA, hD, hU, hQ]) hε)
  · exact hMatErr.trans (mul_le_mul_of_nonneg_right (by unfold C D'; linarith only [hJ, hA]) hε)

end Z6
