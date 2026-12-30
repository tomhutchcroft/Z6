module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.EntryStanding
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.ScalarFourierProfileComparison
import Z6.Proofs.RootedTestRefinedTreeNormAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Estimates for integrating powers of unmarked blocks

The profile and its error are integrated on the wide ball. On the complement two factors are
bounded by the Hilbert–Schmidt square.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2115
namespace UnmarkedRunFrequencyIntegral

private abbrev Freq := UnitAddTorus (Fin 6)

private noncomputable abbrev blockNorm (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1))

private theorem unit_ball_iff (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) ≤ 1 ↔ x ≤ 1 := by
  constructor
  · intro hx
    have h := pow_le_pow_left' hx 2
    simpa only [Auxiliary120.half_sq, one_pow] using h
  · intro hx
    simpa only [ENNReal.one_rpow] using
      (ENNReal.rpow_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 2))

private theorem profile_norm_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) {e : ℝ} (he : 0 ≤ e)
    (hprofile : F22.operatorProfileError L β θ ≤ ENNReal.ofReal e) :
    blockNorm L β θ ≤ ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2 + e) := by
  let p : Auxiliary386.Point L := (⟨β, hb, hβ⟩, θ)
  let a := F22.psiAtFrequency L β θ ^ 2
  have hn : ‖a • Auxiliary386.projOp hL p‖ ≤ a :=
    (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by
      simp [a, Auxiliary386.projOp, Auxiliary386.uVec_norm, Real.norm_of_nonneg (sq_nonneg _)])
  unfold F22.operatorProfileError at hprofile
  change F22.clusterOperatorNorm L p.1 p.2 (fun f =>
    Auxiliary386.block L p.1 f - a • markProjection L p.1 p.2 f) ≤ _ at hprofile
  rw [Auxiliary386.norm_error hL p, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff he] at hprofile
  change F22.clusterOperatorNorm L p.1 p.2 (Auxiliary386.block L p.1) ≤ _
  rw [Auxiliary386.norm_block hL p, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_le_norm_sub_add _ _).trans
    ((add_le_add hprofile hn).trans_eq (add_comm _ _)))

private theorem radius_measurable (ξ R : ℝ) :
    MeasurableSet {θ : Freq | torusFreqNorm θ * ξ ≤ R} :=
  measurableSet_le (Auxiliary386.freq_cont.measurable.mul_const _) measurable_const

private theorem ball_mass {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    {R : ℝ} (hR : 0 ≤ R) :
    nuMeasure L β {θ : Freq | torusFreqNorm θ * corrLength L β ≤ R} ≤
      ENNReal.ofReal (R ^ 6) := by
  let S := {θ : Freq | torusFreqNorm θ * corrLength L β ≤ R}
  have hfinite : volume S ≠ ⊤ := measure_ne_top _ _
  have hmass := Auxiliary269.ball_volume_le hξ hR
  rw [nuMeasure, smul_apply, smul_eq_mul]
  change ENNReal.ofReal (corrLength L β ^ 6) * volume S ≤ _
  rw [← ENNReal.ofReal_toReal hfinite, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ corrLength L β ^ 6 * (R / (Real.pi * corrLength L β)) ^ 6 := by
      exact mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (R / Real.pi) ^ 6 := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ R ^ 6 := pow_le_pow_left₀ (by positivity)
      (div_le_self hR (by linarith [Real.pi_gt_three])) _

private theorem gain_of_scale {q : ℕ} (hq : 352 ≤ q)
    {g d c : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hc : 0 < c)
    (hg : c * d ^ (0.287 : ℝ) ≤ g) :
    g ^ (-(4 : ℤ)) * d ^ (((q : ℝ) - 2) / 288) ≤ (c ^ 4)⁻¹ := by
  have hg₀ : 0 < g := lt_of_lt_of_le (by positivity) hg
  have he : (0.287 : ℝ) * 4 ≤ ((q : ℝ) - 2) / 288 := by
    have hq' : (352 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [zpow_neg]
  change (g ^ (4 : ℕ))⁻¹ * d ^ (((q : ℝ) - 2) / 288) ≤ _
  calc
    _ ≤ ((c * d ^ (0.287 : ℝ)) ^ 4)⁻¹ * d ^ (((q : ℝ) - 2) / 288) :=
      mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hg 4)) (by positivity)
    _ ≤ ((c * d ^ (0.287 : ℝ)) ^ 4)⁻¹ * d ^ ((0.287 : ℝ) * 4) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ he) (by positivity)
    _ = (c ^ 4)⁻¹ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hd.le (0.287 : ℝ) 4, Nat.cast_ofNat]
      field_simp [ne_of_gt hc, ne_of_gt (Real.rpow_pos_of_pos hd ((0.287 : ℝ) * 4))]

private theorem profile_power_integral {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    {q : ℕ} (hq : 2 ≤ q) :
    (∫⁻ θ, ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ q ∂nuMeasure L β) ≤
      ENNReal.ofReal ((576 * 216 : ℝ) ^ 2) := by
  let ξ := corrLength L β
  let P := Auxiliary344.profile ξ (-2)
  have hnorm := Auxiliary344.profile_norm ξ (-2) 2 hξ (by norm_num) (by norm_num)
  norm_num at hnorm
  have hn : eLpNorm P 2 (nuMeasure L β) ≤ ENNReal.ofReal 216 := by
    rw [eLpNorm_nuMeasure hξ]
    refine (mul_le_mul_right hnorm _).trans_eq ?_
    have hξ3 : ENNReal.ofReal (ξ ^ 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    simp only [ENNReal.toReal_ofNat, show 6 * (2 : ℝ)⁻¹ = 3 by norm_num, Real.rpow_ofNat]
    change ENNReal.ofReal (ξ ^ 3) * (216 * ENNReal.ofReal (ξ ^ 3)⁻¹) = _
    rw [ENNReal.ofReal_inv_of_pos (show 0 < ξ ^ 3 by positivity), mul_left_comm,
      ENNReal.mul_inv_cancel hξ3 ENNReal.ofReal_ne_top, mul_one]
    norm_num
  have hmeas := (Auxiliary344.continuous_profile ξ (-2) hξ.le).aestronglyMeasurable
    (μ := nuMeasure L β)
  have he' := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hmeas
  have he : eLpNorm P 2 (nuMeasure L β) ^ 2 =
      ∫⁻ θ, ‖P θ‖ₑ ^ 2 ∂nuMeasure L β := by simpa only [ENNReal.rpow_two,
        NNReal.coe_ofNat, ENNReal.coe_ofNat] using he'
  have hP : (∫⁻ θ, ‖P θ‖ₑ ^ 2 ∂nuMeasure L β) ≤ ENNReal.ofReal 216 ^ 2 :=
    he ▸ pow_le_pow_left' hn 2
  calc
    _ ≤ ∫⁻ θ, ENNReal.ofReal 576 ^ 2 * ‖P θ‖ₑ ^ 2 ∂nuMeasure L β := by
      apply lintegral_mono
      intro θ
      let r := torusFreqNorm θ * ξ
      have hr : 0 ≤ r := by unfold r torusFreqNorm; positivity
      have hinv : F22.psiAtFrequency L β θ = (1 + r ^ 2 / 12)⁻¹ := Auxiliary460.psi_eq r
      have hψ : 0 ≤ F22.psiAtFrequency L β θ := by rw [hinv]; positivity
      have hψ₁ : F22.psiAtFrequency L β θ ≤ 1 := by
        rw [hinv]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
      have hbase : F22.psiAtFrequency L β θ ≤ 24 * (1 + r)⁻¹ ^ 2 := by
        rw [hinv, inv_pow]
        have h := (div_le_div_iff₀ (by positivity : 0 < 1 + r ^ 2 / 12)
          (by positivity : 0 < (1 + r) ^ 2)).mpr
          (show 1 * (1 + r) ^ 2 ≤ 24 * (1 + r ^ 2 / 12) by nlinarith [sq_nonneg (r - 1)])
        simpa only [div_eq_mul_inv, one_mul] using h
      have hrad : F22.psiAtFrequency L β θ ^ 2 ≤ 576 * P θ := by
        apply (pow_le_pow_left₀ hψ hbase 2).trans
        have h := Auxiliary344.radial_le_profile ξ (-2) hξ.le (by norm_num) θ
        rw [show (-2 + (-2) : ℝ) = -4 by norm_num, Real.rpow_neg (by positivity),
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
        convert mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 576 by norm_num) using 1
        rw [mul_pow, ← pow_mul, ← inv_pow]
        norm_num [r]
      have he : ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hψ hψ₁)
      refine (pow_le_pow_right_of_le_one' he hq).trans ?_
      change _ ≤ ENNReal.ofReal 576 ^ 2 * ‖(Auxiliary344.profile ξ (-2) θ)‖ₑ ^ 2
      rw [Real.eNorm_eq_ofReal (Auxiliary344.profile_nonneg ξ (-2) hξ.le θ), ← mul_pow,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hrad) 2
    _ = ENNReal.ofReal 576 ^ 2 * (∫⁻ θ, ‖P θ‖ₑ ^ 2 ∂nuMeasure L β) :=
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal ((576 * 216 : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_mul (by norm_num), mul_pow]
      exact mul_le_mul_right hP _

private theorem kernel_enorm {L : ℕ} {β : ℝ≥0} (θ : Freq) (A C : Auxiliary77.Shape)
    (s t : Fin 6 → ℤ) :
    ‖Auxiliary77.kernel L β θ (Auxiliary77.shift A s) (Auxiliary77.shift C t)‖ₑ = ‖Auxiliary77.kernel L β θ A C‖ₑ := by
  simp only [Auxiliary77.kernel_translate, ← ofReal_norm, norm_mul, Auxiliary77.phase_norm, one_mul]

private theorem hs_square_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    (∑' A : Auxiliary77.Shape, ∑' C : Auxiliary77.Shape,
      ENNReal.ofReal (Auxiliary386.w L β A * Auxiliary386.w L β C) * ‖Auxiliary77.kernel L β θ A C‖ₑ ^ 2) =
    volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun C =>
      ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
        markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z))) /
        ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2)) := by
  let w := Auxiliary386.w L β
  let J := Auxiliary77.kernel L β θ
  let H := fun (A C : Finset (Fin 6 → ℤ)) =>
    ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
      markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z))) /
      ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2
  have hJ (A C : Auxiliary77.Shape) : H A.1 C.1 = ‖J A C‖ₑ ^ 2 := by
    have hshift (z : Fin 6 → ℤ) : (Auxiliary77.shift C z).1 = C.1.image (· + z) := by
      simp [Auxiliary77.shift, Finset.map_eq_image]
    unfold H J Auxiliary77.kernel
    simp_rw [← hshift, Auxiliary120.contact_eq]
    rw [div_eq_inv_mul]
  have hrow (A : Auxiliary77.Shape) :
      (∑' C, ENNReal.ofReal (w C) * ‖J A C‖ₑ ^ 2) =
        volumeBiased L β (finLift (H A.1)) := by
    have hrep (C : Auxiliary77.Shape) : finLift (H A.1) (Auxiliary77.rep Auxiliary120.anchor C).1 =
        finLift (H A.1) C.1 := by
      simp only [finLift_coe, hJ]
      dsimp only [J, Auxiliary77.rep]
      simpa only [Auxiliary77.shift_zero] using congrArg (· ^ (2 : ℕ))
        (kernel_enorm (L := L) (β := β) θ A C 0 (-Auxiliary120.anchor C))
    simpa only [finLift_coe, hJ] using
      Auxiliary120.volumeBiased_shape hβ (a := Auxiliary120.anchor) (finLift (H A.1)) hrep
  change (∑' A, ∑' C, ENNReal.ofReal (w A * w C) * ‖J A C‖ₑ ^ 2) =
    volumeBiased L β (finLift fun A => volumeBiased L β (finLift (H A)))
  have hrep (A : Auxiliary77.Shape) :
      finLift (fun A => volumeBiased L β (finLift (H A))) (Auxiliary77.rep Auxiliary120.anchor A).1 =
      finLift (fun A => volumeBiased L β (finLift (H A))) A.1 := by
    simp only [finLift_coe, ← hrow]
    apply tsum_congr
    intro C
    dsimp only [J, Auxiliary77.rep]
    simpa only [Auxiliary77.shift_zero] using congrArg (fun x => ENNReal.ofReal (w C) * x ^ (2 : ℕ))
      (kernel_enorm (L := L) (β := β) θ A C (-Auxiliary120.anchor A) 0)
  have hm (A C : Auxiliary77.Shape) :
      ENNReal.ofReal (w A * w C) = ENNReal.ofReal (w A) * ENNReal.ofReal (w C) :=
    ENNReal.ofReal_mul (Auxiliary386.w_nonneg L β A)
  simp_rw [hm, mul_assoc, ENNReal.tsum_mul_left, hrow]
  simpa only [finLift_coe] using Auxiliary120.volumeBiased_shape hβ (a := Auxiliary120.anchor) _ hrep

private theorem block_vector_square_le {L : ℕ} (hL : 1 ≤ L) (p : Auxiliary386.Point L)
    (f : clusterHilbert L p.1 p.2) (hf : Auxiliary386.size p f.1 ≤ 1) :
    volumeBiased L p.1 (fun A => ‖Auxiliary386.block L p.1 f.1 A‖ₑ ^ 2) ≤
      ∑' A : Auxiliary77.Shape, ∑' C : Auxiliary77.Shape, ENNReal.ofReal (Auxiliary386.w L p.1 A * Auxiliary386.w L p.1 C) *
        ‖Auxiliary77.kernel L p.1 p.2 A C‖ₑ ^ 2 := by
  let w := Auxiliary386.w L p.1
  let J := Auxiliary77.kernel L p.1 p.2
  have hs := Auxiliary386.front_sq (p := p) f
  have hfn : Auxiliary120.square w (fun A : Auxiliary77.Shape => f.1 A.1) ≤ 1 := by
    rw [Auxiliary120.square, Auxiliary386.energy_eq (p := p) (fun A z => Auxiliary120.eval_shift f.2.1 A z)]
    exact (unit_ball_iff _).mp hf
  have he := Auxiliary386.energy_eq (p := p) (Auxiliary386.block_moves hL p f.2.1 hs)
  rw [← he]
  simp_rw [← Auxiliary386.block_shape_eq hL p f.2.1 hs]
  exact Auxiliary120.hs_apply w (Auxiliary386.w_nonneg L p.1) J _ hfn

private theorem hs_square_le {L : ℕ} (hL : 1 ≤ L) (p : Auxiliary386.Point L) :
    blockNorm L p.1 p.2 ^ 2 ≤ ∑' A : Auxiliary77.Shape, ∑' C : Auxiliary77.Shape,
      ENNReal.ofReal (Auxiliary386.w L p.1 A * Auxiliary386.w L p.1 C) * ‖Auxiliary77.kernel L p.1 p.2 A C‖ₑ ^ 2 := by
  let K := fun (f : clusterHilbert L p.1 p.2) (_ : Auxiliary386.size p f.1 ≤ 1) =>
    Auxiliary386.size p (Auxiliary386.block L p.1 f.1)
  change (⨆ (f : clusterHilbert L p.1 p.2) (hf : Auxiliary386.size p f.1 ≤ 1), K f hf) ^ 2 ≤ _
  rw [← ENNReal.rpow_two, ENNReal.iSup_rpow_of_pos (by norm_num)]
  refine iSup_le fun f => ?_
  rw [ENNReal.iSup_rpow_of_pos (by norm_num)]
  refine iSup_le fun hf => ?_
  change (Auxiliary386.size p (Auxiliary386.block L p.1 f.1)) ^ (2 : ℝ) ≤ _
  rw [ENNReal.rpow_two, Auxiliary386.size, Auxiliary120.half_sq]
  exact block_vector_square_le hL p f hf

private theorem inside_bound {L : ℕ} {β : ℝ≥0} {θ : Freq} {d A : ℝ} {q : ℕ}
    (hA : 0 < A)
    (h : blockNorm L β θ ≤ ENNReal.ofReal (A * d ^ (1 / 288 : ℝ)) ∨
      blockNorm L β θ ^ q ≤ ENNReal.ofReal A ^ q *
        ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2) :
    blockNorm L β θ ^ q ≤ ENNReal.ofReal A ^ q *
      (ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2 +
       ENNReal.ofReal (d ^ (1 / 288 : ℝ)) ^ q) := by
  rcases h with h | h
  · refine (pow_le_pow_left' h q).trans ?_
    rw [ENNReal.ofReal_mul hA.le, mul_pow]
    exact mul_le_mul_right le_add_self _
  · exact h.trans (mul_le_mul_right le_self_add _)

private theorem inside_integral {L : ℕ} {β : ℝ≥0}
    (hξ : 0 < corrLength L β) {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A)
    {q : ℕ} (op : Freq → ℝ≥0∞)
    (hpoint : ∀ θ, torusFreqNorm θ * corrLength L β ≤ d ^ (-1 / 128 : ℝ) →
      op θ ^ q ≤ ENNReal.ofReal A ^ q *
        (ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2 +
         ENNReal.ofReal (d ^ (1 / 288 : ℝ)) ^ q)) :
    (∫⁻ θ in {θ | torusFreqNorm θ * corrLength L β ≤ d ^ (-1 / 128 : ℝ)},
      op θ ^ q ∂nuMeasure L β) ≤
      ENNReal.ofReal (A ^ q * ((576 * 216 : ℝ) ^ 2 + d ^ ((q : ℝ) / 288 - 6 / 128))) := by
  let R := d ^ (-1 / 128 : ℝ)
  let S := {θ : Freq | torusFreqNorm θ * corrLength L β ≤ R}
  let ν := nuMeasure L β
  let f := fun θ => ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2
  let b := ENNReal.ofReal (d ^ (1 / 288 : ℝ)) ^ q
  have hf : Measurable f := by
    have he (θ : Freq) : F22.psiAtFrequency L β θ =
        (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)⁻¹ := Auxiliary460.psi_eq _
    unfold f
    simp_rw [he]
    exact (((Auxiliary386.freq_cont.measurable.mul_const _).pow_const (2 : ℕ)).div_const 12
      |>.const_add 1 |>.inv |>.pow_const (2 : ℕ) |>.ennreal_ofReal).pow_const (2 : ℕ)
  have hc : ENNReal.ofReal A ^ q ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ θ in S, ENNReal.ofReal A ^ q * (f θ + b) ∂ν := by
      exact setLIntegral_mono' (radius_measurable _ _) hpoint
    _ = ENNReal.ofReal A ^ q * ((∫⁻ θ in S, f θ ∂ν) + b * ν S) := by
      rw [lintegral_const_mul' _ _ hc, lintegral_add_left hf, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal A ^ q * (ENNReal.ofReal ((576 * 216 : ℝ) ^ 2) +
        b * ENNReal.ofReal (R ^ 6)) := by
      apply mul_le_mul_right
      exact add_le_add ((setLIntegral_le_lintegral _ _).trans (profile_power_integral hξ (le_refl 2)))
        (mul_le_mul_right (ball_mass hξ (by positivity)) _)
    _ = _ := by
      unfold b
      have hp : (d ^ (1 / 288 : ℝ)) ^ q * R ^ 6 = d ^ ((q : ℝ) / 288 - 6 / 128) := by
        unfold R
        rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
        congr 1
        push_cast
        ring
      rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), hp,
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private theorem outside_integral {L : ℕ} {β : ℝ≥0} {q : ℕ} (hq : 2 ≤ q)
    {d g D E : ℝ} (hd : 0 < d) (hE : 0 ≤ E)
    (op H : Freq → ℝ≥0∞)
    (hpoint : ∀ θ, d ^ (-1 / 128 : ℝ) < torusFreqNorm θ * corrLength L β →
      op θ ≤ ENNReal.ofReal (E * d ^ (1 / 288 : ℝ)))
    (hsq : ∀ θ, op θ ^ 2 ≤ H θ)
    (hhs : (∫⁻ θ, H θ ∂nuMeasure L β) ≤ ENNReal.ofReal (D / g ^ 4)) :
    (∫⁻ θ in {θ | torusFreqNorm θ * corrLength L β ≤ d ^ (-1 / 128 : ℝ)}ᶜ,
      op θ ^ q ∂nuMeasure L β) ≤
      ENNReal.ofReal (D * E ^ (q - 2) * g ^ (-(4 : ℤ)) * d ^ (((q : ℝ) - 2) / 288)) := by
  let S := {θ : Freq | torusFreqNorm θ * corrLength L β ≤ d ^ (-1 / 128 : ℝ)}
  let ν := nuMeasure L β
  let b := ENNReal.ofReal (E * d ^ (1 / 288 : ℝ)) ^ (q - 2)
  have hb : b ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ θ in Sᶜ, b * H θ ∂ν := by
      refine setLIntegral_mono' (radius_measurable _ _).compl fun θ hθ => ?_
      have hθ' : d ^ (-1 / 128 : ℝ) < torusFreqNorm θ * corrLength L β := lt_of_not_ge hθ
      rw [← Nat.sub_add_cancel hq, pow_add]
      exact mul_le_mul' (pow_le_pow_left' (hpoint θ hθ') _) (hsq θ)
    _ = b * (∫⁻ θ in Sᶜ, H θ ∂ν) := lintegral_const_mul' b H hb
    _ ≤ b * ENNReal.ofReal (D / g ^ 4) :=
      mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hhs) _
    _ = _ := by
      unfold b
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow, ← Real.rpow_mul_natCast hd.le, Nat.cast_sub hq, zpow_neg]
      change E ^ (q - 2) * d ^ (1 / 288 * ((q : ℝ) - 2)) * (D / g ^ 4) =
        D * E ^ (q - 2) * (g ^ 4)⁻¹ * d ^ (((q : ℝ) - 2) / 288)
      rw [show (1 / 288 : ℝ) * ((q : ℝ) - 2) = ((q : ℝ) - 2) / 288 by ring]
      simp only [div_eq_mul_inv]
      ac_rfl

/-- Integrate the two pointwise frequency estimates, keeping the exact power of
the coupling on each region. The lower bound on G controls the tail uniformly. -/
private theorem run_integral_from_frequency_bounds (q : ℕ) (hq : 352 ≤ q)
    (A E D c : ℝ) (hA : 0 < A) (hE : 0 < E) (hD : 0 < D) (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), C * (c ^ 4)⁻¹ ≤ C' ∧ ∀ {L : ℕ} {β : ℝ≥0},
      1 ≤ L → 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
      0 < corrLength L β → 0 < flowLambda L β → flowLambda L β ≤ 1 →
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β →
      (∀ θ, torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-1 / 128 : ℝ) →
        blockNorm L β θ ≤ ENNReal.ofReal (A * flowLambda L β ^ (1 / 288 : ℝ)) ∨
        blockNorm L β θ ^ q ≤ ENNReal.ofReal A ^ q *
          ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2) →
      (∀ θ, flowLambda L β ^ (-1 / 128 : ℝ) < torusFreqNorm θ * corrLength L β →
        blockNorm L β θ ≤ ENNReal.ofReal (E * flowLambda L β ^ (1 / 288 : ℝ))) →
      (let hsB θ := volumeBiased L β (finLift fun U => volumeBiased L β (finLift fun V =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) U (V.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * U.card * V.card : ℝ) : ℂ)‖ₑ ^ 2))
       (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal (D / flowG L β ^ 4)) →
      let G := flowG L β
      let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun U => ‖v U‖ₑ ^ 2)
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
        (sq (B v.val)) ^ (1 / 2 : ℝ)
      let lam := flowLambda L β
      let ball := {θ | torusFreqNorm θ * corrLength L β ≤ lam ^ (-1 / 128 : ℝ)}
      let ν := nuMeasure L β
      let h := fun θ => op θ ^ q
      (∫⁻ θ in ball, h θ ∂ν) ≤ ENNReal.ofReal (C * (1 + lam ^ ((q : ℝ) / 288 - 6 / 128))) ∧
      (∫⁻ θ in ballᶜ, h θ ∂ν) ≤ ENNReal.ofReal (C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288)) ∧
      C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288) ≤ C' ∧
      (∫⁻ θ, h θ ∂ν) ≤ ENNReal.ofReal C' := by
  let P := (576 * 216 : ℝ) ^ 2
  let U := A ^ q * (P + 1)
  let V := D * E ^ (q - 2)
  let C := U + V
  let C' := C * 2 + C * (c ^ 4)⁻¹
  have hU : 0 < U := by dsimp only [U, P]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hC : 0 < C := add_pos hU hV
  refine ⟨C, hC, C', by dsimp only [C']; positivity, le_add_of_nonneg_left (by positivity), ?_⟩
  intro L β hL hb hβ hξ hd hd₁ hg hwide htail hhs G sq B op lam ball ν h
  have hq₂ : 2 ≤ q := by omega
  have hop (θ : Freq) : op θ = blockNorm L β θ := by
    unfold op blockNorm F22.clusterOperatorNorm
    congr with f
    exact iSup_congr_Prop (unit_ball_iff (sq f.1)).symm fun _ => rfl
  have hnear := inside_integral (q := q) hξ hd hA.le op fun θ hθ => by
    rw [hop]
    exact inside_bound hA (hwide θ hθ)
  have hfar := outside_integral hq₂ hd hE.le op _
    (fun θ hθ => (hop θ).symm ▸ htail θ hθ) (fun θ => by
      rw [hop θ]
      let p : Auxiliary386.Point L := (⟨β, hb, hβ⟩, θ)
      exact (hs_square_le hL p).trans_eq (hs_square_eq hβ θ)) hhs
  have hnear' : (∫⁻ θ in ball, h θ ∂ν) ≤
      ENNReal.ofReal (C * (1 + lam ^ ((q : ℝ) / 288 - 6 / 128))) := by
    refine hnear.trans (ENNReal.ofReal_le_ofReal ?_)
    let x := lam ^ ((q : ℝ) / 288 - 6 / 128)
    change A ^ q * (P + x) ≤ C * (1 + x)
    have hx : 0 ≤ x := by unfold x; positivity
    calc
      _ ≤ A ^ q * ((P + 1) * (1 + x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg (show 0 ≤ P by unfold P; positivity) hx]
      _ = U * (1 + x) := by unfold U; ring
      _ ≤ C * (1 + x) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV.le) (by positivity)
  have hfar' : (∫⁻ θ in ballᶜ, h θ ∂ν) ≤
      ENNReal.ofReal (C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288)) := by
    refine hfar.trans (ENNReal.ofReal_le_ofReal ?_)
    change V * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288) ≤ _
    gcongr
    exact le_add_of_nonneg_left hU.le
  have hgain : C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288) ≤ C * (c ^ 4)⁻¹ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (gain_of_scale hq hd hd₁ hc hg) hC.le
  have hexp : 0 ≤ (q : ℝ) / 288 - 6 / 128 := by
    have hq' : (352 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hnearLe : C * (1 + lam ^ ((q : ℝ) / 288 - 6 / 128)) ≤ C * 2 :=
    mul_le_mul_of_nonneg_left (show 1 + _ ≤ (2 : ℝ) by
      linarith only [Real.rpow_le_one hd.le hd₁ hexp]) hC.le
  refine ⟨hnear', hfar', hgain.trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  rw [← lintegral_add_compl h (radius_measurable _ _)]
  calc
    _ ≤ ENNReal.ofReal (C * 2) + ENNReal.ofReal (C * (c ^ 4)⁻¹) :=
      add_le_add (hnear'.trans (ENNReal.ofReal_le_ofReal hnearLe))
        (hfar'.trans (ENNReal.ofReal_le_ofReal hgain))
    _ = ENNReal.ofReal C' := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem of_profile {L : ℕ} {β : ℝ≥0} {θ : Freq} {q : ℕ}
    {A B : ℝ} (hq : 352 ≤ q) (hd : 0 < flowLambda L β) (hA : 0 < A)
    (hB : 2 * (1 + A) ≤ B)
    (h : blockNorm L β θ ≤ ENNReal.ofReal
      (F22.psiAtFrequency L β θ ^ 2 + A * flowLambda L β ^ (1 / 288 : ℝ))) :
    blockNorm L β θ ≤ ENNReal.ofReal (B * flowLambda L β ^ (1 / 288 : ℝ)) ∨
    blockNorm L β θ ^ q ≤ ENNReal.ofReal B ^ q *
      ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2 := by
  let x := flowLambda L β ^ (1 / 288 : ℝ)
  let y := F22.psiAtFrequency L β θ ^ 2
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := sq_nonneg _
  rcases le_total y (A * x) with hxy | hxy
  · left
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change y + A * x ≤ B * x
    nlinarith [mul_le_mul_of_nonneg_right hB hx]
  · right
    have hy₁ : ENNReal.ofReal y ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      unfold y F22.psiAtFrequency
      rw [Auxiliary460.psi_eq]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
    have hu : blockNorm L β θ ≤ ENNReal.ofReal (B * y) := by
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change y + A * x ≤ B * y
      nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ B by linarith) hy]
    refine (pow_le_pow_left' hu q).trans ?_
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ B), mul_pow]
    exact mul_le_mul_right (pow_le_pow_right_of_le_one' hy₁ (by omega : 2 ≤ q)) _

end UnmarkedRunFrequencyIntegral
end Auxiliary2115
end Z6
