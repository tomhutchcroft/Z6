module

public import Z6.Defs.Entry
public import Z6.Defs.Sec8
import Z6.Analysis.Interpolation
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Assembly.PhiBounds
import Z6.Evolution.ContactoperatorSelfAdjoint
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MomentGenerator
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Proofs.SpatialMassFirstDerivative
import Z6.Proofs.SpatialMomentFlow
import Z6.Spatial.AttachmentSquareCurvature
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Spatial.CurvatureIdentity
import Z6.Spatial.MarkProfileAttachmentRepresentation
import Z6.Spatial.MarkProfileDerivativeBoundsAux

/-! # Pointwise spatial estimates during the variance transient -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary612

theorem eta1_at_zero {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : markVariance L β 0 = eta1 L β :=
  (mark_residual_and_kernel_identities_of_inputs
    (fun _ hl _ hb => attachment_normalization hl hb)
    (fun _ _ hb => fourier_mark_norm hb) hL hβ 0).2.2.1

theorem transient_moment_bounds (M : ℝ) (hM : 0 < M) :
    ∃ S > (0 : ℝ), ∀ {L : ℕ} (_hL : 1 ≤ L) {β : ℝ≥0}
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (_hG : 1 / 2 ≤ flowG L β),
      twoPointMoment L β 4 ≤ M * (entryQJ L * chiReal L β) ^ 2 →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) ∧
        sigmaMoment L β 4 ≤ S * (entryQJ L * chiReal L β) ^ 2 := by
  obtain ⟨c, _, hc, _, params⟩ := entry_parameters.2
  let Jc := (6 / c) ^ 2
  let S := 2 * (72 * M + 64 * Jc)
  have hJc : 0 ≤ Jc := sq_nonneg _
  refine ⟨S, by dsimp [S]; positivity, ?_⟩
  intro L hL β hβ hG hμ
  let τ := twoPoint L β
  let J : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z)
  let χ := chiReal L β
  let q := entryQJ L
  let G := flowG L β
  let X := ENNReal.ofReal χ
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβr
  have hχ₁ := one_le_chiReal hβr
  have hGpos : 0 < G := by linarith
  have hqlo : c * (L : ℝ) ^ 2 ≤ q := (params L hL).1
  have hq : 0 ≤ q := (by positivity : 0 ≤ c * (L : ℝ) ^ 2).trans hqlo
  have hX : ∑' z, τ z = X := by
    change (∑' z, twoPoint L β z) = ENNReal.ofReal (chiReal L β)
    rw [tsum_twoPoint, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hJmass : ∑' z, J z = 1 := by
    dsimp only [J]
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
  have hJmom : Auxiliary523.mom 2 J ≤ ENNReal.ofReal (Jc * q ^ 2) := by
    unfold Auxiliary523.mom
    rw [← mul_one (a := ENNReal.ofReal (Jc * q ^ 2)), ← hJmass, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    dsimp [J]
    rw [interaction_eq_ite]
    split_ifs with hz
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      change ‖latticeEuclid z‖ ^ 4 ≤ Jc * q ^ 2
      have hw : ‖latticeEuclid z‖ ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
        rw [Auxiliary519.wsq]
        calc
          _ ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
            have hi : |(z i : ℝ)| ≤ L := by exact_mod_cast hz.2 i
            exact sq_le_sq' (neg_le_of_abs_le hi) (le_of_abs_le hi)
          _ = _ := by simp
      have hq' : (L : ℝ) ^ 2 ≤ q / c := (le_div_iff₀ hc).2 (by linarith only [hqlo, mul_comm c ((L : ℝ)^2)])
      have hw' : ‖latticeEuclid z‖ ^ 2 ≤ (6 / c) * q := by linarith only [hw, hq', show 6 * (q / c) = 6 / c * q by ring]
      calc
        _ = (‖latticeEuclid z‖ ^ 2) ^ 2 := by ring
        _ ≤ ((6 / c) * q) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hw' 2
        _ = _ := by dsimp only [Jc]; ring
    · simp
  have hμfin := Auxiliary103.twoPoint_weighted hL hβ 4
  have hμsummable : Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) := by
    have ht := ENNReal.summable_toReal hμfin.ne
    simpa only [Auxiliary103.radial, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L β _)] using ht
  have hτμ (z) : τ z = X * ENNReal.ofReal (normalizedTwoPoint L β z) := by
    have hfin : τ z ≠ ⊤ := ne_top_of_le_ne_top (susceptibility_lt_top hβ).ne
      ((le_tsum τ z).trans_eq (tsum_twoPoint L β))
    rw [← ENNReal.ofReal_mul hχ.le]
    have he : χ * normalizedTwoPoint L β z = (τ z).toReal := by
      unfold normalizedTwoPoint
      exact mul_div_cancel₀ _ hχ.ne'
    rw [he, ENNReal.ofReal_toReal hfin]
  have hτmom : Auxiliary523.mom 2 τ ≤ ENNReal.ofReal (χ * (M * (q * χ) ^ 2)) := by
    have he : Auxiliary523.mom 2 τ = X * ENNReal.ofReal (twoPointMoment L β 4) := by
      unfold Auxiliary523.mom Auxiliary523.wt twoPointMoment
      rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (normalizedTwoPoint_nonneg L β z)) hμsummable, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      rw [hτμ, ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
      ac_rfl
    rw [he, ENNReal.ofReal_mul hχ.le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hμ) _
  let joined := (τ ⋆ᵣ₊ J) ⋆ᵣ₊ τ
  have hjoin (z) : joined z = ∑' a, ∑' d, τ a * J d * τ (z-a-d) := by
    rw [show joined = (τ ⋆ᵣ₊ J) ⋆ᵣ₊ τ from rfl, Auxiliary523.conv_assoc, Auxiliary523.conv_eq]
    apply tsum_congr
    intro x
    rw [Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun d => by simp only [mul_assoc]
  have hconv := Auxiliary523.mom_conv_le 2 (by decide) le_rfl τ J
  rw [hX, hJmass, mul_one] at hconv
  have hconv' := Auxiliary523.mom_conv_le 2 (by decide) le_rfl (τ ⋆ᵣ₊ J) τ
  rw [Auxiliary523.tsum_conv, hX, hJmass, mul_one] at hconv'
  have hB : Auxiliary523.mom 2 joined ≤
      ENNReal.ofReal ((72 * M + 64 * Jc) * q ^ 2 * χ ^ 4) := by
    calc
      _ ≤ 8 * (8 * (ENNReal.ofReal (χ * (M * (q * χ) ^ 2)) *
        1 + X * ENNReal.ofReal (Jc * q ^ 2)) * X + X *
        ENNReal.ofReal (χ * (M * (q * χ) ^ 2))) := by
          refine hconv'.trans ?_
          rw [mul_one]
          gcongr
          exact hconv.trans (by gcongr)
      _ = ENNReal.ofReal (8 * (8 * (χ * (M * (q * χ) ^ 2) + χ * (Jc * q ^ 2)) *
        χ + χ * (χ * (M * (q * χ) ^ 2)) )) := by
          rw [mul_one]
          dsimp only [X]
          repeat' first
          | rw [ENNReal.ofReal_mul (by positivity)]
          | rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          simp only [ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        calc
          _ = 72 * M * q ^ 2 * χ ^ 4 + 64 * Jc * q ^ 2 * χ ^ 2 := by ring
          _ ≤ 72 * M * q ^ 2 * χ ^ 4 + 64 * Jc * q ^ 2 * χ ^ 4 := by
            exact add_le_add_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hχ₁ (show 2 ≤ 4 by decide))
              (show 0 ≤ 64 * Jc * q ^ 2 by positivity)) _
          _ = _ := by ring)
  have hfin : Auxiliary523.mom 2 joined < ⊤ := hB.trans_lt ENNReal.ofReal_lt_top
  let f : (Fin 6 → ℤ) → ℝ := fun z => (Auxiliary523.wt 2 z * joined z).toReal
  have hfs : Summable f := ENNReal.summable_toReal hfin.ne
  have hχG : 0 ≤ G * χ ^ 2 := by positivity
  have hderiv (z) :
      0 ≤ derivWithin (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) (Ici 0) β ∧
      derivWithin (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) (Ici 0) β ≤ (joined z).toReal := by
    have hd := (Auxiliary825.twoPoint_derivative hL hβ z).derivWithin
      (uniqueDiffOn_Ici 0 β β.coe_nonneg)
    have hf : joined z < ⊤ := by
      have hm : (∑' x, (τ ⋆ᵣ₊ J) x) = X := by
        rw [Auxiliary523.tsum_conv, hX, hJmass, mul_one]
      refine (le_tsum joined z).trans_lt ?_
      change (∑' x, ((τ ⋆ᵣ₊ J) ⋆ᵣ₊ τ) x) < ⊤
      rw [Auxiliary523.tsum_conv, hm, hX]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [hd]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hf.ne (by
      rw [hjoin]
      exact Auxiliary825.joining_upper hβ z)⟩
  have hterm (z) : ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z ≤ f z / (G * χ ^ 2) := by
    unfold sigmaLaw
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      simpa only [f, Auxiliary523.wt, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _)]
        using mul_le_mul_of_nonneg_left (hderiv z).2 (pow_nonneg (norm_nonneg _) 4)) hχG
  have hsum := Summable.of_nonneg_of_le (fun z => mul_nonneg (by positivity)
    (div_nonneg (hderiv z).1 hχG : 0 ≤ sigmaLaw L β z))
    hterm (hfs.div_const _)
  refine ⟨hsum, ?_⟩
  have hreal : ∑' z, f z ≤ (72 * M + 64 * Jc) * q ^ 2 * χ ^ 4 := by
    rw [← ENNReal.tsum_toReal_eq (fun z =>
      ((le_tsum (fun z => Auxiliary523.wt 2 z * joined z) z).trans_lt hfin).ne)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hB
  calc
    _ ≤ (∑' z, f z) / (G * χ ^ 2) := by
      rw [← tsum_div_const]
      exact hsum.tsum_le_tsum hterm (hfs.div_const _)
    _ ≤ ((72 * M + 64 * Jc) * q ^ 2 * χ ^ 4) / (G * χ ^ 2) :=
      div_le_div_of_nonneg_right hreal (by positivity)
    _ ≤ S * (q * χ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc
        _ = (S * (q * χ) ^ 2) * ((1/2) * χ ^ 2) := by dsimp only [S]; ring
        _ ≤ _ := by gcongr

private abbrev generator {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :=
  moment_generator_of_inputs.{0}
    (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
    (fun _ hl _ hb => attachment_normalization hl hb)
    box_truncation (fun _ hl _ hb => subcritical_uniform_integrability hl hb) hL hβ

private abbrev self_adjoint (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
    (hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
    (hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤) :=
  contactOperator_self_adjoint_of_inputs (fun _ hl _ hb => generator hl hb)
    (fun l b A x _ hE => cluster_conditioning_indep l b A x hE) hL hβ θ f g hf hg hf2 hg2

private abbrev spatial_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :=
  spatial_moment_flow_of_inputs box_truncation
    (fun _ hl _ hb => subcritical_uniform_integrability hl hb) hL hβ0 hβ p

private theorem profile_formula {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    phi L β θ * (markVariance L β θ).toReal =
      phi L β θ * (volumeBiased L β fun K =>
        (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2).toReal -
        ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ)).re ^ 2 := by
  refine mark_profile_attachment_representation_of_inputs
    (fun _ _ hb θ => fourier_mark_norm hb θ) ?_ ?_ hβ θ
  · exact fun _ _ hb φ => sigma_transform_eq_rayleigh_of_inputs.{0}
      self_adjoint (fun _ _ hc ψ => fourier_mark_norm hc ψ)
      (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
      box_truncation subcritical_uniform_integrability hb φ
  · exact fun _ hL _ hb φ => mark_residual_and_kernel_identities_of_inputs
      (fun _ hl _ hc => attachment_normalization hl hc)
      (fun _ _ hc ψ => fourier_mark_norm hc ψ) hL hb φ

open Auxiliary103

private abbrev LatticeSite := Fin 6 → ℤ

private theorem axis_phase {L : ℕ} {b : ℝ≥0} (hξ : 0 < corrLength L b)
    (w : ℝ) (z : LatticeSite) :
    mFourier z (axisFrequency L b w) =
      Complex.exp ((w : ℂ) * ((((z 0 : ℤ) : ℝ) / corrLength L b : ℝ) : ℂ) * Complex.I) := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, axisFrequency]
  rw [Finset.prod_eq_single (0 : Fin 6)]
  · simp only [Pi.single_eq_same, fourier_coe_apply, Complex.ofReal_one, div_one,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hξ' : (corrLength L b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    field_simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem axis_coord_bound (z : LatticeSite) :
    |((z 0 : ℤ) : ℝ)| ≤ ‖latticeEuclid z‖ := by
  simpa only [latticeEuclid, PiLp.toLp_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (latticeEuclid z) (0 : Fin 6)

private theorem axial_fourier_bounds {ι : Type*} [Countable ι] {L : ℕ} {b : ℝ≥0}
    (hξ : 0 < corrLength L b) (z : ι → LatticeSite) (q : ι → ℝ≥0∞)
    (hq : ∀ j : ℕ, (∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i) < ⊤) :
    let f := fun w : ℝ => (∑' i, (q i).toReal • mFourier (z i) (axisFrequency L b w)).re
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ∀ j : ℕ, ∀ w : ℝ, |iteratedDeriv j f w| ≤
        (∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i).toReal / corrLength L b ^ j := by
  let ξ := corrLength L b
  let a (i : ι) : ℝ := ((z i 0 : ℤ) : ℝ) / ξ
  let μ := Measure.sum fun i => q i • Measure.dirac (a i)
  have hq0 : (∑' i, q i) < ⊤ := by simpa using hq 0
  have hqi (i : ι) : q i ≠ ⊤ := ((le_tsum q i).trans_lt hq0).ne
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, smul_apply, Measure.dirac_apply_of_mem
      (mem_univ _), smul_eq_mul, mul_one]
    exact hq0⟩
  have hmoment (j : ℕ) : (∫⁻ x, ENNReal.ofReal (‖x‖^j) ∂μ) ≤
      ENNReal.ofReal ((ξ^j)⁻¹) * ∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i := by
    rw [show μ = Measure.sum (fun i => q i • Measure.dirac (a i)) by rfl, lintegral_sum_measure,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [mul_comm (q i), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (ξ^j)⁻¹)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hξ, div_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (axis_coord_bound _) _)
      (inv_nonneg.mpr (pow_nonneg hξ.le _))
  have hLp (j : ℕ) : MemLp id j μ := by
    have hmeas : AEStronglyMeasurable (id : ℝ → ℝ) μ := continuous_id.aestronglyMeasurable
    rcases j.eq_zero_or_pos with rfl | hj
    · simpa only [Nat.cast_zero] using (memLp_zero_iff_aestronglyMeasurable.mpr hmeas)
    · apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by exact_mod_cast hj.ne') (by simp) hmeas).2
      simpa only [id_eq, ENNReal.toReal_natCast, ENNReal.rpow_natCast, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _)] using
        (hmoment j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hq j))
  have hsum (w : ℝ) : (∑' i, (q i).toReal • mFourier (z i) (axisFrequency L b w)) =
      charFun μ w := by
    rw [charFun_apply_real]
    change _ = ∫ x, Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I)
      ∂Measure.sum (fun i => q i • Measure.dirac (a i))
    have hz (x : ℝ) : ‖Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    have hqa : Summable fun i => (q i).toReal * ‖Complex.exp ((w : ℂ) * (a i : ℂ) * Complex.I)‖ := by
      simpa only [hz, mul_one] using (ENNReal.summable_toReal hq0.ne)
    rw [integral_sum_dirac_eq_tsum (f := fun x : ℝ => Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I))
      hqi hqa]
    exact tsum_congr fun i => by rw [axis_phase hξ]
  dsimp only
  simp_rw [hsum]
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (charFun μ) := contDiff_charFun' hLp
  refine ⟨Complex.reCLM.contDiff.comp hc, fun j w => ?_⟩
  have hr :
      iteratedDeriv j (fun w => (charFun μ w).re) w = (iteratedDeriv j (charFun μ) w).re := by
    simp only [iteratedDeriv]
    have h := Complex.reCLM.iteratedFDeriv_comp_left (x := w) hc.contDiffAt (i := j) (by simp)
    exact congrArg (fun k => k (fun _ => (1 : ℝ))) h
  rw [hr]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [iteratedDeriv_charFun (hLp j), norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  have hle :
      ‖∫ x, (x : ℂ)^j * Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I) ∂μ‖ₑ ≤
        ENNReal.ofReal ((ξ^j)⁻¹) * ∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun x => ?_).trans (hmoment j))
    rw [← ofReal_norm, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [← ofReal_norm] at hle
  have ht : ENNReal.ofReal ((ξ^j)⁻¹) * ∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hq j).ne
  have hreal := (ENNReal.ofReal_le_iff_le_toReal ht).mp hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr
    (pow_nonneg (show 0 ≤ ξ from hξ.le) j))] at hreal
  simpa only [ξ, div_eq_mul_inv, mul_comm] using hreal

private theorem derivative_mul_bound {m j : ℕ} {f g : ℝ → ℝ} {a b w : ℝ}
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) (hg : ContDiff ℝ (m : WithTop ℕ∞) g)
    (hj : j ≤ m) (ha : ∀ i ≤ m, |iteratedDeriv i f w| ≤ a)
    (hb : ∀ i ≤ m, |iteratedDeriv i g w| ≤ b) :
    |iteratedDeriv j (fun x => f x * g x) w| ≤ (2 : ℝ)^j * (a*b) := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by exact_mod_cast hj)).contDiffAt
    (hg.of_le (by exact_mod_cast hj)).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), ((j.choose i : ℝ) * (a*b)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' : i ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha i hi') (hb (j-i) (by omega)) (abs_nonneg _)
          ((abs_nonneg _).trans (ha i hi'))) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; norm_num

private theorem moment_real (q : LatticeSite → ℝ) (hq : ∀ z, 0 ≤ q z) (j : ℕ) :
    (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * ENNReal.ofReal (q z)).toReal =
      ∑' z, ‖latticeEuclid z‖ ^ j * q z := by
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact tsum_congr fun z => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal (hq z)]

private theorem moments_at_most {ξ : ℝ} (hξ : 0 < ξ) {q : LatticeSite → ℝ≥0∞}
    (hmass : (∑' z, q z) = 1) {j m : ℕ} (hj : j ≤ m)
    (hfin : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ m) * q z) < ⊤) :
    (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * q z).toReal / ξ^j ≤
      1 + (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ m) * q z).toReal / ξ^m := by
  let S (p : ℕ) := ∑' z, ENNReal.ofReal ((‖latticeEuclid z‖ / ξ)^p) * q z
  have hp (p : ℕ) : S p =
      ENNReal.ofReal ((ξ^p)⁻¹) * ∑' z, ENNReal.ofReal (‖latticeEuclid z‖^p) * q z := by
    dsimp only [S]
    simp_rw [div_pow, div_eq_inv_mul, ENNReal.ofReal_mul
      (inv_nonneg.mpr (pow_nonneg hξ.le p)), mul_assoc, ENNReal.tsum_mul_left]
  have ht (p : ℕ) : (S p).toReal =
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ p) * q z).toReal / ξ^p := by
    rw [hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hξ.le p)),
      div_eq_mul_inv, mul_comm]
  have hb (r : ℝ) (hr : 0 ≤ r) : r^j ≤ 1 + r^m := by
    by_cases h : r ≤ 1
    · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (pow_nonneg hr _))
    · exact (pow_le_pow_right₀ (le_of_not_ge h) hj).trans (le_add_of_nonneg_left zero_le_one)
  have hle : S j ≤ 1 + S m := by
    unfold S
    refine (tsum_le_tsum fun z => mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (hb _ (div_nonneg (norm_nonneg _) hξ.le))) (q z)).trans_eq ?_
    simp_rw [ENNReal.ofReal_add zero_le_one (pow_nonneg (div_nonneg (norm_nonneg _) hξ.le) _),
      ENNReal.ofReal_one, add_mul, one_mul, tsum_add, hmass]
  have hm : S m ≠ ⊤ := by
    rw [hp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hm⟩) hle
  rw [ENNReal.toReal_add ENNReal.one_ne_top hm, ENNReal.toReal_one, ht, ht] at he
  exact he

private theorem profile_fourth {C₀ : ℝ} (hC₀ : 0 < C₀) {L : ℕ} (hL₁ : 1 ≤ L) {βt : ℝ≥0}
    (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L βt)
    (hGlo : 1 / 2 ≤ flowG L βt)
    (hμ4 : twoPointMoment L βt 4 ≤ C₀ * corrLength L βt ^ 4)
    (hσ4 : sigmaMoment L βt 4 ≤ C₀ * corrLength L βt ^ 4) :
    ContDiff ℝ 4 (markProfileF L βt) ∧
    ∀ w, |iteratedDeriv 4 (markProfileF L βt) w| ≤ 528 * (1 + C₀) ^ 2 := by
  let m : ℕ := 4
  let B := 1 + C₀
  have hmean := (attachment_normalization hL₁ hβ).2.2.2.1
  have hG : 0 < flowG L βt := by linarith
  have hG₁ := Auxiliary103.flowG_le_one hL₁ hβ hG hmean
  let ξ := corrLength L βt
  let G := flowG L βt
  let fφ : ℝ → ℝ := fun w => phi L βt (axisFrequency L βt w)
  let fω : ℝ → ℝ := fun w => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re
  let fK : ℝ → ℝ := fun w => (volumeBiased L βt fun A =>
    (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) A‖₊ : ℝ≥0∞)^2).toReal
  have hF : markProfileF L βt = fun w => fφ w * fK w - fω w ^ 2 := by
    funext w
    exact profile_formula hβ (axisFrequency L βt w)
  have hμ (j : ℕ) := twoPoint_weighted hL₁ hβ j
  have hσ (j : ℕ) := sigma_radial_lt_top hL₁ hβ hG hmean j
  have hμMoment (j : ℕ) : (∑' z, radial j z * ENNReal.ofReal (normalizedTwoPoint L βt z)).toReal =
      twoPointMoment L βt j := moment_real _ (normalizedTwoPoint_nonneg L βt) j
  have hσMoment (j : ℕ) : (∑' z, radial j z * ENNReal.ofReal (sigmaLaw L βt z)).toReal =
      sigmaMoment L βt j := moment_real _ (sigma_nonneg hL₁ hβ hG hmean) j
  simp only [radial] at hμMoment hσMoment
  have hμmass : (∑' z, ENNReal.ofReal (normalizedTwoPoint L βt z)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L βt)
      (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have hσmass := sigma_mass hL₁ hβ hG hmean
  have hσ_nn (j : ℕ) : 0 ≤ sigmaMoment L βt j := by
    rw [← hσMoment]
    exact ENNReal.toReal_nonneg
  have hBoth (j : ℕ) (hj : j ≤ m) :
      twoPointMoment L βt j / ξ^j ≤ B ∧ sigmaMoment L βt j / ξ^j ≤ B := by
    have hμj := moments_at_most hξ hμmass hj (hμ m)
    have hσj := moments_at_most hξ hσmass hj (hσ m)
    rw [hμMoment, hμMoment] at hμj
    rw [hσMoment, hσMoment] at hσj
    exact ⟨hμj.trans (add_le_add_right ((div_le_iff₀ (pow_pos hξ _)).2 hμ4) 1),
      hσj.trans (add_le_add_right ((div_le_iff₀ (pow_pos hξ _)).2 hσ4) 1)⟩
  have hφRaw := axial_fourier_bounds hξ (id : LatticeSite → LatticeSite)
    (fun z => ENNReal.ofReal (normalizedTwoPoint L βt z)) (fun j => hμ j)
  have hωRaw := axial_fourier_bounds hξ (id : LatticeSite → LatticeSite)
    (fun z => ENNReal.ofReal (sigmaLaw L βt z)) (fun j => hσ j)
  have hφ' : fφ = fun w => (∑' z, (ENNReal.ofReal (normalizedTwoPoint L βt z)).toReal •
      mFourier (id z) (axisFrequency L βt w)).re := by
    funext w
    simp only [fφ, phi, phiHat, ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L βt _),
      Complex.real_smul, smul_eq_mul, id_eq]
  have hω' : fω = fun w => (∑' z, (ENNReal.ofReal (sigmaLaw L βt z)).toReal •
      mFourier (id z) (axisFrequency L βt w)).re := by
    funext w
    simp only [fω, ENNReal.toReal_ofReal (sigma_nonneg hL₁ hβ hG hmean _),
      Complex.real_smul, smul_eq_mul, id_eq]
  dsimp only at hφRaw hωRaw
  rw [← hφ'] at hφRaw
  rw [← hω'] at hωRaw
  have hKBound j := square_radial_le hL₁ hβ hG hmean j
  have hKFin (j : ℕ) :
      (∑' p, radial j (p.2.1-p.2.2) * squareWeight L βt p) < ⊤ :=
    (hKBound j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hσ j))
  have hKRaw := axial_fourier_bounds hξ (fun p : Finset LatticeSite × (LatticeSite × LatticeSite) =>
    p.2.1-p.2.2) (squareWeight L βt) hKFin
  have hK' : fK = fun w => (∑' p, (squareWeight L βt p).toReal •
      mFourier (p.2.1-p.2.2) (axisFrequency L βt w)).re := by
    funext w
    exact square_series hL₁ hβ hG hmean (axisFrequency L βt w)
  dsimp only at hKRaw
  rw [← hK'] at hKRaw
  have hφD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fφ w| ≤ twoPointMoment L βt j / ξ^j := by
    rw [← hμMoment]
    exact hφRaw.2 j w
  have hωD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fω w| ≤ sigmaMoment L βt j / ξ^j := by
    rw [← hσMoment]
    exact hωRaw.2 j w
  have hKD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fK w| ≤ (2 : ℝ)^j * sigmaMoment L βt j / (G * ξ^j) := by
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hσ j).ne) (hKBound j)
    simp only [radial] at hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (by positivity) hG.le), hσMoment] at hb
    calc
      _ ≤ _ := (hKRaw.2 j w).trans (div_le_div_of_nonneg_right hb (pow_nonneg hξ.le _))
      _ = _ := by dsimp only [G, ξ]; ring
  have hφC : ContDiff ℝ (m : WithTop ℕ∞) fφ := hφRaw.1.of_le (by simp)
  have hωC : ContDiff ℝ (m : WithTop ℕ∞) fω := hωRaw.1.of_le (by simp)
  have hKC : ContDiff ℝ (m : WithTop ℕ∞) fK := hKRaw.1.of_le (by simp)
  have hFC : ContDiff ℝ (m : WithTop ℕ∞) (markProfileF L βt) := by
    rw [hF]
    exact (hφC.mul hKC).sub (hωC.pow 2)

  refine ⟨hFC, ?_⟩
  intro w
  let j := m
  have hjm : j ≤ m := le_rfl
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hφU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fφ w| ≤ B :=
    (hφD i w).trans (hBoth i hi).1
  have hωU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fω w| ≤ B :=
    (hωD i w).trans (hBoth i hi).2
  have hKU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fK w| ≤ (2 : ℝ)^m * B / G := by
    calc
      _ ≤ (2 : ℝ)^i * sigmaMoment L βt i / (G * ξ^i) := hKD i w
      _ = ((2 : ℝ)^i * (sigmaMoment L βt i / ξ^i)) / G := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) hi) (hBoth i hi).2
        (div_nonneg (hσ_nn i) (pow_nonneg hξ.le _)) (by positivity)) hG.le
  have hprod := derivative_mul_bound hφC hKC hjm hφU hKU
  have hsq : |iteratedDeriv j (fun x => fω x ^ 2) w| ≤ (2 : ℝ)^j * (B*B) := by
    simpa only [pow_two] using derivative_mul_bound hωC hωC hjm hωU hωU
  have hωG : B * B ≤ B * B / G := (le_div_iff₀ hG).2
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hG₁ (mul_nonneg hB hB))
  rw [hF, iteratedDeriv_fun_sub ((hφC.mul hKC).of_le (by exact_mod_cast hjm)).contDiffAt
    ((hωC.pow 2).of_le (by exact_mod_cast hjm)).contDiffAt]
  calc
    _ ≤ (2 : ℝ)^j * (B * ((2 : ℝ)^m * B / G)) + (2 : ℝ)^j * (B*B) :=
      (abs_sub _ _).trans (add_le_add hprod hsq)
    _ ≤ (2 : ℝ)^j * (B * ((2 : ℝ)^m * B / (1/2))) + (2 : ℝ)^j * (B*B) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hGlo) hB) (by positivity)) _
    _ = 528 * (1 + C₀)^2 := by dsimp only [B, j, m]; ring

theorem gamma_transient (D B : ℝ) (hD : 0 < D) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {L : ℕ} (_hL : 1 ≤ L) {β : ℝ≥0} (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      1 / 2 ≤ flowG L β →
      twoPointMoment L β 4 ≤ D * corrLength L β ^ 4 →
      sigmaMoment L β 4 ≤ D * corrLength L β ^ 4 →
      entryJ L * entryR L ^ 4 ≤ 1 →
      (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (B * entryJ L ^ 2 * entryR L ^ 2) →
      |4 * clusterAverageReal L β (finLift fun A =>
          ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
            ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2)| /
        (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β) ≤ C * entryJ L * entryR L := by
  obtain ⟨CI, interp⟩ := interpolation_bound (m := 2) (by decide)
  let K : ℝ := 528 * (1 + D) ^ 2
  let C := 1 + 12 * |CI| * (B + Real.sqrt B * Real.sqrt K) + 2 * B
  refine ⟨C, by dsimp [C, K]; positivity, ?_⟩
  intro L hL β hβ0 hβ hG hμ hσ hsmall hA
  let j := entryJ L
  let R := entryR L
  let y := j * R
  have hj : 0 < j := entryJ_pos hL
  have hR : 1 ≤ R := one_le_entryR hL
  have hy : 0 < y := mul_pos hj (zero_lt_one.trans_le hR)
  have hy₁ : y ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hj.le) hsmall
    simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by decide)
  let e := B * y ^ 2
  have he : 0 ≤ e := by positivity
  have heA : (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal e := by
    convert hA using 2
    dsimp [e, y, j, R]
    ring
  have hvariance (θ) : (markVariance L β θ).toReal ≤ e :=
    ENNReal.toReal_le_of_le_ofReal he ((le_iSup (markVariance L β) θ).trans heA)
  have heta : (eta1 L β).toReal ≤ e := by
    rw [← eta1_at_zero hL hβ]
    exact hvariance 0
  have hξ := Auxiliary92.corrLength_pos hL (NNReal.coe_pos.mpr hβ0) hβ
  obtain ⟨hcont, hfour⟩ := profile_fourth hD hL hβ hξ hG hμ hσ
  have hF (w : ℝ) : ‖markProfileF L β w‖ ≤ e := by
    obtain ⟨hp, hp₁, _, _⟩ := phi_bounds hL hβ (axisFrequency L β w)
    rw [Real.norm_eq_abs, markProfileF, abs_of_nonneg (mul_nonneg hp ENNReal.toReal_nonneg)]
    exact (mul_le_mul_of_nonneg_right hp₁ ENNReal.toReal_nonneg).trans
      (by simpa only [one_mul] using hvariance (axisFrequency L β w))
  have hfun := interp ℝ (markProfileF L β) e K (by simpa using hcont.contDiffOn)
    (fun t _ => hF t) (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        hcont.contDiffAt ht, Real.norm_eq_abs]
      exact hfour t)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (hcont.of_le (by norm_num)).contDiffAt (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num),
    Real.norm_eq_abs] at hfun
  norm_num at hfun
  have hpoly : e ≤ B * y := by
    dsimp only [e]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hy₁ hy.le).trans_eq (mul_one y)) hB.le
  have hsqrt : Real.sqrt e = Real.sqrt B * y := by
    rw [show e = B * y ^ 2 from rfl, Real.sqrt_mul hB.le, Real.sqrt_sq hy.le]
  have hderiv : |iteratedDeriv 2 (markProfileF L β) 0| ≤
      |CI| * (B + Real.sqrt B * Real.sqrt K) * y := by
    refine hfun.trans ?_
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsqrt]
    calc
      _ ≤ |CI| * (e + Real.sqrt B * y * Real.sqrt K) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |CI| * (B * y + Real.sqrt B * y * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hpoly _) (abs_nonneg _)
      _ = _ := by ring
  have hid := curvature_identity_of_inputs
    (fun _ hl _ hb₀ hb => attachment_square_curvature_of_inputs self_adjoint hl hb₀ hb)
    (fun _ hl _ hb => generator hl hb) (fun _ hl _ hb₀ hb p => spatial_flow hl hb₀ hb p)
    (fun _ _ hb θ => profile_formula hb θ)
    (fun _ hl _ hb => spatial_mass_first_derivative_of_inputs.{0}
      (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
      (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
      box_truncation (fun _ hl' _ hb' => subcritical_uniform_integrability hl' hb') hl hb)
    hL hβ0 hβ
  let Γ := 4 * clusterAverageReal L β (finLift fun A =>
    ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
      ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
        ‖attachFirstMoment L β A‖ ^ 2)
  let den := flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β
  have hGpos : 0 < flowG L β := by linarith
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hξ₂ : 0 < xiSqReal L β := by rw [← corrLength_sq]; positivity
  have hden : 0 < den := by dsimp only [den]; positivity
  rw [show 2 * flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β = 2 * den by
    dsimp only [den]; ring] at hid
  change -6 * iteratedDeriv 2 (markProfileF L β) 0 = (eta1 L β).toReal + Γ / (2 * den) at hid
  change |Γ| / den ≤ C * j * R
  have heq : Γ / den = -12 * iteratedDeriv 2 (markProfileF L β) 0 - 2 * (eta1 L β).toReal := by
    rw [show Γ / den = 2 * (Γ / (2 * den)) by field_simp]
    linarith only [hid]
  rw [← abs_of_nonneg hden.le, ← abs_div, heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (eta1 L β).toReal)]
  rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  calc
    _ ≤ 12 * (|CI| * (B + Real.sqrt B * Real.sqrt K) * y) + 2 * (B * y) :=
      add_le_add (mul_le_mul_of_nonneg_left hderiv (by norm_num))
        (mul_le_mul_of_nonneg_left (heta.trans hpoly) (by norm_num))
    _ ≤ C * y := by
      dsimp only [C]
      rw [add_mul, add_mul, one_mul]
      linarith only [hy]
    _ = C * j * R := (mul_assoc _ _ _).symm

end Auxiliary612
end Z6
