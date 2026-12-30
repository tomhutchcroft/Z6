module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.PhiBounds
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Bridge.Sharpness
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Bridge.Critical
import all Z6.Proofs.MarkedKernelFlowIdentity
import Z6.Assembly.BoxTruncation
import Z6.Evolution.Generator
import Z6.Foundations.UniformIntegrability
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Assembly.SigmaTransformEqRayleigh
import all Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryAux
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.ScalarProfileOnInitialHistoryAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import all Z6.Evolution.FourierResidualSlope
import all Z6.Evolution.FourierAttachmentFixedSetDerivative
import Z6.Evolution.FourierResidualEstimatesAux2

/-! # Analytic and moment identities for the marked ratio -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary388

abbrev Site := Fin 6 → ℤ

variable {L : ℕ} {b : ℝ≥0}

theorem marked (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    markedKernelHat L b θ =
      (volumeBiasedReal L b (fun A => normalizedVolume L b A * ‖fourierMark θ A‖ ^ 2) : ℂ) :=
  (mark_residual_and_kernel_identities_of_inputs
    (fun _ hl _ ht => attachment_normalization hl ht)
    (fun _ _ ht => fourier_mark_norm ht) hL hb θ).2.2.2.2.1

theorem zpos (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Set Site) :
    0 ≤ normalizedVolume L b A :=
  div_nonneg ENNReal.toReal_nonneg (Auxiliary214.zetaReal_pos' hb).le

theorem moment (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (n : ℕ) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A ^ n *
      ‖fourierMark θ A‖ ^ 2)) ≤ ENNReal.ofReal ((volumeMoment L b (n + 1)).toReal /
        (chiReal L b * zetaReal L b ^ n)) := by
  rw [← Auxiliary2967.volumeBiased_normalizedVolume_pow hb]
  apply Auxiliary214.volumeBiased_mono
  intro A
  rw [← ENNReal.ofReal_pow (zpos hb A)]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (pow_nonneg (zpos hb A) n)
    (pow_le_one₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ A)))

theorem matrix (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hφ : 0 < phi L b θ) (n : ℕ) :
    let u := normalizedMark L b θ
    let Z := normalizedVolume L b
    Integrable (fun q => conj (u q.1) * (Z q.1 ^ n : ℂ) * u q.1) (rootedLaw L b) ∧
    clusterInner L b u (fun A => (Z A ^ n : ℂ) * u A) =
      ((volumeBiasedReal L b (fun A => Z A ^ n * ‖fourierMark θ A‖ ^ 2) / phi L b θ : ℝ) : ℂ) := by
  intro u Z
  let F A := Z A ^ n * ‖fourierMark θ A‖ ^ 2
  have hF (A) : 0 ≤ F A := mul_nonneg (pow_nonneg (zpos hb A) _) (sq_nonneg _)
  have he (A) : conj (u A) * ((Z A ^ n : ℂ) * u A) = ((F A / phi L b θ : ℝ) : ℂ) := by
    have hh : (Real.sqrt (phi L b θ) : ℂ) ^ 2 = phi L b θ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hφ.le]
    simp only [u, normalizedMark, map_div₀, Complex.conj_ofReal, F,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← Complex.mul_conj', ← hh]
    ring
  constructor
  · have hf : Integrable (fun q => F q.1) (rootedLaw L b) := by
      refine ⟨(Auxiliary257.aemeasurable_rootedLaw L b _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm, Auxiliary257.lintegral_fst_rootedLaw hb (fun A => ENNReal.ofReal ‖F A‖)]
      simp_rw [Real.norm_of_nonneg (hF _)]
      exact (moment hb θ n).trans_lt ENNReal.ofReal_lt_top
    simp_rw [mul_assoc, he]
    exact (hf.div_const _).ofReal
  · unfold clusterInner
    simp_rw [he]
    rw [volumeBiasedComplex_ofReal, volumeBiasedReal, volumeBiasedReal]
    simp_rw [← mul_div_assoc, integral_div]
    rw [div_right_comm]

private theorem diff_score (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb0 : 0 < (b : ℝ)) (F : Set Site → ℝ)
    (hF : ∀ A, ‖F A‖ ≤ (Auxiliary2965.size A).toReal ^ 2) :
    DifferentiableAt ℝ (Auxiliary837.latticeScore L F) b := by
  obtain ⟨upper, hub, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hloc (n : ℕ) (ω : Bond → Bool) (x : Site) (hx : Auxiliary837.Localized n ω x) :=
    Auxiliary837.window_localized (L := L) (n := n) (fun m R y η hmargin hins => by
      classical
      have he : Auxiliary837.window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) η =
          fun e => if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (m : ℤ) then η e else false := by
        funext e
        unfold Auxiliary837.window
        simp only [Auxiliary837.mem_sites]
      rw [he]
      exact ((box_truncation L).1 m R y η hmargin).2 hins) ω x hx
  exact (Auxiliary837.box_to_lattice hL
    (fun n t ht => Auxiliary837.finite_derivative.{0} (fun _ _ _ J hJ f β hβ => merger_generator_deriv J hJ f hβ)
      L _ ((Auxiliary837.mem_sites _ 0).2 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity)) F ht)
    hloc hF hb0 (ENNReal.coe_lt_coe.mp hub) hu
    (Auxiliary837.cube_finite_of_ui ((subcritical_uniform_integrability hL hu).2.1 3))).differentiableAt

theorem diff_marked (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb0 : 0 < (b : ℝ)) (θ : UnitAddTorus (Fin 6)) :
    DifferentiableAt ℝ (fun x : ℝ => (markedKernelHat L x.toNNReal θ).re) b := by
  let F (A : Set Site) := (Auxiliary2965.size A).toReal ^ 2
  have hs : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa
  have hmass : Auxiliary837.secondMass L =ᶠ[𝓝 (b : ℝ)] Auxiliary837.latticeScore L F := by
    filter_upwards [ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hs)] with t ht
    symm
    simp_rw [Auxiliary837.latticeScore, Auxiliary837.secondMass, F, Auxiliary2965.size, ← ENNReal.toReal_pow]
    exact integral_toReal (measurable_encard_cluster.pow_const 2).aemeasurable
      (ae_lt_top (measurable_encard_cluster.pow_const 2) (volumeSecondMoment_lt_top ht).ne)
  have hm : DifferentiableAt ℝ (Auxiliary837.secondMass L) b :=
    (diff_score hL hb hb0 F (fun A => abs_of_nonneg (sq_nonneg (Auxiliary2965.size A).toReal) |>.le)).congr_of_eventuallyEq
      hmass
  have hm0 : Auxiliary837.secondMass L b ≠ 0 := by
    rw [Auxiliary837.secondMass, Real.toNNReal_coe, volumeSecondMoment_toReal_eq hb]
    exact (mul_pos (chiReal_pos hs) (Auxiliary214.zetaReal_pos' hb)).ne'
  apply ((diff_score hL hb hb0 _ (Auxiliary837.score_bound θ)).div hm hm0).congr_of_eventuallyEq
  filter_upwards [ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hs),
    Ici_mem_nhds hb0] with t ht ht0
  simpa only [Pi.div_apply, Real.coe_toNNReal t ht0] using (Auxiliary837.marked_ratio ht θ (marked hL ht θ))

theorem q_motion (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {s : ℝ≥0} (hs : 0 < s) (hsb : s ≤ b) (θ : UnitAddTorus (Fin 6)) {B : ℝ}
    (hB : ∀ y ∈ Set.Icc s b, |timeDeriv L
      (fun x => (markedKernelHat L x.toNNReal θ).re / phi L x.toNNReal θ ^ 2) y| ≤ B) :
    |(markedKernelHat L b θ).re / phi L b θ ^ 2 -
      (markedKernelHat L s θ).re / phi L s θ ^ 2| ≤
      (flowTime L b - flowTime L s) * B := by
  simpa only [Real.toNNReal_coe] using Auxiliary1336.motion hL hs hsb hb
    (f := fun x => (markedKernelHat L x.toNNReal θ).re / phi L x.toNNReal θ ^ 2)
    (fun y hy => by
      have hyc := (ENNReal.coe_le_coe.mpr hy.2).trans_lt hb
      have hy0 : 0 < (y : ℝ) := NNReal.coe_pos.mpr (hs.trans_le hy.1)
      have hp := (phi_bounds hL hyc θ).2.2
      refine ⟨?_, hB y hy⟩
      apply (diff_marked hL hyc hy0 θ).differentiableWithinAt.div
        ((phi_time_derivative_rayleigh hL hyc θ).1.pow 2)
      simpa only [Pi.pow_apply, Real.toNNReal_coe] using pow_ne_zero 2 (hp.1.trans_le hp.2).ne')

theorem phi_flow (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    DifferentiableWithinAt ℝ (fun x : ℝ => phi L x.toNNReal θ) (Set.Ici 0) b ∧
    timeDeriv L (fun x => phi L x.toNNReal θ) b =
      (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re - phi L b θ := by
  obtain ⟨hd, he⟩ := phi_time_derivative_rayleigh hL hb θ
  refine ⟨hd, ?_⟩
  rw [he, (sigma_transform_eq_rayleigh hb θ).2.1, (sigma_transform_eq_rayleigh hb θ).2.2,
    Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]
  ring

theorem omega_bound (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    |(∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re| ≤ 1 := by
  have hm := (attachment_normalization hL hb).2.2.2.1
  have hG := Auxiliary49.flowG_pos_of_mean_one hb hm
  have hn := Auxiliary103.sigma_nonneg hL hb hG hm
  have hsum := (sigma_transform_eq_rayleigh hb θ).1
  have he := Auxiliary103.sigma_mass hL hb hG hm
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum] at he
  have hmass := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (tsum_nonneg hn), ENNReal.toReal_one] at hmass
  exact (Complex.abs_re_le_norm _).trans (((Auxiliary269.fourier_facts _ hn hsum).2.2 θ).trans_eq hmass)

theorem reciprocal_to_profile {p s E : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hs : 0 ≤ s)
    (he : |p⁻¹ - 1 - s| ≤ E) : |p - 1 / (1 + s)| ≤ E := by
  have hpos : 0 < 1 + s := by positivity
  have hprod : p * (1 / (1 + s)) ≤ 1 :=
    (mul_le_of_le_one_right hp.le (div_le_one_of_le₀ (by linarith) hpos.le)).trans hp₁
  rw [show p - 1 / (1 + s) = -(p⁻¹ - 1 - s) * (p * (1 / (1 + s))) by
    field_simp; ring, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ p * (1 / (1 + s)) by positivity)]
  exact (mul_le_of_le_one_right (abs_nonneg _) hprod).trans he

theorem endpoints {p ψ r y ε : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hψ : 0 ≤ ψ) (hψ₁ : ψ ≤ 1)
    (hr : |r - 1| ≤ ε) (hy : |y - 1 - 2 * ψ| ≤ ε) (hφ : |p - ψ| ≤ ε) :
    |p * r - ψ| + |p * y - ψ * (1 + 2 * ψ)| ≤ 6 * ε := by
  have h₁ : |p * r - ψ| ≤ 2 * ε := by
    rw [show p * r - ψ = p * (r - 1) + (p - ψ) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hp, two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hp₁).trans hr) hφ
  have h₂ : |p * y - ψ * (1 + 2 * ψ)| ≤ 4 * ε := by
    rw [show p * y - ψ * (1 + 2 * ψ) =
      p * (y - 1 - 2 * ψ) + (p - ψ) * (1 + 2 * ψ) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + 2 * ψ)]
    have ht := mul_le_mul hφ (show 1 + 2 * ψ ≤ 3 by linarith) (by positivity) ((abs_nonneg _).trans hφ)
    linarith [(mul_le_of_le_one_left (abs_nonneg (y - 1 - 2 * ψ)) hp₁).trans hy]
  linarith

theorem q_log_bound {d D : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hD : 0 ≤ D) :
    Real.log (1 / d) * (D * (d ^ (-(1 / 1000000 : ℝ))) ^ 4 * Real.sqrt d) ≤
      4 * D * d ^ (1 / 32 : ℝ) := by
  have hl := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / d) (by norm_num : (0 : ℝ) < 1 / 4)
  rw [one_div d, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at hl
  rw [one_div d]
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd.le]
  calc
    _ = 4 * D * d ^ (-(1 / 4 : ℝ) + (-(1 / 1000000 : ℝ) * ↑(4 : ℕ)) + 1 / 2) := by
      rw [Real.rpow_add hd, Real.rpow_add hd]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by positivity)

theorem inverse_square {D Ω p : ℝ} (hD : 0 < D) (hΩ : 0 < Ω)
    (hp : Ω ^ (-2 : ℤ) / D ≤ p) :
    0 < p ∧ (p ^ 2)⁻¹ ≤ D ^ 2 * Ω ^ 4 := by
  rw [zpow_neg, zpow_ofNat, ← one_div, div_div] at hp
  have hp₀ : 0 < p := (by positivity : 0 < 1 / (Ω ^ 2 * D)).trans_le hp
  have hi := (one_div_le hp₀ (by positivity : 0 < Ω ^ 2 * D)).mpr hp
  rw [one_div] at hi
  refine ⟨hp₀, ?_⟩
  rw [← inv_pow, show D ^ 2 * Ω ^ 4 = (Ω ^ 2 * D) ^ 2 by ring]
  gcongr

theorem residual {R p v Y I e a ω u F E B D Ω d : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hΩ : 1 ≤ Ω)
    (hp : 0 < p) (hi : (p ^ 2)⁻¹ ≤ D ^ 2 * Ω ^ 4)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hq : |R - 1| ≤ 5 * D * d ^ (1 / 32 : ℝ)) (hω : |ω| ≤ 1)
    (ha : a * p ^ 2 = ω)
    (hI : |I - a * (R * p ^ 2) ^ 2| ≤ F * Ω ^ 2 * d ^ (1 / 600 : ℝ))
    (he : |e| ≤ E * Real.sqrt d) (hv : |v| ≤ 20 * d)
    (hY : |Y| ≤ B * (D ^ 2 * Ω ^ 4))
    (hu : u + (1 + 2 * v) * Y = (1 + v / 3) * R + (2 * I + e) / p ^ 2) :
    |u + Y - 1 - 2 * ω| ≤
      ((2 * F + E + 40 * B) * D ^ 2 + 5 * D + 20 * (1 + 5 * D) + 10 * D * (2 + 5 * D)) *
        (Ω ^ 6 * d ^ (1 / 600 : ℝ) + d ^ (1 / 32 : ℝ)) := by
  let r := d ^ (1 / 32 : ℝ)
  let s := Ω ^ 6 * d ^ (1 / 600 : ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have hrs : r ≤ 1 := Real.rpow_le_one hd.le hd₁ (by norm_num)
  have hdr : d ≤ r := by
    nth_rw 1 [← Real.rpow_one d]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  have hroot : Real.sqrt d ≤ d ^ (1 / 600 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  have hΩ' : 0 ≤ Ω := zero_le_one.trans hΩ
  have hΩ₂ : 1 ≤ Ω ^ 2 := one_le_pow₀ hΩ
  have hΩ₄ : Ω ^ 4 ≤ Ω ^ 6 := pow_le_pow_right₀ hΩ (by decide)
  have hds : d ≤ d ^ (1 / 600 : ℝ) := by
    nth_rw 1 [← Real.rpow_one d]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
  have hs : 0 ≤ s := by unfold s; positivity
  have hR : |R| ≤ 1 + 5 * D := by
    have h := abs_sub_le R 1 0
    simp only [sub_zero, abs_one] at h
    linarith only [h, hq, mul_le_of_le_one_right (show 0 ≤ 5 * D by positivity) hrs]
  have hV : |v / 3 * R| ≤ 20 * (1 + 5 * D) * r := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : 0 < (3:ℝ))]
    calc
      _ ≤ (20 * d / 3) * (1 + 5 * D) := by gcongr
      _ ≤ (20 * r) * (1 + 5 * D) :=
        mul_le_mul_of_nonneg_right ((div_le_self (by positivity) (by norm_num)).trans
          (mul_le_mul_of_nonneg_left hdr (by norm_num))) (by positivity)
      _ = _ := by ring
  have hRR : |2 * ω * (R ^ 2 - 1)| ≤ 10 * D * (2 + 5 * D) * r := by
    rw [show R ^ 2 - 1 = (R - 1) * (R + 1) by ring, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    have hr' : |R + 1| ≤ 2 + 5 * D := by
      linarith only [abs_add_le R 1, abs_one (α := ℝ), hR]
    calc
      _ ≤ (2 * 1) * ((5 * D * r) * (2 + 5 * D)) := by gcongr
      _ = _ := by ring
  have hI' : |(2 * (I - a * (R * p ^ 2) ^ 2) + e) / p ^ 2| ≤
      (2 * F + E) * D ^ 2 * s := by
    have hn : |2 * (I - a * (R * p ^ 2) ^ 2) + e| ≤
        (2 * F + E) * (Ω ^ 2 * d ^ (1 / 600 : ℝ)) := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), add_mul]
      apply add_le_add ((mul_le_mul_of_nonneg_left hI (by norm_num)).trans_eq (by ring))
      exact he.trans (mul_le_mul_of_nonneg_left
        (hroot.trans (le_mul_of_one_le_left (by positivity) hΩ₂)) hE)
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p ^ 2)⁻¹)]
    exact (mul_le_mul hn hi (by positivity) (by positivity)).trans_eq (by unfold s; ring)
  have hY' : |2 * v * Y| ≤ 40 * B * D ^ 2 * s := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    calc
      _ ≤ 2 * (20 * d) * (B * (D ^ 2 * Ω ^ 4)) := by gcongr
      _ = 40 * B * D ^ 2 * (Ω ^ 4 * d) := by ring
      _ ≤ _ := by unfold s; gcongr
  have hEq : u + Y - 1 - 2 * ω = (R - 1) + v / 3 * R + 2 * ω * (R ^ 2 - 1) +
      (2 * (I - a * (R * p ^ 2) ^ 2) + e) / p ^ 2 - 2 * v * Y := by
    rw [eq_sub_of_add_eq hu, ← ha]
    field_simp
    ring
  rw [hEq]
  refine (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hq hV)) hRR)) hI')) hY' |>.trans ?_)
  change _ ≤ _ * (s + r)
  nlinarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * F + E + 40 * B)
    (sq_nonneg D)) hr, mul_nonneg (show 0 ≤ 5 * D + 20 * (1 + 5 * D) + 10 * D * (2 + 5 * D)
      by positivity) hs]

theorem damp_phi {s : ℝ≥0} (hL : 1 ≤ L) (hs : 0 < s) (hsb : s ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {Y : ℝ → ℝ} {d B : ℝ} (hd : 0 < d)
    (hd₁ : d ≤ 1) (hB : 0 ≤ B) (θ : UnitAddTorus (Fin 6))
    (ht : flowTime L b - flowTime L s = Real.log (1 / d))
    (hf : ∀ y ∈ Set.Icc s b, DifferentiableWithinAt ℝ Y (Set.Ici 0) y ∧
      |timeDeriv L Y y + Y y - 1 -
        2 * (∑' z, (sigmaLaw L y z : ℂ) • mFourier z θ).re| ≤ B) :
    |Y b - 1 - 2 * phi L b θ| ≤ B + d * (|Y s| + 3) := by
  let p (x : ℝ) := phi L x.toNNReal θ
  let E (x : ℝ) := Real.exp (flowTime L x - flowTime L b)
  let F (x : ℝ) := E x * (Y x - 1 - 2 * p x)
  let w (x : ℝ) := flowG L x * chiReal L x
  let S (x : ℝ) := timeDeriv L Y x + Y x - 1 - 2 * (timeDeriv L p x + p x)
  have hsub (y : ℝ≥0) (hy : y ≤ b) : (y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hy).trans_lt hb
  have hder (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) b) :
      HasDerivAt F (S x * (E x * w x)) x ∧ HasDerivAt E (E x * w x) x ∧
      0 < E x * w x := by
    obtain ⟨hw, ht', hY⟩ := Auxiliary1336.clock hL hs hb Y (fun y hy => (hf y hy).1) x hx
    obtain ⟨-, -, hp⟩ := Auxiliary1336.clock hL hs hb p
      (fun y hy => (phi_flow hL (hsub y hy.2) θ).1) x hx
    have he : HasDerivAt E (E x * w x) x := (ht'.sub_const _).exp
    refine ⟨?_, he, mul_pos (Real.exp_pos _) hw⟩
    convert he.mul ((hY.sub_const 1).sub (hp.const_mul 2)) using 1
    simp only [S, w, Pi.sub_apply]
    ring
  have cmp : |F b - F s| ≤ |E b - E s| * B := by
    apply Auxiliary447.comparison (F' := fun x => S x * (E x * w x)) (E' := fun x => E x * w x)
      (NNReal.coe_le_coe.mpr hsb) (fun x hx => (hder x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hder x hx).2.1.continuousAt.continuousWithinAt)
    intro x hx
    obtain ⟨hF, hE, hpos⟩ := hder x (Set.Ioo_subset_Icc_self hx)
    refine ⟨hF, hE, hpos.ne', ?_⟩
    rw [abs_mul, mul_comm]
    let y : ℝ≥0 := ⟨x, s.coe_nonneg.trans hx.1.le⟩
    have hy : y ∈ Set.Icc s b := Set.Ioo_subset_Icc_self hx
    have he : timeDeriv L p x = (∑' z, (sigmaLaw L y z : ℂ) • mFourier z θ).re - p x := by
      simpa only [p, ← show (y : ℝ) = x from rfl, Real.toNNReal_coe] using
        (phi_flow hL (hsub y hy.2) θ).2
    unfold S
    rw [he, sub_add_cancel]
    exact mul_le_mul_of_nonneg_left (hf y hy).2 (abs_nonneg _)
  have es : E s = d := by
    unfold E
    rw [← neg_sub, ht, one_div, Real.log_inv, neg_neg, Real.exp_log hd]
  have eb : E b = 1 := by simp [E]
  have hp := phi_bounds hL (hsub s hsb) θ
  have hp₀ := hp.2.2.1.le.trans hp.2.2.2
  have pfs : |F s| ≤ d * (|Y s| + 3) := by
    dsimp only [F]
    rw [es, abs_mul, abs_of_pos hd]
    simp only [p, Real.toNNReal_coe]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have h := (abs_sub (Y s) 1)
    have h₁ : |2 * phi L s θ| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith only [hp.2.1]
    linarith only [abs_sub (Y s - 1) (2 * phi L s θ), h, h₁, abs_one (α := ℝ)]
  rw [eb, es, abs_of_nonneg (sub_nonneg.mpr hd₁)] at cmp
  have hfb : |F b| ≤ B + d * (|Y s| + 3) := by
    have hc := abs_sub_le (F b) (F s) 0
    simp only [sub_zero] at hc
    nlinarith only [hc, cmp, pfs, mul_nonneg hd.le hB]
  simpa only [F, eb, one_mul, p, Real.toNNReal_coe] using hfb

open Auxiliary875
open Set

private abbrev Shape := Finset Site
private abbrev Freq := UnitAddTorus (Fin 6)

private noncomputable abbrev amplitude (θ : Freq) (A : Shape) : ℂ :=
  ∑ z ∈ A, mFourier z θ

private noncomputable abbrev field (L : ℕ) (b : ℝ≥0) (θ : Freq) (A : Shape) : ℂ :=
  attachment L θ b A A

private noncomputable abbrev deletion (L : ℕ) (b : ℝ≥0) (θ : Freq) (A B : Shape) : ℂ :=
  field L b θ A - attachment L θ b A (A ∪ B)

private noncomputable abbrev mean (L : ℕ) (b : ℝ≥0) (f g : Shape → ℂ) : ℝ :=
  clusterAverageReal L b (finLift fun A => (conj (f A) * g A).re)

private noncomputable abbrev pairMean (L : ℕ) (b : ℝ≥0) (f : Shape → ℂ) (g : Shape → Shape → ℂ) : ℝ :=
  ∫ p, (Auxiliary876.pairing f g p).re ∂Auxiliary876.pairs L b

private noncomputable abbrev driftLoss (L : ℕ) (b : ℝ≥0) (θ : Freq) : ℝ :=
  pairMean L b (amplitude θ) (fun A B => deletion L b θ A B + 2 * deletion L b θ B A)

private theorem amplitude_shift (θ : Freq) (A : Shape) (z : Site) :
    amplitude θ (shiftShape A z) = mFourier z θ * amplitude θ A := by
  simp only [amplitude, shiftShape, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
    mFourier_add, ← Finset.sum_mul]
  rw [mul_comm]

private theorem pair_eq_mean {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f : Shape → ℂ) (g : Shape → Shape → ℂ)
    (hp : Integrable (Auxiliary876.pairing f g) (Auxiliary876.pairs L b))
    (hi : Integrable (fun ω => conj (finLift f (cluster ω 0)) *
      finLift (fun A => exterior L b A (g A)) (cluster ω 0) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)) (percolationMeasure L b)) :
    pairMean L b f g = mean L b f (fun A => exterior L b A (g A)) := by
  unfold pairMean
  have hpr := integral_re hp
  have hir := integral_re hi
  simp only [RCLike.re_to_complex] at hpr hir
  rw [hpr, Auxiliary876.pairing_integral hb _ _ hp, rootBracketComplex, ← hir]
  unfold mean clusterAverageReal
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  obtain ⟨A, hA⟩ := (hw 0).exists_finset_coe
  rw [← hA, finLift_coe, finLift_coe, finLift_coe, Complex.div_ofReal_re]

private theorem raw_attachment_deriv {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    HasDerivWithinAt (fun t : ℝ => mean L t.toNNReal (amplitude θ) (field L t.toNNReal θ))
      (2 * clusterAverageReal L b (finLift fun A => ‖field L b θ A‖ ^ 2) -
        driftLoss L b θ) (Ici 0) (b : ℝ) := by
  let F := amplitude θ
  let S := field L b θ
  let ℓ := deletion L b θ
  let D (A B : Shape) := ℓ A B + ℓ B A
  let G (A B : Shape) := attachment L θ b B (B ∪ A)
  let R (z : ℂ) (A : Shape) := S A - z * F A
  let μ := Auxiliary876.pairs L b
  let χ := susceptibility L b
  have hχ : χ ≠ ⊤ := (susceptibility_lt_top hb).ne
  have hF (A : Shape) : ‖F A‖ₑ ≤ 1 * A.card := by
    simpa only [one_mul] using sum_mark_bound θ A
  have hS (A B : Shape) : ‖attachment L θ b A B‖ₑ ≤ χ * A.card :=
    (attachment_bound hL b θ A B).trans_eq (mul_comm ..)
  have hℓ (A B : Shape) : ‖ℓ A B‖ₑ ≤ (χ + χ) * A.card := by
    rw [add_mul]
    exact (enorm_sub_le ..).trans (add_le_add (hS A A) (hS A (A ∪ B)))
  have hD (A B : Shape) (ha : A.Nonempty) (hB : B.Nonempty) :
      ‖D A B‖ₑ ≤ ((χ + χ) + (χ + χ)) * A.card * B.card := by
    calc
      _ ≤ (χ+χ) * A.card + (χ+χ) * B.card := (eNorm_add_le ..).trans (add_le_add (hℓ A B) (hℓ B A))
      _ ≤ (χ+χ) * A.card * B.card + (χ+χ) * B.card * A.card :=
        add_le_add (le_mul_of_one_le_right' (card_ge_one hB))
          (le_mul_of_one_le_right' (card_ge_one ha))
      _ = _ := by ring
  have hDR (A B : Shape) (ha : A.Nonempty) (hB : B.Nonempty) :
      ‖ℓ B A‖ₑ ≤ (χ + χ) * A.card * B.card := by
    rw [mul_right_comm]
    exact (hℓ B A).trans (le_mul_of_one_le_right' (card_ge_one ha))
  have hG (A B : Shape) (ha : A.Nonempty) (_hB : B.Nonempty) :
      ‖G A B‖ₑ ≤ χ * A.card * B.card := by
    rw [mul_right_comm]
    exact (hS B (B ∪ A)).trans (le_mul_of_one_le_right' (card_ge_one ha))
  have hfs (z : ℂ) (A : Shape) : ‖R z A‖ₑ ≤ (χ + ‖z‖ₑ) * A.card := by
    refine (enorm_sub_le ..).trans ?_
    rw [add_mul, eNorm_mul]
    exact add_le_add (hS A A) (mul_le_mul_right (sum_mark_bound θ A) _)
  have hrShift (z : ℂ) (A : Shape) (x : Site) : R z (shiftShape A x) = mFourier x θ * R z A := by
    simp only [R, S, field, attachment_shift, F, amplitude_shift]
    ring
  have hlShift (A B : Shape) (x : Site) : ℓ (shiftShape A x) (shiftShape B x) = mFourier x θ * ℓ A B := by
    have he : shiftShape A x ∪ shiftShape B x = shiftShape (A ∪ B) x := (Finset.map_union A B).symm
    simp only [ℓ, deletion, field, he, attachment_shift, mul_sub]
  have hmerge (z : ℂ) (A B : Shape) (hd : Disjoint A B) :
      R z (A ∪ B) = R z A + R z B - D A B := by
    rw [← sub_sub]
    exact Auxiliary78.merger hb θ hd z
  let ℰ (z : ℂ) (t : ℝ) :=
    clusterAverageReal L t.toNNReal (finLift fun A => ‖field L t.toNNReal θ A - z * F A‖ ^ 2)
  let K (z : ℂ) (p : Shape × Shape) :=
    (Auxiliary876.pairing (R z) (fun _ B => R z B) p).re -
      2 * (Auxiliary876.pairing (R z) D p).re + 2 * (Auxiliary876.pairing (R z) G p).re
  let c := (∫⁻ p, ‖D p.1 p.2‖ₑ ^ 2 ∂μ).toReal / 2
  have hRR (z : ℂ) := Auxiliary876.pairing_int hL hb (R z) (fun _ B => R z B) (χ + ‖z‖ₑ) (χ + ‖z‖ₑ)
      (by finiteness) (by finiteness) (hfs z) fun A B ha _ => by
        rw [mul_right_comm]
        exact (hfs z B).trans (le_mul_of_one_le_right' (card_ge_one ha))
  have hRD (z : ℂ) := Auxiliary876.pairing_int hL hb (R z) D _ _ (by finiteness) (by finiteness) (hfs z) hD
  have hRG (z : ℂ) := Auxiliary876.pairing_int hL hb (R z) G _ _ (by finiteness) hχ (hfs z) hG
  have kint (z : ℂ) : Integrable (K z) μ :=
    ((hRR z).re.sub ((hRD z).re.const_mul 2)).add ((hRG z).re.const_mul 2)
  have hℰ (z : ℂ) : HasDerivWithinAt (ℰ z) ((∫ p, K z p ∂μ) + c) (Ici 0) (b : ℝ) := by
    have h := frozen_fourier_energy_derivative hL hb θ z
      (fun q hq A => (Auxiliary78.final_operator hL hq θ A).2.2.2)
    apply h.congr_deriv
    have hi := hRR z
    have hj := hRD z
    have hk := hRG z
    have hv : Auxiliary876.Invariant (Auxiliary876.remainder (R z) D) := by
      apply Auxiliary876.remainder_inv θ _ _ (hrShift z)
      intro A B x
      simp only [D, hlShift, mul_add]
    have hopen := Auxiliary876.sym_opening hb (R z) D hv (fun A B => add_comm ..) (hmerge z)
      (Auxiliary876.delta_int hL hb (R z) _ (by finiteness) (hfs z)) hi hj
      (Auxiliary876.square_int hL hb (fun p => D p.1 p.2) _ (by finiteness) hD)
    have hmove (A : Shape) : exterior L b A (G A) = attachmentSlope L θ b A := by
      simpa only [zero_mul, sub_zero] using Auxiliary876.exterior_gain hL hb θ 0 A
    have hm := pair_eq_mean hb (R z) G hk (by
      simp_rw [hmove]
      exact product_integrable hb (R z) (attachmentSlope L θ b) (χ + ‖z‖ₑ) (3 * χ^4)
        (by finiteness) (by finiteness) 1 (hfs z) (fun A _ => by
          rw [pow_one]
          exact attachmentSlope_bound hL le_rfl hb θ A))
    dsimp only at h ⊢
    change _ + clusterAverageReal L b (finLift (fun A =>
      2 * (conj (R z A) * attachmentSlope L θ b A).re)) = _
    rw [hopen]
    have hm' : clusterAverageReal L b (finLift (fun A =>
        2 * (conj (R z A) * attachmentSlope L θ b A).re)) = 2 * pairMean L b (R z) G := by
      rw [hm]
      simp_rw [hmove]
      unfold mean clusterAverageReal
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
      obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
      rw [← hA, finLift_coe, finLift_coe]
      ring
    rw [hm']
    unfold K pairMean c μ
    simp only [← RCLike.re_to_complex]
    have hAdd := integral_add (hi.re.sub (hj.re.const_mul 2)) (hk.re.const_mul 2)
    have hSub := integral_sub hi.re (hj.re.const_mul 2)
    simp only [Pi.sub_apply] at hAdd hSub
    rw [hAdd, hSub, integral_const_mul, integral_const_mul, integral_re hi, integral_re hj]
    ring
  have swapped : pairMean L b F (fun _ B => S B) = pairMean L b S (fun _ B => F B) := by
    have h := Auxiliary876.pairing_int hL hb F (fun _ B => S B) 1 χ (by simp) hχ hF
      (fun A B ha _ => by rw [mul_right_comm]; exact (hS B B).trans (le_mul_of_one_le_right' (card_ge_one ha)))
    have hv : Auxiliary876.Invariant (fun p => (Auxiliary876.pairing F (fun _ B => S B) p).re) := by
      intro A B x
      simp only [Auxiliary876.pairing, F, amplitude_shift, S, field, attachment_shift, map_mul]
      have hm := Complex.mul_conj' (mFourier x θ)
      rw [show conj (mFourier x θ) * conj (amplitude θ A) *
          (mFourier x θ * attachment L θ b B B) =
          (mFourier x θ * conj (mFourier x θ)) * (conj (amplitude θ A) * attachment L θ b B B) by ring]
      simp only [hm, Auxiliary257.norm_mFourier_eq_one, one_pow, Complex.ofReal_one, one_mul]
    rw [pairMean, (Auxiliary876.int_swap hb _ hv h.re).2]
    apply integral_congr_ae
    filter_upwards with p
    simp only [Prod.fst_swap, Prod.snd_swap, Auxiliary876.pairing, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsquare : pairMean L b S (fun _ B => F B) =
      clusterAverageReal L b (finLift (fun A => ‖S A‖ ^ 2)) := by
    have hp := Auxiliary876.pairing_int hL hb S (fun _ B => F B) χ 1 hχ (by simp) (fun A => hS A A)
      (fun A B ha _ => by rw [mul_right_comm]; exact (hF B).trans (le_mul_of_one_le_right' (card_ge_one ha)))
    have hex (A : Shape) : exterior L b A F = S A := attachment_eq_exterior_mark hb θ A
    rw [pair_eq_mean hb S (fun _ B => F B) hp (by
      simp_rw [hex]
      exact product_integrable hb S S χ χ hχ hχ 1 (fun A => hS A A)
        (fun A _ => by rw [pow_one]; exact hS A A))]
    simp_rw [hex]
    unfold mean
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hLoss : Integrable (fun p => (Auxiliary876.pairing F
      (fun A B => ℓ A B + 2 * ℓ B A) p).re) μ := by
    apply Integrable.re (Auxiliary876.pairing_int hL hb F _ 1
      (((χ+χ)+(χ+χ)) + (χ+χ)) (by simp) (by finiteness) hF ?_)
    intro A B ha hB
    calc
      _ ≤ ‖D A B‖ₑ + ‖ℓ B A‖ₑ := by
        rw [show ℓ A B + 2 * ℓ B A = D A B + ℓ B A by unfold D; ring]
        exact eNorm_add_le ..
      _ ≤ _ := by rw [add_mul, add_mul]; exact add_le_add (hD A B ha hB) (hDR A B ha hB)
  have hpair := (Auxiliary876.pairing_int hL hb S (fun _ B => F B) χ 1 hχ (by simp)
    (fun A => hS A A) (fun A B ha _ => by
      rw [mul_right_comm]; exact (hF B).trans (le_mul_of_one_le_right' (card_ge_one ha)))).re
  have hpair' := (Auxiliary876.pairing_int hL hb F (fun _ B => S B) 1 χ (by simp) hχ hF
    (fun A B ha _ => by rw [mul_right_comm]; exact (hS B B).trans (le_mul_of_one_le_right' (card_ge_one ha)))).re
  have hdiff : (∫ p, K (-1) p ∂μ) - (∫ p, K 1 p ∂μ) =
      4 * (2 * clusterAverageReal L b (finLift fun A => ‖S A‖ ^ 2) - driftLoss L b θ) := by
    rw [← integral_sub (kint (-1)) (kint 1)]
    have h : (fun p => K (-1) p - K 1 p) = fun p =>
        2 * (Auxiliary876.pairing S (fun _ B => F B) p).re + 6 * (Auxiliary876.pairing F (fun _ B => S B) p).re -
          4 * (Auxiliary876.pairing F (fun A B => ℓ A B + 2 * ℓ B A) p).re := by
      funext p
      have hG' : G p.1 p.2 = S p.2 - ℓ p.2 p.1 := by simp only [G, S, ℓ, deletion, field]; ring
      simp only [K, Auxiliary876.pairing, R, hG', D, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
        show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
      ring
    rw [h]
    simp only [← RCLike.re_to_complex] at hLoss ⊢
    have hi := integral_sub ((hpair.const_mul 2).add (hpair'.const_mul 6)) (hLoss.const_mul 4)
    have hj := integral_add (hpair.const_mul 2) (hpair'.const_mul 6)
    simp only [Pi.add_apply] at hi
    rw [hi, hj, integral_const_mul, integral_const_mul, integral_const_mul]
    change 2 * pairMean L b S (fun _ B => F B) + 6 * pairMean L b F (fun _ B => S B) -
      4 * driftLoss L b θ = _
    rw [swapped, hsquare]
    ring
  have hfun : (fun t : ℝ => (ℰ (-1) t - ℰ 1 t) / 4) =ᶠ[𝓝[Ici 0] (b : ℝ)]
      (fun t : ℝ => mean L t.toNNReal F (field L t.toNNReal θ)) := by
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hb'))] with t ht
    unfold ℰ mean clusterAverageReal
    have he (z : ℂ) := sq_integrable ht (fun A => field L t.toNNReal θ A - z * F A)
      (susceptibility L t.toNNReal + ‖z‖ₑ) (ENNReal.add_ne_top.mpr
        ⟨(susceptibility_lt_top (show (t.toNNReal : ℝ≥0∞) < criticalIntensity L from ht)).ne, eNorm_ne_top⟩)
      (fun A => by
        refine (Auxiliary875.enorm_sub_le ..).trans ?_
        rw [add_mul, eNorm_mul]
        exact add_le_add ((attachment_bound hL _ θ A A).trans_eq (mul_comm ..))
          (mul_le_mul_right (sum_mark_bound θ A) _))
    rw [← integral_sub (he (-1)) (he 1), ← integral_div]
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite ht] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    rw [← hA, finLift_coe, finLift_coe, finLift_coe]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.neg_re, Complex.neg_im]
    ring
  have hd := ((hℰ (-1)).sub (hℰ 1)).div_const 4
  have heq : ((∫ p, K (-1) p ∂μ) + c - ((∫ p, K 1 p ∂μ) + c)) / 4 =
      2 * clusterAverageReal L b (finLift fun A => ‖S A‖ ^ 2) - driftLoss L b θ := by
    rw [add_sub_add_right_eq_sub, hdiff]
    ring
  exact (hd.congr_deriv heq).congr_of_eventuallyEq_of_mem hfun.symm b.coe_nonneg

private noncomputable abbrev attachTransform (L : ℕ) (θ : Freq) (t : ℝ) :=
  (∑' z, (sigmaLaw L t z : ℂ) • mFourier z θ).re

private theorem char_zero (x : Site) : mFourier x (0 : Freq) = 1 := by simp [mFourier]

private theorem field_eq {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : Freq) {A : Shape} (hA : A.Nonempty) :
    field L b θ A = ((flowG L b * chiReal L b * A.card : ℝ) : ℂ) *
      contactOperator L b (fourierMark θ) A := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hG := (flowG_flowV_bounds hL hb).1
  have hgc := Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero hG.ne' hχ.ne') hc)
  change attachment L θ b A A = _
  have he : attachment L θ b A A = exterior L b A (amplitude θ) :=
    (attachment_eq_exterior_mark hb θ A).symm
  rw [he, contactOperator, finLift_coe, ← mul_assoc, mul_inv_cancel₀ hgc, one_mul]
  apply integral_congr_ae
  filter_upwards [Auxiliary2966.cluster_finite_ae L hb] with ω hω
  apply tsum_congr
  intro C
  have hf := Auxiliary214.finite_of_mem_clustersOff (A := A) hω C
  obtain ⟨B, hB⟩ := hf.exists_finset_coe
  rw [← hB, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    Auxiliary214.fourierMark_coe]
  have he : (B.card : ℂ) * ((B.card : ℂ)⁻¹ * amplitude θ B) = amplitude θ B := by
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [amplitude]
    · exact mul_inv_cancel_left₀ (by exact_mod_cast hB.card_pos.ne') _
  push_cast
  change _ = (B.card : ℂ) * _ * ((B.card : ℂ)⁻¹ * amplitude θ B)
  rw [mul_right_comm, he]
  exact mul_comm ..

private theorem raw_moments {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    mean L b (amplitude θ) (field L b θ) = flowG L b * chiReal L b ^ 2 * attachTransform L θ b ∧
    clusterAverageReal L b (finLift fun A => ‖field L b θ A‖ ^ 2) =
      flowG L b ^ 2 * chiReal L b ^ 3 *
        (volumeBiased L b (fun A => (‖contactOperator L b (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2)).toReal := by
  let X := fourierMark θ
  let T := contactOperator L b X
  let a (A : Set Site) := ((A.encard : ℝ≥0∞)).toReal
  let W (ω : Bond → Bool) := (a (cluster ω 0) : ℂ) * (conj (X (cluster ω 0)) * T (cluster ω 0))
  let g := flowG L b * chiReal L b
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hg : 0 < g := mul_pos (flowG_flowV_bounds hL hb).1 hχ
  have hX (A : Shape) (hA : A.Nonempty) : amplitude θ A = (A.card : ℂ) * X A := by
    unfold X
    rw [Auxiliary214.fourierMark_coe, Complex.ofReal_natCast, mul_inv_cancel_left₀
      (by exact_mod_cast hA.card_pos.ne')]
  have hnorm : (fun ω => conj (finLift (amplitude θ) (cluster ω 0)) *
        finLift (field L b θ) (cluster ω 0) / (a (cluster ω 0) : ℂ)) =ᵐ[percolationMeasure L b]
      fun ω => (g : ℂ) * W ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    have hne : A.Nonempty := ⟨0, (show (0 : Site) ∈ (A : Set Site) by rw [hA]; exact mem_cluster_self ..)⟩
    rw [← hA, finLift_coe, finLift_coe, hX A hne, field_eq hL hb θ hne]
    simp only [W, a, ← hA, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
      map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast, g, T, X]
    field_simp [show (A.card : ℂ) ≠ 0 by exact_mod_cast hne.card_pos.ne']
  have hfin := (susceptibility_lt_top hb).ne
  have hInt := product_integrable hb (amplitude θ) (field L b θ) 1 (susceptibility L b)
    (by simp) hfin 1 (fun A => by simpa only [one_mul] using sum_mark_bound θ A)
    (fun A _ => by rw [pow_one]; exact (attachment_bound hL b θ A A).trans_eq (mul_comm ..))
  have hW : Integrable W (percolationMeasure L b) := by
    apply (hInt.div_const (g : ℂ)).congr
    exact hnorm.mono fun ω hω => by
      dsimp only at hω
      change _ / (g : ℂ) = W ω
      rw [hω, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hg.ne')]
  constructor
  · unfold attachTransform
    rw [(sigma_transform_eq_rayleigh hb θ).2.1, volumeBiasedComplex, Complex.div_ofReal_re,
      show flowG L b * chiReal L b ^ 2 * ((∫ ω, W ω ∂percolationMeasure L b).re / chiReal L b) =
        g * (∫ ω, W ω ∂percolationMeasure L b).re by unfold g; field_simp]
    have he := integral_re (hW.const_mul (g : ℂ))
    simp only [RCLike.re_to_complex] at he
    rw [← Complex.re_ofReal_mul, ← integral_const_mul, ← he]
    unfold mean clusterAverageReal
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb, hnorm] with ω hω hn
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    have he := congrArg Complex.re hn
    rw [← hA, finLift_coe, finLift_coe, Complex.div_ofReal_re] at he
    simpa only [← hA, finLift_coe, RCLike.re_to_complex] using he
  · have he := Auxiliary49.volumeBiasedReal_eq_toReal hb (fun A => ‖T A‖ ^ 2) (fun _ => sq_nonneg _)
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_eq_nnNorm] at he
    rw [← he]
    unfold clusterAverageReal volumeBiasedReal
    rw [show flowG L b ^ 2 * chiReal L b ^ 3 *
        ((∫ ω, a (cluster ω 0) * ‖T (cluster ω 0)‖ ^ 2 ∂percolationMeasure L b) / chiReal L b) =
        g ^ 2 * (∫ ω, a (cluster ω 0) * ‖T (cluster ω 0)‖ ^ 2 ∂percolationMeasure L b) by
      unfold g
      field_simp, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    have hne : A.Nonempty := ⟨0, (show (0 : Site) ∈ (A : Set Site) by rw [hA]; exact mem_cluster_self ..)⟩
    rw [← hA, finLift_coe, field_eq hL hb θ hne, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    simp only [a, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast, g, T, X]
    field_simp [show (A.card : ℝ) ≠ 0 by exact_mod_cast hne.card_pos.ne']

private theorem deletion_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (A B : Shape) :
    ‖deletion L b θ A B‖ ≤ (deletion L b 0 A B).re ∧ (deletion L b 0 A B).im = 0 := by
  let q (U : Shape) (x : Site) := (offMoment L b U 1 x).toReal
  have hzero (U : Shape) : attachment L 0 b A U =
      ((∑' x, attachWeight L A x * q U x) : ℝ) := by
    have hr (x : Site) : (∑' z, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z 0) = q U x := by
      unfold q
      rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff, ENNReal.tsum_toReal_eq
        (f := fun z : Site => twoPointOff L b U x z) (fun _ => measure_ne_top _ _), Complex.ofReal_tsum]
      simp only [char_zero, mul_one]
    unfold attachment
    simp_rw [hr, ← Complex.ofReal_mul, ← Complex.ofReal_tsum]
  have hs (U : Shape) : Summable fun x => attachWeight L A x * q U x := by
    apply ((Auxiliary78.weight_summable L A).mul_right (susceptibility L b).toReal).of_norm_bounded
    intro x
    have hp : q U x ≤ (susceptibility L b).toReal := by
      unfold q
      rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
      exact ENNReal.toReal_mono (susceptibility_lt_top hb).ne (Auxiliary78.row_le L b U x)
    rw [Real.norm_of_nonneg (mul_nonneg (attachWeight_nonneg L A x) ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left hp (attachWeight_nonneg L A x)
  have hsd : Summable fun x => attachWeight L A x * (q A x - q (A ∪ B) x) := by
    simp only [mul_sub]
    exact (hs A).sub (hs (A ∪ B))
  have he : deletion L b 0 A B = ((∑' x, attachWeight L A x * (q A x - q (A ∪ B) x)) : ℝ) := by
    unfold deletion field
    rw [hzero, hzero, ← Complex.ofReal_sub]
    simp only [mul_sub, (hs A).tsum_sub (hs (A ∪ B))]
  rw [he, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Auxiliary78.attach_loss hb θ A B hsd, rfl⟩

private theorem sigma_mass {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, sigmaLaw L b z) = 1 := by
  have hm := (attachment_normalization hL hb).2.2.2.1
  have hG := Auxiliary49.flowG_pos_of_mean_one hb hm
  have he := Auxiliary103.sigma_mass hL hb hG hm
  rw [← ENNReal.ofReal_tsum_of_nonneg (Auxiliary103.sigma_nonneg hL hb hG hm)
    (sigma_transform_eq_rayleigh hb 0).1] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (Auxiliary103.sigma_nonneg hL hb hG hm)) zero_le_one).mp
    (he.trans ENNReal.ofReal_one.symm)

end Auxiliary388
end Z6
