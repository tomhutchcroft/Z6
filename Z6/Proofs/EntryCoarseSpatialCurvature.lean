module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Analysis.Interpolation
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Proofs.SpatialForcingDefinitionIdentity
import Z6.Proofs.SpatialForcingIdentity
import Z6.Proofs.SpatialMassFirstDerivative
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Assembly.PhiBounds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-!
# Spatial curvature at early times

We use the Fourier pairing on the subcritical interval, without any entry history. The fourth
derivative estimate and the uniform variance bound give the second derivative estimate by
interpolation. The spatial forcing identity supplies integrability.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary511

theorem variance_zero {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : markVariance L β 0 = eta1 L β :=
  (mark_residual_and_kernel_identities_of_inputs
    (fun _ hl _ hb => attachment_normalization hl hb)
    (fun _ _ hb => fourier_mark_norm hb) hL hβ 0).2.2.1

private abbrev Site := Fin 6 → ℤ
private abbrev Mark := Set Site → ℂ
private theorem cluster_inner_conj (L : ℕ) (β : ℝ≥0) (f g : Mark) :
    conj (clusterInner L β f g) = clusterInner L β g f := by
  rw [clusterInner, clusterInner, volumeBiasedComplex, volumeBiasedComplex,
    map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by simp [map_mul, mul_comm]

private theorem cluster_inner_self_real (L : ℕ) (β : ℝ≥0) (f : Mark) :
    clusterInner L β f f = (volumeBiasedReal L β (fun K => ‖f K‖ ^ 2) : ℂ) := by
  rw [clusterInner, ← volumeBiasedComplex_ofReal]
  congr 1
  funext _ K
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem cluster_inner_self {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Mark) :
    clusterInner L β f f =
      ((volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2)).toReal : ℂ) := by
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖f K‖ ^ 2)
    (fun K => sq_nonneg ‖f K‖)
  simp_rw [Auxiliary214.ofReal_norm_sq, eNorm_eq_nnNorm] at h
  rw [cluster_inner_self_real, h]

private theorem cluster_inner_add_right {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g h : Mark} {Cf Cg Ch : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ Cf) (hg : ∀ K, ‖g K‖ ≤ Cg) (hh : ∀ K, ‖h K‖ ≤ Ch) :
    clusterInner L β f (fun K => g K + h K) =
      clusterInner L β f g + clusterInner L β f h := by
  let a (K : Set Site) : ℝ := (K.encard : ℝ≥0∞).toReal
  have ha : Integrable (fun ω => a (cluster ω 0)) (percolationMeasure L β) :=
    integrable_toReal_of_lintegral_ne_top measurable_encard_cluster.aemeasurable
      (susceptibility_lt_top hβ).ne
  have hi {v : Mark} {C : ℝ} (hv : ∀ K, ‖v K‖ ≤ C) :
      Integrable (fun ω => (a (cluster ω 0) : ℂ) *
        (conj (f (cluster ω 0)) * v (cluster ω 0))) (percolationMeasure L β) := by
    apply (ha.mul_const (Cf * C)).mono'
      (Auxiliary265.aestronglyMeasurable_comp_cluster hβ (fun K => (a K : ℂ) * (conj (f K) * v K)))
    exact ae_of_all _ fun ω => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        RCLike.norm_conj]
      let K := cluster ω 0
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf K) (hv K) (norm_nonneg _) ((norm_nonneg _).trans (hf K)))
        ENNReal.toReal_nonneg
  simp only [clusterInner, volumeBiasedComplex]
  rw [← add_div, ← integral_add (hi hg) (hi hh)]
  congr 2
  funext ω
  ring

private theorem cluster_inner_pythagoras {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark} {Cf Cg : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ Cf) (hg : ∀ K, ‖g K‖ ≤ Cg)
    (hfg : clusterInner L β f g = 0) :
    clusterInner L β (fun K => f K + g K) (fun K => f K + g K) =
      clusterInner L β f f + clusterInner L β g g := by
  have hsum (K : Set Site) : ‖f K + g K‖ ≤ Cf + Cg :=
    (norm_add_le _ _).trans (add_le_add (hf K) (hg K))
  have hgf : clusterInner L β g f = 0 := by
    rw [← cluster_inner_conj L β f g, hfg, map_zero]
  rw [cluster_inner_add_right hβ hsum hf hg,
    ← cluster_inner_conj L β f (fun K => f K + g K),
    ← cluster_inner_conj L β g (fun K => f K + g K),
    cluster_inner_add_right hβ hf hf hg, cluster_inner_add_right hβ hg hf hg,
    hfg, hgf, add_zero, zero_add, cluster_inner_conj, cluster_inner_conj]

private theorem profile_formula {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    phi L β θ * (markVariance L β θ).toReal =
      phi L β θ * (volumeBiased L β fun K =>
        (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2).toReal -
        ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ)).re ^ 2 := by
  let X := fourierMark θ
  let T := contactOperator L β X
  let N := markResidual L β θ
  let r := markRayleigh L β θ
  let Y : Mark := fun K => r * X K
  have hX (K : Set Site) : ‖X K‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ K
  have hT (K : Set Site) : ‖T K‖ ≤ (flowG L β)⁻¹ :=
    Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ K
  have hY (K : Set Site) : ‖Y K‖ ≤ ‖r‖ := by
    change ‖r * X K‖ ≤ ‖r‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hX K)
  have hN (K : Set Site) : ‖N K‖ ≤ (flowG L β)⁻¹ + ‖r‖ :=
    (norm_sub_le (T K) (Y K)).trans (add_le_add (hT K) (hY K))
  have horth : clusterInner L β N X = 0 :=
    (mark_residual_and_kernel_identities_of_inputs
      (fun _ hl _ hb => attachment_normalization hl hb)
      (fun _ _ hb => fourier_mark_norm hb) hL hβ θ).2.1
  have hNY : clusterInner L β N Y = 0 := by
    change clusterInner L β N (fun K => r * X K) = 0
    rw [Auxiliary265.inner_const_mul_right, horth, mul_zero]
  have hXX : clusterInner L β X X = (phi L β θ : ℂ) := Auxiliary265.inner_fourierMark_self hβ θ
  have hYY : clusterInner L β Y Y = ((‖r‖ ^ 2 * phi L β θ : ℝ) : ℂ) := by
    change clusterInner L β (fun K => r * X K) (fun K => r * X K) = _
    rw [Auxiliary265.inner_const_mul_left, Auxiliary265.inner_const_mul_right, hXX,
      ← mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hsum : (fun K => N K + Y K) = T := by
    funext K
    exact sub_add_cancel (T K) (Y K)
  have hP := cluster_inner_pythagoras hβ hN hY hNY
  rw [hsum, hYY, cluster_inner_self hβ T, cluster_inner_self hβ N] at hP
  have hP_re := congrArg Complex.re hP
  simp only [Complex.ofReal_re, Complex.add_re] at hP_re
  let ω := ∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ
  have hφ := phi_bounds hL hβ θ
  have hp : (phi L β θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ.2.2.1.trans_le hφ.2.2.2).ne'
  have hω : (ω.re : ℂ) = r * (phi L β θ : ℂ) :=
    (Auxiliary140.sigma_pairing hL hβ θ).2.trans (div_mul_cancel₀ _ hp).symm
  have hω_sq : ω.re ^ 2 = ‖r‖ ^ 2 * phi L β θ ^ 2 := by
    calc
      ω.re ^ 2 = ‖(ω.re : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = _ := by rw [hω, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  change phi L β θ * (volumeBiased L β fun K => (‖N K‖₊ : ℝ≥0∞) ^ 2).toReal =
    phi L β θ * (volumeBiased L β fun K => (‖T K‖₊ : ℝ≥0∞) ^ 2).toReal - ω.re ^ 2
  rw [hP_re, hω_sq]
  ring

open Auxiliary103

private theorem axis_phase {L : ℕ} {b : ℝ≥0} (hξ : 0 < corrLength L b)
    (w : ℝ) (z : Site) :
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

private theorem axis_coord_bound (z : Site) :
    |((z 0 : ℤ) : ℝ)| ≤ ‖latticeEuclid z‖ := by
  simpa only [latticeEuclid, PiLp.toLp_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (latticeEuclid z) (0 : Fin 6)

private theorem axial_fourier_bounds {ι : Type*} [Countable ι] {L : ℕ} {b : ℝ≥0}
    (hξ : 0 < corrLength L b) (z : ι → Site) (q : ι → ℝ≥0∞)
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

private theorem moment_real (q : Site → ℝ) (hq : ∀ z, 0 ≤ q z) (j : ℕ) :
    (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * ENNReal.ofReal (q z)).toReal =
      ∑' z, ‖latticeEuclid z‖ ^ j * q z := by
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact tsum_congr fun z => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal (hq z)]

private theorem moments_at_most {ξ : ℝ} (hξ : 0 < ξ) {q : Site → ℝ≥0∞}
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

theorem profile_fourth {C₀ : ℝ} (hC₀ : 0 < C₀) {L : ℕ} (hL₁ : 1 ≤ L) {βt : ℝ≥0}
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
  let ξ := corrLength L βt
  let G := flowG L βt
  let fφ : ℝ → ℝ := fun w => phi L βt (axisFrequency L βt w)
  let fω : ℝ → ℝ := fun w => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re
  let fK : ℝ → ℝ := fun w => (volumeBiased L βt fun A =>
    (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) A‖₊ : ℝ≥0∞)^2).toReal
  have hF : markProfileF L βt = fun w => fφ w * fK w - fω w ^ 2 := by
    funext w
    exact profile_formula hL₁ hβ (axisFrequency L βt w)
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
  have hφRaw := axial_fourier_bounds hξ (id : Site → Site)
    (fun z => ENNReal.ofReal (normalizedTwoPoint L βt z)) (fun j => hμ j)
  have hωRaw := axial_fourier_bounds hξ (id : Site → Site)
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
  have hKRaw := axial_fourier_bounds hξ (fun p : Finset Site × (Site × Site) =>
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
  rw [hF, iteratedDeriv_fun_sub ((hφC.mul hKC).of_le (by exact_mod_cast hjm)).contDiffAt
    ((hωC.pow 2).of_le (by exact_mod_cast hjm)).contDiffAt]
  calc
    _ ≤ (2 : ℝ)^j * (B * ((2 : ℝ)^m * B / G)) + (2 : ℝ)^j * (B*B) :=
      (abs_sub _ _).trans (add_le_add hprod hsq)
    _ ≤ (2 : ℝ)^j * (B * ((2 : ℝ)^m * B / (1/2))) + (2 : ℝ)^j * (B*B) := by
      have hlo : 1 / 2 ≤ G := hGlo
      gcongr
    _ = 528 * (1 + C₀)^2 := by dsimp only [B, j, m]; ring

private theorem gamma_integrable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω => finLift (fun A =>
        ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
            ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
          ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) :=
  (spatial_forcing_identity_of_inputs.{0}
    (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
    (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
    (fun _ hl _ hb₀ hb => spatial_forcing_definition_identity hl hb₀ hb)
    box_truncation (fun _ hl _ hb => subcritical_uniform_integrability hl hb)
    (fun _ hl _ hb => spatial_mass_first_derivative_of_inputs.{0}
      (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
      (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
      box_truncation (fun _ hl' _ hb' => subcritical_uniform_integrability hl' hb') hl hb)
    hL hβ0 hβ).2.2.1

-- Specialize the interpolation step of Z6/Proofs/EntryStoppedForcingBeforeVarianceTransientAux
-- to the early variance scale j², without a logarithmic factor.
private theorem second_bound {B K : ℝ} (hB : 0 < B) (hK : 0 < K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℝ, 0 < j → j ≤ 1 → ∀ F : ℝ → ℝ,
      ContDiff ℝ 4 F → (∀ w, |iteratedDeriv 4 F w| ≤ K) →
      (∀ w, |F w| ≤ B * j ^ 2) → |iteratedDeriv 2 F 0| ≤ D * j := by
  obtain ⟨CI, interp⟩ := interpolation_bound.{0} (m := 2) (by decide)
  refine ⟨|CI| * (B + Real.sqrt B * Real.sqrt K), by positivity, ?_⟩
  intro j hj hj₁ F hcont hfour hF
  let e := B * j ^ 2
  have he : 0 ≤ e := by positivity
  have hfun := interp ℝ F e K (by simpa using hcont.contDiffOn)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hF t) (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        hcont.contDiffAt ht, Real.norm_eq_abs]
      exact hfour t)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (hcont.of_le (by norm_num)).contDiffAt (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num),
    Real.norm_eq_abs] at hfun
  norm_num at hfun
  have hpoly : e ≤ B * j :=
    mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hj.le hj₁) hB.le
  have hsqrt : Real.sqrt e = Real.sqrt B * j := by
    rw [show e = B * j ^ 2 from rfl, Real.sqrt_mul hB.le, Real.sqrt_sq hj.le]
  refine hfun.trans ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsqrt]
  calc
    _ ≤ |CI| * (e + Real.sqrt B * j * Real.sqrt K) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |CI| * (B * j + Real.sqrt B * j * Real.sqrt K) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hpoly _) (abs_nonneg _)
    _ = _ := by ring

end Auxiliary511

/-- We use the curvature identity only in the final step, to recover the centered term from the second
derivative and the zero-frequency variance. -/
theorem entry_coarse_spatial_curvature_of_inputs
    (h_curvature_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      -6 * iteratedDeriv 2 (markProfileF L β) 0 =
        (eta1 L β).toReal +
          4 * clusterAverageReal L β (finLift fun A =>
              ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                  ((attachSecondMoment L β A).toReal -
                    flowG L β * chiReal L β * clusterInertia A) -
                ‖attachFirstMoment L β A‖ ^ 2) /
            (2 * flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β))
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β →
      (β : ℝ≥0∞) < criticalIntensity L →
      let G := flowG L β
      let χ := chiReal L β
      let ξ2 := xiSqReal L β
      let F := markProfileF L β
      let gammaTerm := finLift fun A =>
        ((attachMoment L β A 1).toReal - G * χ * A.card) *
          ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2
      let Γ := 4 * clusterAverageReal L β gammaTerm
      1 / 2 ≤ G →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) →
      twoPointMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) →
      sigmaMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
      (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2) →
      0 < ξ2 ∧
      Integrable (fun ω => gammaTerm (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      ContDiff ℝ 4 F ∧ (∀ w, |iteratedDeriv 4 F w| ≤ C) ∧
      (∀ w, |F w| ≤ C * entryJ L ^ 2) ∧
      |iteratedDeriv 2 F 0| ≤ C * entryJ L ∧
      |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L := by
  let K := 528 * (1 + C₀) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨D, hD, hsecond⟩ := Auxiliary511.second_bound hC₀ hK
  let C := K + 12 * D + 2 * C₀
  have hKC : K ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith
  have hBC : C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hK.trans_le hKC, ?_⟩
  intro L hL β hβ0 hβ G χ ξ2 F gammaTerm Γ hG _ hμ _ hσ hvar
  have hj := entryJ_pos hL
  have hj₁ : entryJ L ≤ 1 :=
    inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ rangeCount L by exact_mod_cast rangeCount_pos hL)
  have hξ := Auxiliary92.corrLength_pos hL (NNReal.coe_pos.mpr hβ0) hβ
  have hξ2 : 0 < ξ2 := by
    rw [show ξ2 = corrLength L β ^ 2 from (corrLength_sq L β).symm]
    positivity
  obtain ⟨hcont, hfour⟩ := Auxiliary511.profile_fourth hC₀ hL hβ hξ hG hμ hσ
  have hvariance (θ) : (markVariance L β θ).toReal ≤ C₀ * entryJ L ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((le_iSup (markVariance L β) θ).trans hvar)
  have hF (w : ℝ) : |F w| ≤ C₀ * entryJ L ^ 2 := by
    obtain ⟨hp, hp₁, _, _⟩ := phi_bounds hL hβ (axisFrequency L β w)
    rw [show F = markProfileF L β from rfl, markProfileF,
      abs_of_nonneg (mul_nonneg hp ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hp₁).trans (hvariance _)
  have hderiv := hsecond (entryJ L) hj hj₁ F hcont hfour hF
  refine ⟨hξ2, Auxiliary511.gamma_integrable hL hβ0 hβ, hcont, fun w => (hfour w).trans hKC,
    fun w => (hF w).trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)),
    hderiv.trans (mul_le_mul_of_nonneg_right hDC hj.le), ?_⟩
  have heta : (eta1 L β).toReal ≤ C₀ * entryJ L := by
    rw [← Auxiliary511.variance_zero hL hβ]
    exact (hvariance 0).trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right hj.le hj₁) hC₀.le)
  let den := G ^ 2 * χ ^ 3 * ξ2
  have hGpos : 0 < G := by linarith only [hG]
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hden : 0 < den := by dsimp only [den]; positivity
  have hid : -6 * iteratedDeriv 2 F 0 = (eta1 L β).toReal + Γ / (2 * den) := by
    rw [show 2 * den = 2 * G ^ 2 * χ ^ 3 * ξ2 by dsimp only [den]; ring]
    exact h_curvature_identity L hL β hβ0 hβ
  have heq : Γ / den = -12 * iteratedDeriv 2 F 0 - 2 * (eta1 L β).toReal := by
    rw [show Γ / den = 2 * (Γ / (2 * den)) by field_simp]
    linarith only [hid]
  change |Γ| / den ≤ C * entryJ L
  rw [← abs_of_nonneg hden.le, ← abs_div, heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (eta1 L β).toReal),
    abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  dsimp only [C]
  linarith only [hderiv, heta, mul_pos hK hj]

end Z6
