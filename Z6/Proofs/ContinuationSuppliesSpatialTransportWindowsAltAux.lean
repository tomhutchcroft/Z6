module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Foundations.EntryParameters
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Evolution.Generator
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.RootedLaw
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux
import Z6.Spatial.MarkProfileAttachmentRepresentation
import Z6.Proofs.SigmaTransformEqRayleigh
import all Z6.Spatial.MarkProfileDerivativeBoundsAux

import Z6.Assembly.GForcingIdentity
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MomentGenerator
import Z6.Assembly.SpatialMassIdentities
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.VFlow

/-! # Spatial moments, profile bounds, and scalar error integration -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary2988.ContinuationSuppliesSpatialTransportWindows

open Set
open Z6.TreeWitnesses (Site)
open scoped BigOperators ComplexConjugate Pointwise

private theorem pair_distance_jensen (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ)
    (A : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal ((((A.card : ℝ) ^ 2 * ξ ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n) ≤
      ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n) *
        (((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n))) := by
  classical
  by_cases hA : A = ∅
  · subst A
    simp [Nat.ne_of_gt hn]
  have hcard : 0 < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  let w : ℝ := ((A.card : ℝ) ^ 2)⁻¹
  have hw : 0 ≤ w := by positivity
  have hweight : ∑ _ ∈ A ×ˢ A, w = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, ← pow_two]
    exact mul_inv_cancel₀ (pow_ne_zero _ hcard.ne')
  have hJ : (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n ≤
      w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n) := by
    have h := (convexOn_pow (𝕜 := ℝ) n).map_sum_le
      (t := A ×ˢ A) (w := fun _ => w)
      (p := fun uv => ‖latticeEuclid (uv.1 - uv.2)‖ ^ 2)
      (fun _ _ => hw) hweight (fun uv _ => sq_nonneg ‖latticeEuclid (uv.1 - uv.2)‖)
    simpa only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_product, ← pow_mul] using h
  have hsum : ENNReal.ofReal (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n)) =
      ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ (2 * n)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      pow_nonneg (norm_nonneg _) _]
    exact Finset.sum_congr rfl fun u _ => ENNReal.ofReal_sum_of_nonneg fun v _ =>
      pow_nonneg (norm_nonneg _) _
  calc
    _ = ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n *
          (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n) := by
        rw [mul_inv_rev, mul_assoc, mul_pow]
    _ ≤ ENNReal.ofReal (((ξ ^ 2)⁻¹) ^ n *
          (w * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ (2 * n))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJ (by positivity))
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((ξ ^ 2)⁻¹) ^ n),
          ENNReal.ofReal_mul hw, hsum]
        simp only [w, ENNReal.ofReal_inv_of_pos (pow_pos hcard _),
          ENNReal.ofReal_pow hcard.le, ENNReal.ofReal_natCast]

private theorem reroot_pairs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Site → ℝ≥0∞) :
    volumeBiased L β (finLift fun A => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ u ∈ A, ∑ v ∈ A, a (u - v)) =
        (∑' x, a x * twoPoint L β x) / susceptibility L β := by
  classical
  let row (A : Set Site) (v : Site) := ∑' u : Site, A.indicator (fun z => a (z - v)) u
  let F : Set Site × Site → ℝ≥0∞ := fun q => (q.1.encard : ℝ≥0∞)⁻¹ * row q.1 q.2
  have hinv (A : Set Site) (v z : Site) : F ((· + z) '' A, v + z) = F (A, v) := by
    simp only [F, row, (add_left_injective z).encard_image]
    congr 1
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun u => ?_
    simp [Set.indicator_apply, add_sub_add_right_eq_sub]
  have hsum (A : Finset Site) : (∑' v : (A : Set Site), row A v) =
      ∑ u ∈ A, ∑ v ∈ A, a (u - v) := by
    refine (Finset.tsum_subtype A (row A)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold row
    rw [← tsum_subtype (A : Set Site) (fun u => a (u - v))]
    exact Finset.tsum_subtype A (fun u => a (u - v))
  calc
    _ = ∫⁻ q, F q ∂rootedLaw L β := by
      rw [lintegral_rootedLaw_eq_volumeBiased hβ]
      unfold volumeBiased
      congr 1
      apply lintegral_congr_ae
      filter_upwards [Auxiliary853.ae_cluster_finset hβ] with ω hω
      obtain ⟨A, hA⟩ := hω
      rw [hA, finLift_coe]
      simp only [F, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.tsum_mul_left, ← mul_assoc, ← pow_two, ← ENNReal.inv_pow, hsum]
    _ = _ := by
      rw [lintegral_rootedLaw_of_invariant hβ F hinv, ← Auxiliary853.lintegral_tsum_cluster]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      dsimp only [F, row]
      rw [← mul_assoc, ENNReal.mul_inv_cancel
        (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω, one_mul,
        tsum_subtype (cluster ω 0) a]
      simp only [sub_zero]

theorem shape_moment {L n : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ n)
    (hξ : 0 < corrLength L β) {C : ℝ}
    (hs : Summable (fun z => ‖latticeEuclid z‖ ^ (2 * n) * normalizedTwoPoint L β z))
    (hC : twoPointMoment L β (2 * n) ≤ C * corrLength L β ^ (2 * n)) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ n)) ≤
      ENNReal.ofReal C := by
  classical
  let w (z : Site) := ‖latticeEuclid z‖ ^ (2 * n)
  let F (A : Finset Site) := ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
    ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (w (u - v))
  let c := ((corrLength L β ^ 2)⁻¹) ^ n
  have hc : 0 ≤ c := by positivity
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hsum : Summable (fun z => w z * (twoPoint L β z).toReal) := by
    simpa only [normalizedTwoPoint, ← mul_div_assoc, div_mul_cancel₀ _ hχ.ne'] using
      (hs.mul_right (chiReal L β))
  have hmean : volumeBiased L β (finLift F) = ENNReal.ofReal (twoPointMoment L β (2 * n)) := by
    rw [reroot_pairs hβ (fun z => ENNReal.ofReal (w z))]
    simp only [twoPointMoment, normalizedTwoPoint, ← mul_div_assoc, tsum_div_const]
    rw [ENNReal.ofReal_div_of_pos hχ, Auxiliary214.ofReal_chiReal hβ,
      ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (by positivity) ENNReal.toReal_nonneg) hsum]
    congr 1
    exact tsum_congr fun z => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (twoPoint_ne_top L β z)]
  calc
    _ ≤ volumeBiased L β (fun A => ENNReal.ofReal c * finLift F A) := by
      refine Auxiliary214.volumeBiased_mono _ _ fun A => ?_
      by_cases hA : A.Finite
      · rw [← hA.coe_toFinset, finLift_coe, finLift_coe]
        have hsq : corrLength L β ^ 2 = xiSqReal L β :=
          Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hξ))
        simpa only [shapeSpread, hsq, div_eq_inv_mul, F, w, c] using
          pair_distance_jensen n hn (corrLength L β) hA.toFinset
      · simp [finLift, hA]
    _ = ENNReal.ofReal (c * twoPointMoment L β (2 * n)) := by
      rw [Auxiliary214.volumeBiased_const_mul' L β _ ENNReal.ofReal_ne_top, hmean, ENNReal.ofReal_mul hc]
    _ ≤ ENNReal.ofReal C := by
      apply ENNReal.ofReal_le_ofReal
      calc
        c * twoPointMoment L β (2 * n) ≤ c * (C * corrLength L β ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left hC hc
        _ = C := by
          simp only [c, inv_pow, ← pow_mul]
          rw [← mul_assoc, mul_comm _ C, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hξ.ne'), mul_one]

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

open Auxiliary103

theorem profile_moment {L n : ℕ} {βt : ℝ≥0} {C₀ : ℝ} (hL₁ : 1 ≤ L)
    (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L βt)
    (hMB : twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
      C₀ * corrLength L βt ^ (2 * n)) :
    let m := 2 * n
    let B := 1 + max C₀ 0
    ContDiff ℝ (m : WithTop ℕ∞) (markProfileF L βt) ∧
      ∀ j : ℕ, j ≤ m → ∀ w : ℝ,
        |iteratedDeriv j (markProfileF L βt) w| ≤
          (2 : ℝ)^m * ((2 : ℝ)^m * B^2 + B^2) / flowG L βt := by
  intro m B
  let C := (2 : ℝ)^m * ((2 : ℝ)^m * B^2 + B^2)
  have hmean := (attachment_normalization hL₁ hβ).2.2.2.1
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  have hG₁ := Auxiliary103.flowG_le_one hL₁ hβ hG hmean
  have hnorm := fun L β hb θ => @fourier_mark_norm L β hb θ
  have hσ := fun L β hb θ => @sigma_transform_eq_rayleigh_of_inputs.{0}
    @contactOperator_self_adjoint hnorm @merger_generator_deriv box_truncation
    @subcritical_uniform_integrability L β hb θ
  have hresid := fun L hL β hb θ =>
    @mark_residual_and_kernel_identities_of_inputs @attachment_normalization hnorm L hL β hb θ
  have hprofile := fun L β hb θ =>
    @mark_profile_attachment_representation_of_inputs hnorm hσ hresid L β hb θ
  let ξ := corrLength L βt
  let G := flowG L βt
  let fφ : ℝ → ℝ := fun w => phi L βt (axisFrequency L βt w)
  let fω : ℝ → ℝ := fun w => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re
  let fK : ℝ → ℝ := fun w => (volumeBiased L βt fun A =>
    (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) A‖₊ : ℝ≥0∞)^2).toReal
  have hF : markProfileF L βt = fun w => fφ w * fK w - fω w ^ 2 := by
    funext w
    exact hprofile L βt hβ (axisFrequency L βt w)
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
  have hμ_nn (j : ℕ) : 0 ≤ twoPointMoment L βt j := by
    rw [← hμMoment]
    exact ENNReal.toReal_nonneg
  have hσ_nn (j : ℕ) : 0 ≤ sigmaMoment L βt j := by
    rw [← hσMoment]
    exact ENNReal.toReal_nonneg
  have hBoth (j : ℕ) (hj : j ≤ m) :
      twoPointMoment L βt j / ξ^j ≤ B ∧ sigmaMoment L βt j / ξ^j ≤ B := by
    have hμj := moments_at_most hξ hμmass hj (hμ m)
    have hσj := moments_at_most hξ hσmass hj (hσ m)
    rw [hμMoment, hμMoment] at hμj
    rw [hσMoment, hσMoment] at hσj
    have hM : twoPointMoment L βt m + sigmaMoment L βt m ≤ C₀ * ξ^m := hMB
    have hm' : twoPointMoment L βt m ≤ max C₀ 0 * ξ^m :=
      (le_add_of_nonneg_right (hσ_nn m)).trans (hM.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hξ.le _)))
    have hs' : sigmaMoment L βt m ≤ max C₀ 0 * ξ^m :=
      (le_add_of_nonneg_left (hμ_nn m)).trans (hM.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hξ.le _)))
    exact ⟨hμj.trans (add_le_add_right ((div_le_iff₀ (pow_pos hξ _)).2 hm') 1),
      hσj.trans (add_le_add_right ((div_le_iff₀ (pow_pos hξ _)).2 hs') 1)⟩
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
  intro j hj w
  have hjm : j ≤ m := hj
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
    _ ≤ (2 : ℝ)^m * (B * ((2 : ℝ)^m * B / G) + B*B/G) := by
      rw [← mul_add]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hjm)
        (add_le_add_right hωG _) (by positivity) (by positivity)
    _ = C / G := by dsimp only [C]; ring

theorem positive_intensity {L : ℕ} (hL : 1 ≤ L) {b : ℝ} (hb : 0 ≤ b)
    (hs : entryS0 L ≤ flowTime L b) : 0 < b :=
  Auxiliary755.pos_of_flowTime_pos hb ((sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL))).trans_le hs)

-- Direct intensity-variable integration of the provisional coupling inequality.
theorem power_integral {L : ℕ} (hL : 1 ≤ L) {δ M T s t p : ℝ}
    (hδ : δ ≤ 1e-5) (hp : 0 < p) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht : ENNReal.ofReal t < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L s) (htT : flowTime L t ≤ T)
    (hstop : ClockStoppedBounds L δ M (entryS0 L) T) :
    IntervalIntegrable (fun b => flowLambda L b ^ (1 + p) * (flowG L b * chiReal L b)) volume s t ∧
      (∫ b in s..t, flowLambda L b ^ (1 + p) * (flowG L b * chiReal L b)) ≤
        flowLambda L s ^ p / (10 * p) := by
  have hpt (b : ℝ) (hb : b ∈ Icc s t) :
      DifferentiableAt ℝ (flowLambda L) b ∧ 0 < flowLambda L b ∧
      DifferentiableAt ℝ (flowG L) b ∧ 0 < flowG L b ∧
      DifferentiableAt ℝ (chiReal L) b ∧ 0 < chiReal L b ∧
      10 * flowLambda L b ^ 2 ≤ -timeDeriv L (flowLambda L) b := by
    have hb0 := hs0.trans hb.1
    have hbc := (ENNReal.ofReal_le_ofReal hb.2).trans_lt ht
    have hbs := hs.trans (Auxiliary755.flowTime_mono hs0 hb.1 hbc)
    have hbt := (Auxiliary755.flowTime_mono hb0 hb.2 ht).trans htT
    have hbp := positive_intensity hL hb0 hbs
    have hbcoe := Real.coe_toNNReal b hb0
    have hbp' : 0 < b.toNNReal := NNReal.coe_pos.mp (hbcoe.symm ▸ hbp)
    have hG := Auxiliary49.flowG_pos_of_mean_one hbc (attachment_normalization hL hbc).2.2.2.1
    rw [hbcoe] at hG
    have hdG := (g_forcing_identity hL hbc).1
    have hdLam := (lambda_flow hL hbp' hbc).1
    rw [hbcoe] at hdG hdLam
    have hlam := flowLambda_pos hL hbp hbc
    have hlin := (hstop.1.2.2.2 b hb0 hbc hbs hbt).2.2.1
    have h := (div_le_iff₀ (sq_pos_of_pos hlam)).mp
      (show timeDeriv L (flowLambda L) b / flowLambda L b ^ 2 ≤ δ - 21 / 2 by
        linarith [(abs_le.mp hlin).2])
    refine ⟨hdLam.differentiableAt (Ici_mem_nhds hbp), hlam,
      hdG.differentiableAt (Ici_mem_nhds hbp), hG,
      Auxiliary755.differentiableAt_chiReal hbp hbc, chiReal_pos hbc, ?_⟩
    have hδ' : δ - 21 / 2 ≤ -10 := by linarith
    have h' := h.trans (mul_le_mul_of_nonneg_right hδ' (sq_nonneg (flowLambda L b)))
    linarith
  let f (b : ℝ) := flowLambda L b ^ (1 + p) * (flowG L b * chiReal L b)
  have hlamc : ContinuousOn (flowLambda L) (Icc s t) :=
    fun b hb => (hpt b hb).1.continuousAt.continuousWithinAt
  have hGc : ContinuousOn (flowG L) (Icc s t) :=
    fun b hb => (hpt b hb).2.2.1.continuousAt.continuousWithinAt
  have hχc : ContinuousOn (chiReal L) (Icc s t) :=
    fun b hb => (hpt b hb).2.2.2.2.1.continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc s t) :=
    (hlamc.rpow_const (fun b hb => Or.inl (hpt b hb).2.1.ne')).mul (hGc.mul hχc)
  refine ⟨hfc.intervalIntegrable_of_Icc hst, ?_⟩
  let g (b : ℝ) := -(flowLambda L b ^ p) / (10 * p)
  let g' (b : ℝ) := -(timeDeriv L (flowLambda L) b * (flowG L b * chiReal L b) *
    p * flowLambda L b ^ (p - 1)) / (10 * p)
  have hgc : ContinuousOn g (Icc s t) :=
    ((hlamc.rpow_const (fun b hb => Or.inl (hpt b hb).2.1.ne')).neg).div_const _
  have hd : ∀ b ∈ Ioo s t, HasDerivWithinAt g (g' b) (Ioi b) b := by
    intro b hb
    have hbI : b ∈ Icc s t := Ioo_subset_Icc_self hb
    obtain ⟨hdLam, hlam, _, hG, _, hχ, _⟩ := hpt b hbI
    have hbC := (ENNReal.ofReal_le_ofReal hbI.2).trans_lt ht
    have hb0 := hs0.trans_lt hb.1
    have he : deriv (flowLambda L) b = timeDeriv L (flowLambda L) b * (flowG L b * chiReal L b) := by
      rw [timeDeriv_eq _ hb0.le hbC, derivWithin_of_mem_nhds (Ici_mem_nhds hb0)]
      exact (div_mul_cancel₀ _ (mul_pos hG hχ).ne').symm
    exact ((((he ▸ hdLam.hasDerivAt).rpow_const (p := p) (Or.inl hlam.ne')).neg).div_const
      (10 * p)).hasDerivWithinAt
  have hle : ∀ b ∈ Ioo s t, f b ≤ g' b := by
    intro b hb
    obtain ⟨_, hlam, _, hG, _, hχ, hde⟩ := hpt b (Ioo_subset_Icc_self hb)
    dsimp only [f, g']
    set lam := flowLambda L b
    set J := flowG L b * chiReal L b
    set v := timeDeriv L (flowLambda L) b
    have hJ : 0 < J := mul_pos hG hχ
    have hr : lam ^ (1 + p) = lam ^ (p - 1) * lam ^ 2 := by
      rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam]
      congr 1
      push_cast
      ring
    have hmul := mul_le_mul_of_nonneg_left hde
      (mul_nonneg (Real.rpow_nonneg hlam.le (p - 1)) hJ.le)
    have he : -(v * J * p * lam ^ (p - 1)) / (10 * p) = lam ^ (p - 1) * J * (-v) / 10 := by
      field_simp
    rw [hr, he]
    linarith only [hmul, show lam ^ (p - 1) * lam ^ 2 * J = lam ^ (p - 1) * J * lam ^ 2 by ring]
  refine (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst hgc hd
    hfc.integrableOn_Icc hle).trans ?_
  have hx := div_nonneg (Real.rpow_nonneg (hpt t (right_mem_Icc.mpr hst)).2.1.le p)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hp.le)
  dsimp [g]
  rw [neg_div, neg_div]
  linarith

-- The exact volume equation gives the scalar coordinate derivative.
theorem corrected_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L β) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    let F_V := derivWithin (derivWithin m₂ (Ici 0)) (Ici 0) β /
      (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
      12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
    let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
    volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
    (∀ᶠ b in 𝓝[Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin m₂ (Ici 0)) (Ici 0) β ∧
    0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Ici 0) β ∧
    0 < derivWithin (flowTime L) (Ici 0) β ∧
    timeDeriv L Q β = F_V - 5 * gRate L β - gRate L β * vRate L β - vRate L β ^ 2 / 3 := by
  intro m₂ F_V Q
  have hb := positive_intensity hL β.coe_nonneg hs
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ (attachment_normalization hL hβ).2.2.2.1
  have hχ := chiReal_pos hc
  have hm := volumeSecondMoment_lt_top hβ
  have hm' : 0 < m₂ β := by
    rw [chiReal_coe] at hχ
    simpa only [m₂, Real.toNNReal_coe] using
      hχ.trans_le (ENNReal.toReal_mono hm.ne (susceptibility_le_volumeSecondMoment L β))
  obtain ⟨hmD, hmDD, hvD, hVeq⟩ := @v_flow_of_inputs
    @spatial_mass_identities @moment_generator box_truncation
    @subcritical_uniform_integrability L hL β hβ
  have hB := (Auxiliary755.differentiableAt_logB hb hc hG).differentiableWithinAt (s := Ici 0)
  have hlogG := ((g_forcing_identity hL hβ).1.log hG.ne').differentiableAt (Ici_mem_nhds hb)
  have hlogV := ((moment_generator hL hβ).2.2.2.2.1).differentiableAt (Ici_mem_nhds hb)
  have hlog := Auxiliary755.timeDeriv_logB hb hc hG hlogG hlogV
  have hQ : DifferentiableWithinAt ℝ Q (Ici 0) β := (hB.const_mul 2).add hvD
  refine ⟨hm, hm', hG, hχ, hmD, hmDD, Auxiliary755.flowB_pos hc hG, hQ,
    (mul_pos hG hχ).trans_eq (derivWithin_flowTime β.coe_nonneg hc).symm, ?_⟩
  have hadd : timeDeriv L Q β =
      2 * timeDeriv L (fun b => Real.log (flowB L b)) β + timeDeriv L (vRate L) β := by
    unfold Q timeDeriv
    rw [derivWithin_fun_add (hB.const_mul 2) hvD, derivWithin_const_mul 2 hB, add_div, mul_div_assoc]
  change timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
    F_V - 3 * gRate L β at hVeq
  change timeDeriv L Q β = F_V - 5 * gRate L β - gRate L β * vRate L β - vRate L β ^ 2 / 3
  change timeDeriv L (fun b => Real.log (flowB L b)) β = vRate L β / 2 - gRate L β at hlog
  rw [hadd, hlog]
  linear_combination hVeq

end Auxiliary2988.ContinuationSuppliesSpatialTransportWindows

end Z6
