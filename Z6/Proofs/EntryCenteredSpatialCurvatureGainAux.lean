module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Proofs.EntryDyadicPositivePiecesAux
public import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Foundations.FourierMarkNorm

/-!
# Convolution and Fourier lemmas for the centered spatial curvature gain

Generic facts about nonnegative lattice kernels: convolution with constants and symmetry, the
transform of a convolution, the reality of a symmetric transform, sixth moments of a convolution
and the axial derivative bounds of a transform.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary601

abbrev Site := Fin 6 → ℤ

instance convAssoc : Std.Associative (fun f g : Site → ℝ≥0∞ => f ⋆ᵣ₊ g) :=
  ⟨Auxiliary523.conv_assoc⟩

instance convComm : Std.Commutative (fun f g : Site → ℝ≥0∞ => f ⋆ᵣ₊ g) :=
  ⟨fun f g => DiscreteConvolution.addRingConvolution_comm f g⟩

theorem conv_const_mul (c : ℝ≥0∞) (f g : Site → ℝ≥0∞) :
    ((fun z => c * f z) ⋆ᵣ₊ g) = fun z => c * (f ⋆ᵣ₊ g) z := by
  funext z
  simp only [Auxiliary523.conv_eq, mul_assoc, ENNReal.tsum_mul_left]

theorem conv_mul_const (c : ℝ≥0∞) (f g : Site → ℝ≥0∞) :
    (f ⋆ᵣ₊ fun z => c * g z) = fun z => c * (f ⋆ᵣ₊ g) z := by
  funext z
  simp only [Auxiliary523.conv_eq]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by ring

theorem conv_neg {f g : Site → ℝ≥0∞} (hf : ∀ z, f (-z) = f z) (hg : ∀ z, g (-z) = g z)
    (z : Site) : (f ⋆ᵣ₊ g) (-z) = (f ⋆ᵣ₊ g) z := by
  rw [Auxiliary523.conv_eq, Auxiliary523.conv_eq, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.neg_apply, hf]
  rw [show -z - -y = -(z - y) by abel, hg]

private theorem summable_norm_toReal {a : Site → ℝ≥0∞} (ha : ∑' z, a z ≠ ⊤) :
    Summable fun z => ‖((a z).toReal : ℂ)‖ := by
  refine (ENNReal.summable_toReal ha).congr fun z => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]

/-- The transform of a convolution with a symmetric kernel. -/
theorem fourier_mul (a b : Site → ℝ≥0∞) (ha : ∑' z, a z ≠ ⊤) (hb : ∑' z, b z ≠ ⊤)
    (hsym : ∀ z, b (-z) = b z) (θ : UnitAddTorus (Fin 6)) :
    (∑' z, (a z).toReal • mFourier z θ) * (∑' z, (b z).toReal • mFourier z θ) =
      ∑' y, ((a ⋆ᵣ₊ b) y).toReal • mFourier y θ := by
  let f : Site → ℂ := fun z => ((a z).toReal : ℂ)
  let g : Site → ℂ := fun z => ((b z).toReal : ℂ)
  obtain ⟨-, h⟩ := Auxiliary214.conv_transform f g (summable_norm_toReal ha) (summable_norm_toReal hb) θ
  have hb' : ∑' v, g v * mFourier (-v) θ = ∑' z, (b z).toReal • mFourier z θ := by
    rw [← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun v => ?_
    simp only [g, Equiv.neg_apply, neg_neg, hsym, Complex.real_smul]
  have ha' : ∑' z, f z * mFourier z θ = ∑' z, (a z).toReal • mFourier z θ :=
    tsum_congr fun z => by simp only [f, Complex.real_smul]
  have hfin (y z : Site) : a z * b (y - z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ha (le_tsum a z))
      (ne_top_of_le_ne_top hb (le_tsum b _))
  have hconv (y : Site) : ∑' z, f z * g (z - y) = (((a ⋆ᵣ₊ b) y).toReal : ℂ) := by
    rw [Auxiliary523.conv_eq, ENNReal.tsum_toReal_eq (hfin y), Complex.ofReal_tsum]
    refine tsum_congr fun z => ?_
    rw [ENNReal.toReal_mul, Complex.ofReal_mul]
    simp only [f, g]
    rw [← hsym (z - y), neg_sub]
  rw [← ha', ← hb', ← h]
  exact tsum_congr fun y => by rw [hconv, Complex.real_smul]

/-- The transform of a symmetric kernel is real. -/
theorem fourier_im_zero (b : Site → ℝ≥0∞) (hsym : ∀ z, b (-z) = b z)
    (θ : UnitAddTorus (Fin 6)) : (∑' z, (b z).toReal • mFourier z θ).im = 0 := by
  have h : conj (∑' z, (b z).toReal • mFourier z θ) = ∑' z, (b z).toReal • mFourier z θ := by
    rw [RCLike.conj_tsum, ← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun z => ?_
    simp only [Equiv.neg_apply, hsym, Complex.real_smul, map_mul, Complex.conj_ofReal,
      mFourier_neg, Complex.conj_conj]
  exact Complex.conj_eq_iff_im.mp h

/-! ### Sixth moments of convolutions -/

/-- The weight `|z|⁶`. -/
noncomputable def wt3 (z : Site) : ℝ≥0∞ := ENNReal.ofReal (‖latticeEuclid z‖ ^ 6)

/-- The sixth moment of a nonnegative kernel. -/
noncomputable def mom3 (f : Site → ℝ≥0∞) : ℝ≥0∞ := ∑' z, wt3 z * f z

theorem mom3_eq (f : Site → ℝ≥0∞) :
    mom3 f = ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 6) * f z := by
  unfold mom3 wt3
  rfl

theorem norm_add_pow_six (u v : EuclideanSpace ℝ (Fin 6)) :
    ‖u + v‖ ^ 6 ≤ 32 * (‖u‖ ^ 6 + ‖v‖ ^ 6) := by
  have h := norm_add_le u v
  have ha := norm_nonneg u
  have hb := norm_nonneg v
  set a := ‖u‖
  set b := ‖v‖
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h3 : (a ^ 2 + b ^ 2) ^ 3 ≤ 4 * (a ^ 6 + b ^ 6) := by
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg (a ^ 2 - b ^ 2))]
  calc ‖u + v‖ ^ 6 ≤ (a + b) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) h 6
    _ = ((a + b) ^ 2) ^ 3 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
    _ = 8 * (a ^ 2 + b ^ 2) ^ 3 := by ring
    _ ≤ 8 * (4 * (a ^ 6 + b ^ 6)) := by gcongr
    _ = _ := by ring

theorem wt3_add_le (x y : Site) : wt3 (x + y) ≤ 32 * (wt3 x + wt3 y) := by
  unfold wt3
  rw [Auxiliary523.latticeEuclid_add]
  calc _ ≤ ENNReal.ofReal (32 * (‖latticeEuclid x‖ ^ 6 + ‖latticeEuclid y‖ ^ 6)) :=
        ENNReal.ofReal_le_ofReal (norm_add_pow_six _ _)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num

theorem mom3_conv_le (f g : Site → ℝ≥0∞) :
    mom3 (f ⋆ᵣ₊ g) ≤ 32 * (mom3 f * ∑' z, g z + (∑' z, f z) * mom3 g) := by
  unfold mom3
  simp_rw [Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  have : ∀ y : Site, ∑' z, wt3 z * (f y * g (z - y)) =
      ∑' x, wt3 (y + x) * (f y * g x) := fun y => by
    rw [← (Equiv.addLeft y).tsum_eq]
    exact tsum_congr fun x => by simp
  simp_rw [this]
  calc _ ≤ ∑' y, ∑' x, 32 * ((wt3 y * f y) * g x + f y * (wt3 x * g x)) :=
        tsum_le_tsum fun y => tsum_le_tsum fun x => by
          calc wt3 (y + x) * (f y * g x) ≤ (32 * (wt3 y + wt3 x)) * (f y * g x) :=
                mul_le_mul_left (wt3_add_le y x) _
            _ = _ := by ring
    _ = _ := by
        simp_rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_right]

/-- Sixth moments of a convolution of unit-mass kernels add. -/
theorem mom3_conv_unit {f g : Site → ℝ≥0∞} (hf : ∑' z, f z = 1) (hg : ∑' z, g z = 1)
    {A B ξ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfm : mom3 f ≤ ENNReal.ofReal (A * ξ ^ 6)) (hgm : mom3 g ≤ ENNReal.ofReal (B * ξ ^ 6)) :
    mom3 (f ⋆ᵣ₊ g) ≤ ENNReal.ofReal ((32 * (A + B)) * ξ ^ 6) := by
  refine (mom3_conv_le f g).trans ?_
  rw [hf, hg, mul_one, one_mul]
  calc 32 * (mom3 f + mom3 g) ≤ 32 * (ENNReal.ofReal (A * ξ ^ 6) + ENNReal.ofReal (B * ξ ^ 6)) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

theorem axis_phase {L : ℕ} {b : ℝ≥0} (hξ : 0 < corrLength L b)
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

theorem axis_coord_bound (z : Site) :
    |((z 0 : ℤ) : ℝ)| ≤ ‖latticeEuclid z‖ := by
  simpa only [latticeEuclid, PiLp.toLp_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (latticeEuclid z) (0 : Fin 6)

theorem axial_fourier_bounds {ι : Type*} [Countable ι] {L : ℕ} {b : ℝ≥0}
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

end Auxiliary601
end Z6
