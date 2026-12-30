/-
Parts of this file are adapted, with changes, from:
* lean/Z6/ISE/AldousMassIntegral.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Gaussian-square mixing integral

This file proves the elementary `K` of order one half integral used to mix the unit-mass
reduced-tree law by the square of a standard Gaussian. The proof uses only the Gaussian integral
and the substitutions `t ↦ x / t` and `t ↦ t - x / t`.
-/

public section
noncomputable section

open Set MeasureTheory

namespace Z6.ISE

/-- The positive-line exponent transformed by the two substitutions below. -/
def massMixingKernel (x t : ℝ) : ℝ := Real.exp (-(t ^ 2 + x ^ 2 / t ^ 2) / 2)

/-- Derivative of `t ↦ x / t` in the normalization used for the Jacobian. -/
theorem hasDerivAt_massRecip (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => x / t) (-x / t ^ 2) t := by
  convert (hasDerivAt_const t x).fun_div (hasDerivAt_id t) ht using 1 <;> simp

/-- Derivative of `t ↦ t - x / t` in the normalization used for the Jacobian. -/
theorem hasDerivAt_massShift (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => t - x / t) (1 + x / t ^ 2) t := by
  convert (hasDerivAt_id' t).fun_sub (hasDerivAt_massRecip x ht) using 1
  ring

theorem injOn_massRecip {x : ℝ} (hx : 0 < x) : InjOn (fun t => x / t) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hid : x / a - x / b = x * (b - a) / (a * b) := by
    field_simp [ha0, hb0]
  have hz : x / a - x / b = 0 := sub_eq_zero.mpr hab
  rw [hid] at hz
  rcases (div_eq_zero_iff.mp hz) with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact (hx.ne' h).elim
    · linarith
  · exact ((mul_ne_zero ha0 hb0) h).elim

theorem image_massRecip (x : ℝ) (hx : 0 < x) : (fun t => x / t) '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact div_pos hx ht
  · intro hy
    refine ⟨x / y, div_pos hx hy, ?_⟩
    field_simp [hx.ne', ne_of_gt hy]

theorem injOn_massShift {x : ℝ} (hx : 0 < x) : InjOn (fun t => t - x / t) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hid : (a - b) * (a * b + x) = a * b * (a - x / a - (b - x / b)) := by
    field_simp [ha0, hb0]
    ring
  change a - x / a = b - x / b at hab
  have hz : (a - b) * (a * b + x) = 0 := by rw [hid, hab]; ring
  rcases mul_eq_zero.mp hz with h | h
  · linarith
  · have : 0 < a * b + x := add_pos (mul_pos ha hb) hx
    exact (this.ne' h).elim

theorem image_massShift {x : ℝ} (hx : 0 < x) : (fun t => t - x / t) '' Ioi 0 = univ := by
  ext y
  simp only [mem_image, mem_Ioi, mem_univ, iff_true]
  let t : ℝ := (y + Real.sqrt (y ^ 2 + 4 * x)) / 2
  have hs : |y| < Real.sqrt (y ^ 2 + 4 * x) := by
    rw [← Real.sqrt_sq_eq_abs y]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) (by nlinarith)
  have ht : 0 < t := by
    have hy' : -y ≤ |y| := neg_le_abs y
    dsimp [t]
    linarith
  refine ⟨t, ht, ?_⟩
  have hs2 : Real.sqrt (y ^ 2 + 4 * x) ^ 2 = y ^ 2 + 4 * x :=
    Real.sq_sqrt (by positivity)
  change t - x / t = y
  field_simp [ne_of_gt ht]
  dsimp [t]
  nlinarith [hs2]

theorem massMixingKernel_recip (x : ℝ) {t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    massMixingKernel x (x / t) = massMixingKernel x t := by
  unfold massMixingKernel
  congr 1
  field_simp [hx.ne', ne_of_gt ht]
  ring

theorem massMixingKernel_shift (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(t - x / t) ^ 2 / 2) = Real.exp x * massMixingKernel x t := by
  unfold massMixingKernel
  rw [← Real.exp_add]
  congr 1
  field_simp [ne_of_gt ht]
  ring

/-- The sum of the two Jacobian-weighted kernels. -/
def massMixingSum (x t : ℝ) : ℝ :=
  massMixingKernel x t + (x / t ^ 2) * massMixingKernel x t

/-- Pointwise Jacobian identity for `t ↦ x / t`. -/
theorem massMixingSum_recip_jacobian {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 < t) :
    |-x / t ^ 2| • massMixingKernel x (x / t) = (x / t ^ 2) * massMixingKernel x t := by
  rw [abs_div, abs_neg, abs_of_pos hx, abs_of_pos (pow_pos ht 2), smul_eq_mul,
    massMixingKernel_recip x hx ht]

/-- Pointwise Jacobian identity for `t ↦ t - x / t`, including the factor `exp (-x)`. -/
theorem massMixingSum_shift_jacobian {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 < t) :
    |1 + x / t ^ 2| • (Real.exp (-x) * Real.exp (-(t - x / t) ^ 2 / 2)) =
      massMixingSum x t := by
  have habs : |1 + x / t ^ 2| = 1 + x / t ^ 2 :=
    abs_of_pos (add_pos zero_lt_one (div_pos hx (pow_pos ht 2)))
  have hexp : Real.exp (-x) * Real.exp (-(t - x / t) ^ 2 / 2) = massMixingKernel x t := by
    rw [massMixingKernel_shift x ht, ← mul_assoc, ← Real.exp_add]
    simp
  rw [habs, smul_eq_mul, hexp]
  unfold massMixingSum
  ring

/-- The transformed Gaussian computation supplies integrability of the Jacobian-weighted sum. -/
theorem integrableOn_massMixingSum {x : ℝ} (hx : 0 < x) :
    IntegrableOn (massMixingSum x) (Ioi 0) := by
  have hg : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by
    refine (integrable_exp_neg_mul_sq (show 0 < (1 / 2 : ℝ) by norm_num)).congr
      (Filter.Eventually.of_forall fun u => ?_)
    change Real.exp (-(1 / 2 : ℝ) * u ^ 2) = Real.exp (-u ^ 2 / 2)
    rw [show -(1 / 2 : ℝ) * u ^ 2 = -u ^ 2 / 2 by ring]
  have hgx : Integrable (fun u : ℝ => Real.exp (-x) * Real.exp (-u ^ 2 / 2)) := hg.const_mul _
  have hbase : IntegrableOn (fun u : ℝ => Real.exp (-x) * Real.exp (-u ^ 2 / 2))
      ((fun t => t - x / t) '' Ioi 0) := by
    rw [image_massShift hx]
    exact hgx.integrableOn
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (hasDerivAt_massShift x (ne_of_gt ht)).hasDerivWithinAt)
    (injOn_massShift hx) (fun u : ℝ => Real.exp (-x) * Real.exp (-u ^ 2 / 2))).1 hbase
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact massMixingSum_shift_jacobian hx ht

theorem integrableOn_massMixingKernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (massMixingKernel x) (Ioi 0) := by
  refine (integrableOn_massMixingSum hx).mono' ?_ ?_
  · have hm : Measurable (massMixingKernel x) := by
      unfold massMixingKernel
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,
      abs_of_pos (show 0 < massMixingKernel x t from Real.exp_pos _)]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hx.le (sq_nonneg t)) (Real.exp_pos _).le)

theorem integrableOn_massMixingKernel_mul {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => (x / t ^ 2) * massMixingKernel x t) (Ioi 0) := by
  refine (integrableOn_massMixingSum hx).mono' ?_ ?_
  · have hm : Measurable (fun t => (x / t ^ 2) * massMixingKernel x t) := by
      unfold massMixingKernel
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hn : 0 ≤ (x / t ^ 2) * massMixingKernel x t :=
      mul_nonneg (div_nonneg hx.le (sq_nonneg t)) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Reciprocal substitution identifies the two kernel integrals. -/
theorem integral_massMixingKernel_recip {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi 0, massMixingKernel x t) =
      ∫ t in Ioi 0, (x / t ^ 2) * massMixingKernel x t := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (hasDerivAt_massRecip x (ne_of_gt ht)).hasDerivWithinAt)
    (injOn_massRecip hx) (massMixingKernel x)
  rw [image_massRecip x hx] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  exact massMixingSum_recip_jacobian hx ht

/-- The standard Gaussian integral in the exponent convention used here. -/
theorem integral_standardGaussian : ∫ u : ℝ, Real.exp (-u ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  calc
    (∫ u : ℝ, Real.exp (-u ^ 2 / 2)) = ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      congr 1
      funext u
      congr 1
      ring
    _ = Real.sqrt (Real.pi / (1 / 2 : ℝ)) := integral_gaussian _
    _ = Real.sqrt (2 * Real.pi) := by
      rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]

/-- The shifted substitution evaluates the sum of the two kernel integrals. -/
theorem integral_massMixingSum {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi 0, massMixingSum x t) = Real.exp (-x) * Real.sqrt (2 * Real.pi) := by
  have hg : ∫ u : ℝ, Real.exp (-x) * Real.exp (-u ^ 2 / 2) =
      Real.exp (-x) * Real.sqrt (2 * Real.pi) := by
    rw [integral_const_mul, integral_standardGaussian]
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (hasDerivAt_massShift x (ne_of_gt ht)).hasDerivWithinAt)
    (injOn_massShift hx) (fun u : ℝ => Real.exp (-x) * Real.exp (-u ^ 2 / 2))
  rw [image_massShift hx] at h
  calc
    (∫ t in Ioi 0, massMixingSum x t) =
        ∫ t in Ioi 0, |1 + x / t ^ 2| •
          (Real.exp (-x) * Real.exp (-(t - x / t) ^ 2 / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      exact (massMixingSum_shift_jacobian hx ht).symm
    _ = ∫ u : ℝ, Real.exp (-x) * Real.exp (-u ^ 2 / 2) := by
      simpa only [Measure.restrict_univ] using h.symm
    _ = Real.exp (-x) * Real.sqrt (2 * Real.pi) := hg

/-- The mixed integral with weight `x / t²`. -/
theorem integral_massMixingKernel_mul {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi 0, (x / t ^ 2) * massMixingKernel x t) =
      Real.exp (-x) * Real.sqrt (2 * Real.pi) / 2 := by
  have hsum : (∫ t in Ioi 0, massMixingKernel x t) +
      (∫ t in Ioi 0, (x / t ^ 2) * massMixingKernel x t) =
        Real.exp (-x) * Real.sqrt (2 * Real.pi) := by
    rw [← integral_add (integrableOn_massMixingKernel hx) (integrableOn_massMixingKernel_mul hx)]
    exact integral_massMixingSum hx
  have heq := integral_massMixingKernel_recip hx
  linarith

/-- The `K` of order one half mass integral:
`∫₀^∞ M^(-3/2) exp (-M/2 - x²/(2M)) dM = √(2π) x⁻¹ exp (-x)` for `x > 0`. -/
theorem integral_inverseGaussian_half {x : ℝ} (hx : 0 < x) :
    (∫ M in Ioi 0, M ^ (-3 / 2 : ℝ) * Real.exp (-M / 2 - x ^ 2 / (2 * M))) =
      Real.sqrt (2 * Real.pi) * x⁻¹ * Real.exp (-x) := by
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun M : ℝ => M ^ (-3 / 2 : ℝ) * Real.exp (-M / 2 - x ^ 2 / (2 * M)))
    (show 0 < (2 : ℝ) by norm_num)
  calc
    (∫ M in Ioi 0, M ^ (-3 / 2 : ℝ) * Real.exp (-M / 2 - x ^ 2 / (2 * M))) =
        ∫ t in Ioi 0, (2 * t ^ (2 - 1 : ℝ)) •
          ((t ^ (2 : ℝ)) ^ (-3 / 2 : ℝ) *
            Real.exp (-(t ^ (2 : ℝ)) / 2 - x ^ 2 / (2 * (t ^ (2 : ℝ))))) := hsub.symm
    _ = ∫ t in Ioi 0, (2 / x) * ((x / t ^ 2) * massMixingKernel x t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, smul_eq_mul,
        ← Real.rpow_mul ht0.le]
      norm_num [Real.rpow_neg, ht0.le, Real.rpow_natCast]
      unfold massMixingKernel
      field_simp [hx.ne', ne_of_gt ht0]
      ring_nf
    _ = (2 / x) * (∫ t in Ioi 0, (x / t ^ 2) * massMixingKernel x t) := by
      rw [integral_const_mul]
    _ = Real.sqrt (2 * Real.pi) * x⁻¹ * Real.exp (-x) := by
      rw [integral_massMixingKernel_mul hx]
      field_simp [hx.ne']

/-- The Gaussian-square mixing integral: for `s > 0`, `(s / √(2π)) ∫₀^∞ m^(-3/2) exp (-(m + s²/m)/2)
dm = exp (-s)`. -/
theorem mixing_integral {s : ℝ} (hs : 0 < s) :
    s / Real.sqrt (2 * Real.pi) *
        ∫ m in Ioi 0, m ^ (-3 / 2 : ℝ) * Real.exp (-(m + s ^ 2 / m) / 2) =
      Real.exp (-s) := by
  have h : ∀ m : ℝ, -(m + s ^ 2 / m) / 2 = -m / 2 - s ^ 2 / (2 * m) := fun m => by
    rcases eq_or_ne m 0 with rfl | hm <;> [simp; (field_simp; ring)]
  simp_rw [h, integral_inverseGaussian_half hs]
  have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp

end Z6.ISE
