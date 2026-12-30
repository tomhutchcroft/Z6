module

public import Z6.TwoPoint.Defs

/-!
# Gaussian integrals in six dimensions
Source: `tp:gauss`.
-/

public section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace Z6.TwoPoint.Gauss

theorem finrank_vec : Module.finrank ℝ Vec = 6 := by simp

theorem integral_exp_sq {b : ℝ} (hb : 0 < b) :
    ∫ v : Vec, Real.exp (-b * ‖v‖ ^ 2) = (Real.pi / b) ^ 3 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_vec,
    ← Real.rpow_natCast]
  norm_num

theorem integrable_exp_sq {b : ℝ} (hb : 0 < b) :
    Integrable fun v : Vec => Real.exp (-b * ‖v‖ ^ 2) := by
  by_contra h
  have h1 := integral_exp_sq hb
  rw [integral_undef h] at h1
  have : 0 < (Real.pi / b) ^ 3 := by positivity
  linarith

theorem wavePhase_eq (y u : Vec) :
    wavePhase y u = Complex.exp (Complex.I * ((⟪y, u⟫ : ℝ) : ℂ)) := by
  rw [wavePhase]
  congr 3
  simp [PiLp.inner_apply, mul_comm]

/-- The plane wave has modulus one. -/
theorem norm_wavePhase (y u : Vec) : ‖wavePhase y u‖ = 1 := by
  rw [wavePhase_eq, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- The plane wave is continuous in the frequency. -/
theorem continuous_wavePhase (y : Vec) : Continuous (wavePhase y) := by
  unfold wavePhase; fun_prop

/-- The transform of a six-dimensional Gaussian. -/
theorem integral_wavePhase_exp {b : ℝ} (hb : 0 < b) (y : Vec) :
    ∫ u : Vec, wavePhase y u * ((Real.exp (-b * ‖u‖ ^ 2) : ℝ) : ℂ) =
      (((Real.pi / b) ^ 3 * Real.exp (-‖y‖ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec)
    (b := (b : ℂ)) (by simpa using hb) Complex.I y
  rw [finrank_vec] at h
  have e : ((6 : ℕ) : ℂ) / 2 = ((3 : ℕ) : ℂ) := by norm_num
  rw [e, Complex.cpow_natCast] at h
  convert h using 1
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [wavePhase_eq]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  · push_cast
    rw [Complex.I_sq]
    congr 2
    ring

theorem heat_pos {s : ℝ} (hs : 0 < s) (r : ℝ) : 0 < heat s r := by
  unfold heat; positivity

/-- Source: `tp:gauss`: the inverse integral with the heat multiplier. -/
theorem inv_heat {s : ℝ} (hs : 0 < s) (y : Vec) :
    ∫ u : Vec, wavePhase y u * ((Real.exp (-(s / 12) * ‖u‖ ^ 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ 6 * heat s ‖y‖ : ℝ) : ℂ) := by
  rw [integral_wavePhase_exp (by positivity)]
  congr 1
  have e : -‖y‖ ^ 2 / (4 * (s / 12)) = -3 * ‖y‖ ^ 2 / s := by field_simp; ring
  rw [heat, e]
  have hp := Real.pi_pos
  field_simp
  ring

theorem gauss_eq {d : ℝ} (hd : 0 < d) (y : Vec) :
    gauss d y = (1 / (2 * Real.pi * d ^ 2)) ^ 3 * Real.exp (-(1 / (2 * d ^ 2)) * ‖y‖ ^ 2) := by
  have hp := Real.pi_pos
  rw [gauss, heat]
  congr 2
  · field_simp; ring
  · field_simp; ring

theorem gauss_pos {d : ℝ} (hd : 0 < d) (y : Vec) : 0 < gauss d y := heat_pos (by positivity) _

theorem integrable_gauss {d : ℝ} (hd : 0 < d) : Integrable (gauss d) := by
  have : gauss d = fun y : Vec => (1 / (2 * Real.pi * d ^ 2)) ^ 3 *
      Real.exp (-(1 / (2 * d ^ 2)) * ‖y‖ ^ 2) := funext (gauss_eq hd)
  rw [this]
  exact (integrable_exp_sq (by positivity)).const_mul _

theorem integral_gauss {d : ℝ} (hd : 0 < d) : ∫ y : Vec, gauss d y = 1 := by
  simp_rw [gauss_eq hd]
  rw [integral_const_mul, integral_exp_sq (by positivity)]
  have hp := Real.pi_pos
  field_simp

theorem invG_zero {d : ℝ} (hd : 0 < d) (y : Vec) : invG d 0 y = (gauss d y : ℂ) := by
  have h := inv_heat (s := 6 * d ^ 2) (by positivity) y
  have e : ∀ u : Vec, wavePhase y u *
      ((Real.exp (-(d^2) * ‖u‖^2 / 2) * profilePsi u ^ 0 : ℝ) : ℂ) =
      wavePhase y u * ((Real.exp (-(6 * d ^ 2 / 12) * ‖u‖ ^ 2) : ℝ) : ℂ) := fun u => by
    rw [pow_zero, mul_one]
    congr 4
    ring
  rw [invG]
  simp_rw [e]
  rw [h, gauss]
  have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast at hp ⊢
  field_simp

/-- Source: `tp:gauss`: the addition rule. -/
theorem conv_gauss {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (y : Vec) :
    (∫ u : Vec, gauss d u * gauss a (y-u)) = gauss (Real.sqrt (d^2+a^2)) y := by
  have hda : 0 < d ^ 2 + a ^ 2 := by positivity
  set c : ℝ := d ^ 2 / (d ^ 2 + a ^ 2) with hc
  set b : ℝ := (d ^ 2 + a ^ 2) / (2 * d ^ 2 * a ^ 2) with hb
  have e : ∀ u : Vec, gauss d u * gauss a (y - u) =
      ((1 / (2 * Real.pi * d ^ 2)) ^ 3 * (1 / (2 * Real.pi * a ^ 2)) ^ 3 *
        Real.exp (-(1 / (2 * (d ^ 2 + a ^ 2))) * ‖y‖ ^ 2)) *
        Real.exp (-b * ‖u - c • y‖ ^ 2) := fun u => by
    rw [gauss_eq hd, gauss_eq ha]
    have h1 : ∀ p q r s t v : ℝ, r + s = t + v →
        p * Real.exp r * (q * Real.exp s) = p * q * Real.exp t * Real.exp v := by
      intro p q r s t v h
      calc p * Real.exp r * (q * Real.exp s) = p * q * (Real.exp r * Real.exp s) := by ring
        _ = p * q * (Real.exp t * Real.exp v) := by rw [← Real.exp_add, h, Real.exp_add]
        _ = _ := by ring
    apply h1
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_comm u y, hb, hc]
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : Vec => Real.exp (-b * ‖u‖ ^ 2)),
    integral_exp_sq (by positivity), gauss_eq (by positivity), Real.sq_sqrt hda.le, hb]
  have hp := Real.pi_pos
  field_simp

end Z6.TwoPoint.Gauss
