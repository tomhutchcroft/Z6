module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw

/-!
# Continuum integrals of the profile `ψ`

For real `r > 3`, `ψ^r` is integrable on `ℝ⁶` and `∫ ψ^r dw/(2π)⁶ = 27/(π³ (r-1)(r-2)(r-3))`; at
`r = 4` this is `C₄`.

Proof: polar coordinates (`integral_fun_norm_addHaar`), the substitutions `t = y²`, `u = t/12`,
and the elementary integrals `∫₀^∞ (1+u)^a du = -1/(a+1)` for `a < -1`.
-/

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology

universe u

public section

namespace Z6

namespace Auxiliary15

/-- Shifted power integrals on `(0, ∞)`. -/
lemma shift_rpow {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun u : ℝ => (1 + u) ^ a) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (1 + u) ^ a = -1 / (a + 1) := by
  set h : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun t => t ^ a) with hh
  have hint : Integrable h := by
    rw [hh, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt ha one_pos
  have hshift : ∀ u : ℝ, h (u + 1) = (Ioi (0 : ℝ)).indicator (fun u => (1 + u) ^ a) u := by
    intro u
    by_cases hu : 0 < u
    · have : u + 1 ∈ Ioi (1 : ℝ) := by simp [hu]
      simp [hh, indicator_of_mem this, indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu), add_comm]
    · have : u + 1 ∉ Ioi (1 : ℝ) := by simpa using hu
      simp [hh, indicator_of_notMem this, indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]
  have hfun : (fun u : ℝ => h (u + 1)) = (Ioi (0 : ℝ)).indicator (fun u => (1 + u) ^ a) :=
    funext hshift
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Ioi, ← hfun]
    exact hint.comp_add_right 1
  · rw [← integral_indicator measurableSet_Ioi, ← hfun, integral_add_right_eq_self h 1,
      hh, integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt ha one_pos]
    simp [neg_div]

/-- The reduced one-dimensional profile. -/
noncomputable def gProf (r u : ℝ) : ℝ := u ^ 2 * (1 + u) ^ (-r)

lemma gProf_eq {r u : ℝ} (hu : 0 < u) :
    gProf r u = (1 + u) ^ (2 - r) - 2 * (1 + u) ^ (1 - r) + (1 + u) ^ (-r) := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have e2 : (1 + u) ^ (2 - r) = (1 + u) ^ (2 : ℝ) * (1 + u) ^ (-r) := by
    rw [sub_eq_add_neg, Real.rpow_add h1]
  have e1 : (1 + u) ^ (1 - r) = (1 + u) ^ (1 : ℝ) * (1 + u) ^ (-r) := by
    rw [sub_eq_add_neg, Real.rpow_add h1]
  rw [e2, e1, gProf, Real.rpow_two, Real.rpow_one]
  ring

lemma gProf_int {r : ℝ} (hr : 3 < r) :
    IntegrableOn (gProf r) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), gProf r u = 2 / ((r - 1) * (r - 2) * (r - 3)) := by
  obtain ⟨i2, v2⟩ := shift_rpow (a := 2 - r) (by linarith)
  obtain ⟨i1, v1⟩ := shift_rpow (a := 1 - r) (by linarith)
  obtain ⟨i0, v0⟩ := shift_rpow (a := -r) (by linarith)
  have hcongr : EqOn (gProf r) (fun u => (1 + u) ^ (2 - r) - 2 * (1 + u) ^ (1 - r)
      + (1 + u) ^ (-r)) (Ioi 0) := fun u hu => gProf_eq hu
  have hI : IntegrableOn (fun u : ℝ => (1 + u) ^ (2 - r) - 2 * (1 + u) ^ (1 - r)
      + (1 + u) ^ (-r)) (Ioi 0) := (i2.sub (i1.const_mul 2)).add i0
  refine ⟨hI.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  have hA := integral_add (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun u : ℝ => (1 + u) ^ (2 - r) - 2 * (1 + u) ^ (1 - r)) (g := fun u => (1 + u) ^ (-r))
    (i2.sub (i1.const_mul 2)) i0
  have hB := integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun u : ℝ => (1 + u) ^ (2 - r)) (g := fun u => 2 * (1 + u) ^ (1 - r))
    i2 (i1.const_mul 2)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hA, hB, integral_const_mul, v2, v1, v0]
  have h1 : r - 1 ≠ 0 := by linarith
  have h2 : r - 2 ≠ 0 := by linarith
  have h3 : r - 3 ≠ 0 := by linarith
  have e1 : 2 - r + 1 = -(r - 3) := by ring
  have e2 : 1 - r + 1 = -(r - 2) := by ring
  have e3 : -r + 1 = -(r - 1) := by ring
  rw [e1, e2, e3]
  field_simp
  ring

/-- The radial profile in the variable `y`. -/
noncomputable def fRad (r y : ℝ) : ℝ := (1 / (1 + y ^ 2 / 12)) ^ r

lemma fRad_eq (r y : ℝ) :
    y ^ 5 * fRad r y = (|(2 : ℝ)| * y ^ ((2 : ℝ) - 1)) • (72 * gProf r (12⁻¹ * y ^ (2 : ℝ))) := by
  have h1 : (0 : ℝ) < 1 + y ^ 2 / 12 := by positivity
  have e : (1 / (1 + y ^ 2 / 12)) ^ r = (1 + y ^ 2 / 12) ^ (-r) := by
    rw [one_div, Real.inv_rpow h1.le, Real.rpow_neg h1.le]
  have e2 : (12⁻¹ * y ^ (2 : ℝ)) = y ^ 2 / 12 := by
    rw [Real.rpow_two]; ring
  rw [fRad, e, e2, gProf, smul_eq_mul]
  have e3 : y ^ ((2 : ℝ) - 1) = y := by norm_num
  rw [e3, abs_of_pos (by norm_num : (0 : ℝ) < 2), show (1 + y ^ 2 / 12) = 1 + y ^ 2 / 12 from rfl]
  ring

lemma radial {r : ℝ} (hr : 3 < r) :
    IntegrableOn (fun y : ℝ => y ^ 5 * fRad r y) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), y ^ 5 * fRad r y = 1728 / ((r - 1) * (r - 2) * (r - 3)) := by
  obtain ⟨hi, hv⟩ := gProf_int hr
  have hb : (0 : ℝ) < 12⁻¹ := by norm_num
  have hi1 : IntegrableOn (fun t : ℝ => gProf r (12⁻¹ * t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (gProf r) 0 hb]
    simpa using hi
  have hi2 : IntegrableOn (fun t : ℝ => 72 * gProf r (12⁻¹ * t)) (Ioi 0) := hi1.const_mul 72
  have hfun : (fun y : ℝ => y ^ 5 * fRad r y) = fun y : ℝ =>
      (|(2 : ℝ)| * y ^ ((2 : ℝ) - 1)) • (72 * gProf r (12⁻¹ * y ^ (2 : ℝ))) :=
    funext (fRad_eq r)
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (integrableOn_Ioi_comp_rpow_iff (fun t : ℝ => 72 * gProf r (12⁻¹ * t))
      (by norm_num : (2 : ℝ) ≠ 0)).2 hi2
  · rw [hfun, integral_comp_rpow_Ioi (fun t : ℝ => 72 * gProf r (12⁻¹ * t))
      (by norm_num : (2 : ℝ) ≠ 0), integral_const_mul, integral_comp_mul_left_Ioi _ 0 hb]
    simp only [mul_zero, smul_eq_mul, inv_inv]
    rw [hv]
    have h1 : r - 1 ≠ 0 := by linarith
    have h2 : r - 2 ≠ 0 := by linarith
    have h3 : r - 3 ≠ 0 := by linarith
    field_simp
    norm_num

end Auxiliary15

/-- **Continuum integrals.** For real `r > 3`, `ψ^r` is integrable on `ℝ⁶` and `∫ ψ(w)^r dw/(2π)⁶ =
27/(π³ (r-1)(r-2)(r-3))`; at `r = 4` this is `C₄`. -/
theorem continuum_integrals :
    (∀ r : ℝ, 3 < r →
      Integrable (fun w : EuclideanSpace ℝ (Fin 6) => profilePsi w ^ r) ∧
      (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ r) / (2 * Real.pi) ^ 6 =
        27 / (Real.pi ^ 3 * ((r - 1) * (r - 2) * (r - 3)))) ∧
    (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (4 : ℝ)) / (2 * Real.pi) ^ 6 =
      continuumC4 := by
  have key : ∀ r : ℝ, 3 < r →
      Integrable (fun w : EuclideanSpace ℝ (Fin 6) => profilePsi w ^ r) ∧
      (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ r) / (2 * Real.pi) ^ 6 =
        27 / (Real.pi ^ 3 * ((r - 1) * (r - 2) * (r - 3))) := by
    intro r hr
    obtain ⟨hi, hv⟩ := Auxiliary15.radial hr
    have hpsi : (fun w : EuclideanSpace ℝ (Fin 6) => profilePsi w ^ r) =
        fun w => Auxiliary15.fRad r ‖w‖ := by
      funext w; rfl
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6 := by simp
    refine ⟨?_, ?_⟩
    · rw [hpsi]
      refine (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 6)))
        (f := Auxiliary15.fRad r)).2 ?_
      rw [hdim]
      simpa using hi
    · rw [hpsi, integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 6)))
        (Auxiliary15.fRad r), hdim]
      have hball : (volume : Measure (EuclideanSpace ℝ (Fin 6))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1) = Real.pi ^ 3 / 6 := by
        have := InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℝ (Fin 6))
          (k := 3) (by simp) 0 1
        rw [Measure.real, this, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (by positivity)]
        norm_num [Nat.factorial]
      rw [hball]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have e5 : ∫ y in Ioi (0 : ℝ), y ^ (6 - 1) * Auxiliary15.fRad r y =
          ∫ y in Ioi (0 : ℝ), y ^ 5 * Auxiliary15.fRad r y := rfl
      rw [e5, hv]
      have h1 : r - 1 ≠ 0 := by linarith
      have h2 : r - 2 ≠ 0 := by linarith
      have h3 : r - 3 ≠ 0 := by linarith
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      norm_num
  refine ⟨key, ?_⟩
  have h4 := (key 4 (by norm_num)).2
  rw [h4, continuumC4]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  norm_num
  field_simp
  norm_num

end Z6
