module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Foundations.FlowVariables

/-!
# Radial law of the profile `ψ` under the clock radial measure

Polar coordinates in dimension six (`integral_fun_norm_addHaar`) reduce the Euclidean integral to
`∫₀^∞ y⁵ Φ(ρ y) ρ(y)⁴ dy` with `ρ(y) = 1/(1+y²/12)`; the decreasing change of variables `r = ρ(y)`
turns this into the integral against `3(1-r)² dr` on `(0,1)`.
-/

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

namespace Auxiliary679

/-- The radial profile `ρ y = 1/(1+y²/12)`. -/
private noncomputable def rho (y : ℝ) : ℝ := 1 / (1 + y ^ 2 / 12)

private lemma rho_hasDeriv (y : ℝ) :
    HasDerivAt rho (-(y / 6) / (1 + y ^ 2 / 12) ^ 2) y := by
  have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 12) (y / 6) y := by
    have := ((hasDerivAt_pow 2 y).div_const 12).const_add 1
    convert this using 1
    simp
    ring
  have h2 := h.inv (by positivity)
  have : rho = fun y : ℝ => (1 + y ^ 2 / 12)⁻¹ := by
    funext y; simp [rho]
  rw [this]
  convert h2 using 1

private lemma rho_image : rho '' Set.Ioi (0 : ℝ) = Set.Ioo 0 1 := by
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (0 : ℝ) < y := hy
    have hy2 : 0 < y ^ 2 := by positivity
    have hd : 0 < 1 + y ^ 2 / 12 := by positivity
    refine ⟨by unfold rho; exact div_pos one_pos hd, ?_⟩
    unfold rho
    rw [div_lt_one hd]
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨Real.sqrt (12 * (1 / r - 1)), ?_, ?_⟩
    · apply Real.sqrt_pos.2
      have : 1 < 1 / r := by rw [lt_div_iff₀ h0]; linarith
      linarith
    · have hnn : 0 ≤ 12 * (1 / r - 1) := by
        have : 1 < 1 / r := by rw [lt_div_iff₀ h0]; linarith
        linarith
      unfold rho
      rw [Real.sq_sqrt hnn]
      field_simp
      ring

private lemma rho_injOn : Set.InjOn rho (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb h
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  unfold rho at h
  have h1 : 0 < 1 + a ^ 2 / 12 := by positivity
  have h2 : 0 < 1 + b ^ 2 / 12 := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne'] at h
  have : a ^ 2 = b ^ 2 := by linarith
  exact (pow_left_inj₀ ha'.le hb'.le (by norm_num)).1 this

/-- The pointwise Jacobian identity. -/
private lemma jac_identity {y : ℝ} (hy : 0 < y) :
    y ^ 5 * (rho y) ^ 4 =
      288 * (|(-(y / 6) / (1 + y ^ 2 / 12) ^ 2)| * (3 * (1 - rho y) ^ 2)) := by
  have hd : 0 < 1 + y ^ 2 / 12 := by positivity
  have e : |(-(y / 6) / (1 + y ^ 2 / 12) ^ 2)| = (y / 6) / (1 + y ^ 2 / 12) ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  rw [e]
  unfold rho
  field_simp
  ring

private lemma rho_hasDerivWithin (y : ℝ) (s : Set ℝ) :
    HasDerivWithinAt rho (-(y / 6) / (1 + y ^ 2 / 12) ^ 2) s y :=
  (rho_hasDeriv y).hasDerivWithinAt

private lemma c_mul (c : ℝ) (hc : c = 1 / ((2 * Real.pi) ^ 6 * continuumC4)) :
    c * (6 * (Real.pi ^ 3 / 6)) = 1 / 288 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hc, continuumC4]
  field_simp
  norm_num

end Auxiliary679

open Auxiliary679 in
/-- The Euclidean integral uses the normalized omegaMeasure. -/
theorem clock_radial_profile_pushforward_integral
    {𝕜 : Type*} [RCLike 𝕜] (Φ : ℝ → 𝕜)
    (hΦ : Measurable Φ) (hInt : Integrable Φ clockRadialMeasure) :
    Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
    (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
      ∫ r, Φ r ∂clockRadialMeasure := by
  have _hΦ := hΦ
  set g : ℝ → 𝕜 := fun r => (3 * (1 - r) ^ 2 : ℝ) • Φ r with hg
  set F : ℝ → 𝕜 := fun y => Φ (rho y) * ((rho y ^ 4 : ℝ) : 𝕜) with hF
  have hmeas : Measurable fun r : ℝ => ENNReal.ofReal (3 * (1 - r) ^ 2) := by fun_prop
  have hlt : ∀ᵐ r ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ENNReal.ofReal (3 * (1 - r) ^ 2) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hdens : ∀ r : ℝ, (ENNReal.ofReal (3 * (1 - r) ^ 2)).toReal = 3 * (1 - r) ^ 2 := fun r =>
    ENNReal.toReal_ofReal (by positivity)
  have hA : ∫ r, Φ r ∂clockRadialMeasure = ∫ r in Set.Ioo (0 : ℝ) 1, g r := by
    unfold clockRadialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    simp only [hdens, hg]
  have hB : IntegrableOn g (Set.Ioo (0 : ℝ) 1) := by
    unfold clockRadialMeasure at hInt
    rw [integrable_withDensity_iff_integrable_smul' hmeas hlt] at hInt
    have h := hInt
    simp only [hdens] at h
    exact h
  have hC : IntegrableOn (fun y => |(-(y / 6) / (1 + y ^ 2 / 12) ^ 2)| • g (rho y))
      (Set.Ioi (0 : ℝ)) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun y _ => rho_hasDerivWithin y _) rho_injOn, rho_image]
    exact hB
  have hD : ∫ r in Set.Ioo (0 : ℝ) 1, g r =
      ∫ y in Set.Ioi (0 : ℝ), |(-(y / 6) / (1 + y ^ 2 / 12) ^ 2)| • g (rho y) := by
    rw [← rho_image]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun y _ => rho_hasDerivWithin y _) rho_injOn g
  have hE : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (6 - 1) • F y =
      (288 : ℝ) • (|(-(y / 6) / (1 + y ^ 2 / 12) ^ 2)| • g (rho y)) := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    have := jac_identity hy'
    simp only [hF, hg]
    have h2 := congrArg (fun x : ℝ => (x : 𝕜)) this
    push_cast at h2
    norm_num only [Nat.add_one_sub_one]
    simp only [RCLike.real_smul_eq_coe_mul]
    push_cast
    linear_combination (Φ (rho y)) * h2
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6 := by simp
  have hpsi : (fun w : EuclideanSpace ℝ (Fin 6) =>
      Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) = fun w => F ‖w‖ := rfl
  set c : ℝ := 1 / ((2 * Real.pi) ^ 6 * continuumC4) with hc
  have hcpos : 0 < c := by
    rw [hc, continuumC4]; positivity
  have hom : omegaMeasure = ENNReal.ofReal c • volume := rfl
  have hI : Integrable (fun w : EuclideanSpace ℝ (Fin 6) => F ‖w‖) volume := by
    rw [integrable_fun_norm_addHaar, hdim]
    have h288 : IntegrableOn (fun y => (288 : ℝ) •
        (|(-(y / 6) / (1 + y ^ 2 / 12) ^ 2)| • g (rho y))) (Set.Ioi (0 : ℝ)) := Integrable.smul (288 : ℝ) hC
    exact IntegrableOn.congr_fun h288 (fun y hy => (hE y hy).symm) measurableSet_Ioi
  rw [hpsi, hom]
  refine ⟨hI.smul_measure (by simp), ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hcpos.le,
    integral_fun_norm_addHaar volume F, hdim, hA, hD]
  rw [setIntegral_congr_fun measurableSet_Ioi hE, integral_smul]
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 6))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1) = Real.pi ^ 3 / 6 := by
    have := InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℝ (Fin 6))
      (k := 3) (by simp) 0 1
    rw [Measure.real, this, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  rw [hball, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_smul]
  have hk := c_mul c hc
  have : c * ((6 : ℕ) : ℝ) * (Real.pi ^ 3 / 6) * 288 = 1 := by
    push_cast
    linear_combination 288 * hk
  rw [this, one_smul]

end Z6

end
