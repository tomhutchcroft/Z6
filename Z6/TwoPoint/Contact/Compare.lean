module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Contact.Fixed
public import Z6.Proofs.SeparatedTripleDampedTransportAux5

/-!
# Comparison with the continuum integrals
Source: `tp:square`, step 3.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

theorem psi_pos (w : Vec) : 0 < profilePsi w := by unfold profilePsi; positivity

theorem psi_le_one (w : Vec) : profilePsi w ≤ 1 := by
  unfold profilePsi
  apply div_le_one_of_le₀ _ (by positivity)
  have : 0 ≤ ‖w‖^2 / 12 := by positivity
  linarith

theorem continuous_psi : Continuous profilePsi := by
  unfold profilePsi
  refine Continuous.div continuous_const (by fun_prop) fun w => ?_
  positivity

/-- The three Gaussian integrals cancel to order `d²`. -/
theorem cancel : ∃ C : ℝ, 0 < C ∧ ∀ d ∈ Ioc (0 : ℝ) 1,
    continuumC4 + ∫ w, gw d w * profilePsi w ^ 4 ∂gm d - 2 * ∫ w, profilePsi w ^ 4 ∂gm d ≤
      C * d^2 := by
  obtain ⟨-, h4, C, hC, h⟩ := gaussianFormulas
  refine ⟨C, hC, fun d hd => (le_of_eq ?_).trans (h d hd)⟩
  have hpi : (0 : ℝ) < (2 * Real.pi)^6 := by positivity
  have hi : Integrable (fun u : Vec => profilePsi u ^ 4) := by
    by_contra hn
    rw [integral_undef hn, zero_div, continuumC4] at h4
    have : (0:ℝ) < 9 / (2 * Real.pi ^ 3) := by positivity
    linarith
  have hb : ∀ k : ℕ, Integrable (fun u : Vec => gw d u ^ k * profilePsi u ^ 4) := by
    intro k
    refine hi.mono' (((continuous_gw d).pow k).mul (continuous_psi.pow 4)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    have h1 := gw_pos d u
    have h2 := psi_pos u
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h1.le (gw_le_one d u))
  have e : ∀ u : Vec, (1 - Real.exp (-(d^2) * ‖u‖^2 / 2))^2 * profilePsi u ^ 4 =
      profilePsi u ^ 4 - 2 * (gw d u ^ 1 * profilePsi u ^ 4) + gw d u ^ 2 * profilePsi u ^ 4 := by
    intro u; rw [← gw]; ring
  simp_rw [e]
  have s1 : (∫ u : Vec, (profilePsi u ^ 4 - 2 * (gw d u ^ 1 * profilePsi u ^ 4) +
      gw d u ^ 2 * profilePsi u ^ 4)) =
      (∫ u : Vec, (profilePsi u ^ 4 - 2 * (gw d u ^ 1 * profilePsi u ^ 4))) +
      (∫ u : Vec, gw d u ^ 2 * profilePsi u ^ 4) :=
    integral_add (f := fun u : Vec => profilePsi u ^ 4 - 2 * (gw d u ^ 1 * profilePsi u ^ 4))
      (hi.sub ((hb 1).const_mul 2)) (hb 2)
  have s2 : (∫ u : Vec, (profilePsi u ^ 4 - 2 * (gw d u ^ 1 * profilePsi u ^ 4))) =
      (∫ u : Vec, profilePsi u ^ 4) - (∫ u : Vec, 2 * (gw d u ^ 1 * profilePsi u ^ 4)) :=
    integral_sub hi ((hb 1).const_mul 2)
  rw [s1, s2, integral_const_mul, integral_gm, integral_gm, ← h4]
  simp only [smul_eq_mul, pow_one]
  have e2 : ∀ u : Vec, gw d u * (gw d u * profilePsi u ^ 4) = gw d u ^ 2 * profilePsi u ^ 4 := by
    intro u; ring
  simp_rw [e2]
  field_simp
  ring

/-- Comparison of the two transforms with the profile. -/
theorem freq_compare : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, Subcritical L β →
    0 < corrLength L β → 0 < flowG L β → ∀ d ∈ Ioc (0 : ℝ) 1, ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε →
    ‖form L β 0‖ ≤ 2 →
    (∀ w : Vec, ‖w‖ ≤ R → ‖form L β (tor (corrLength L β) w) - (profilePsi w : ℂ)^4‖ ≤ ε ∧
      ‖markedKernelHat L β (tor (corrLength L β) w) - (profilePsi w : ℂ)^2‖ ≤ ε) →
    ∫ w, gw d w * ‖markedKernelHat L β (tor (corrLength L β) w)‖^2 ∂gm d -
      2 * (∫ w, form L β (tor (corrLength L β) w) ∂gm d).re + continuumC4 ≤
    C * (d^2 + ε / d^6 + Real.exp (-(d^2) * R^2 / 4) / d^6) := by
  obtain ⟨C1, hC1, h1⟩ := cancel
  obtain ⟨C2, hC2, h2⟩ := gm_tail
  refine ⟨C1 + 8 * C2 + 4, by positivity, fun L hL β hb hξ hG d hd R ε hR hε h0 hw => ?_⟩
  have hd0 := hd.1
  have hfin := isFiniteMeasure_gm hd0
  have hζ := zeta_pos hb
  set ξ := corrLength L β
  have hq1 : ∀ w, ‖markedKernelHat L β (tor ξ w)‖ ≤ 1 := fun w =>
    Auxiliary427.norm_markedKernelHat_le hb _
  have hqc : Continuous fun w : Vec => markedKernelHat L β (tor ξ w) := by
    exact continuous_latticeSum (hasSum_q hb).summable (q_nonneg L β) ξ
  have hψ : ∀ w : Vec, ‖(profilePsi w : ℂ)‖ ≤ 1 := by
    intro w; rw [Complex.norm_real, Real.norm_of_nonneg (psi_pos w).le]; exact psi_le_one w
  have hf := (mixed hL hb hζ hG hd0).2.1
  have hψi : ∀ k : ℕ, Integrable (fun w : Vec => (profilePsi w : ℂ)^k) (gm d) := fun k =>
    Integrable.of_bound ((Complex.continuous_ofReal.comp continuous_psi).pow k).aestronglyMeasurable
      1 (Eventually.of_forall fun w => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hψ w))
  -- the mixed term
  have e1 := cutoff hd0 (fun w => form L β (tor ξ w) - (profilePsi w : ℂ)^4) R ε 3 hε
    (fun w hw' => (hw w hw').1) (fun w => by
      refine (norm_sub_le _ _).trans ?_
      have := (norm_form_le hL hb hζ (tor ξ w)).trans h0
      have h4 : ‖(profilePsi w : ℂ)^4‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hψ w)
      linarith)
  rw [integral_sub hf (hψi 4)] at e1
  have e1' : ∫ w, profilePsi w ^ 4 ∂gm d - (∫ w, form L β (tor ξ w) ∂gm d).re ≤
      ε * gauss d 0 + 3 * (gm d).real {u | R < ‖u‖} := by
    have hr : (∫ w, (profilePsi w : ℂ)^4 ∂gm d).re = ∫ w, profilePsi w ^ 4 ∂gm d := by
      rw [← Complex.ofReal_re (∫ w, profilePsi w ^ 4 ∂gm d), ← integral_complex_ofReal]
      simp
    have := (Complex.abs_re_le_norm _).trans e1
    rw [Complex.sub_re, hr] at this
    linarith [(abs_le.mp this).1]
  -- the smoothed square
  have hsq : ∀ w, |‖markedKernelHat L β (tor ξ w)‖^2 - profilePsi w ^ 4| ≤
      2 * ‖markedKernelHat L β (tor ξ w) - (profilePsi w : ℂ)^2‖ := by
    intro w
    have a1 : ‖(profilePsi w : ℂ)^2‖ = profilePsi w ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (psi_pos w).le]
    have a2 := abs_norm_sub_norm_le (markedKernelHat L β (tor ξ w)) ((profilePsi w : ℂ)^2)
    rw [a1] at a2
    have a3 : ‖markedKernelHat L β (tor ξ w)‖^2 - profilePsi w ^ 4 =
        (‖markedKernelHat L β (tor ξ w)‖ - profilePsi w ^ 2) *
          (‖markedKernelHat L β (tor ξ w)‖ + profilePsi w ^ 2) := by ring
    have a4 : profilePsi w ^ 2 ≤ 1 := pow_le_one₀ (psi_pos w).le (psi_le_one w)
    have a5 : 0 ≤ ‖markedKernelHat L β (tor ξ w)‖ + profilePsi w ^ 2 := by positivity
    rw [a3, abs_mul, abs_of_nonneg a5, mul_comm]
    exact mul_le_mul (by linarith [hq1 w]) a2 (abs_nonneg _) (by norm_num)
  have e2 := cutoff hd0 (fun w => gw d w * (‖markedKernelHat L β (tor ξ w)‖^2 - profilePsi w ^ 4))
    R (2 * ε) 1 (by positivity)
    (fun w hw' => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos d w)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (gw_le_one d w)).trans ((hsq w).trans ?_)
      linarith [(hw w hw').2])
    (fun w => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos d w)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (gw_le_one d w)).trans ?_
      have a1 : ‖markedKernelHat L β (tor ξ w)‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hq1 w)
      have a2 : profilePsi w ^ 4 ≤ 1 := pow_le_one₀ (psi_pos w).le (psi_le_one w)
      have a3 : 0 ≤ ‖markedKernelHat L β (tor ξ w)‖^2 := by positivity
      have a4 : 0 ≤ profilePsi w ^ 4 := by have := psi_pos w; positivity
      rw [abs_le]; constructor <;> linarith)
  have hi1 : Integrable (fun w => gw d w * ‖markedKernelHat L β (tor ξ w)‖^2) (gm d) :=
    Integrable.of_bound ((continuous_gw d).mul (hqc.norm.pow 2)).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        rw [norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg (gw_pos d w).le]
        exact (mul_le_of_le_one_left (by positivity) (gw_le_one d w)).trans
          (pow_le_one₀ (norm_nonneg _) (hq1 w)))
  have hi2 : Integrable (fun w => gw d w * profilePsi w ^ 4) (gm d) :=
    Integrable.of_bound ((continuous_gw d).mul (continuous_psi.pow 4)).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg (gw_pos d w).le,
          Real.norm_of_nonneg (psi_pos w).le]
        exact (mul_le_of_le_one_left (by have := psi_pos w; positivity) (gw_le_one d w)).trans
          (pow_le_one₀ (psi_pos w).le (psi_le_one w)))
  have e2' : ∫ w, gw d w * ‖markedKernelHat L β (tor ξ w)‖^2 ∂gm d -
      ∫ w, gw d w * profilePsi w ^ 4 ∂gm d ≤ 2 * ε * gauss d 0 + 1 * (gm d).real {u | R < ‖u‖} := by
    rw [← integral_sub hi1 hi2]
    refine (le_abs_self _).trans (le_trans (le_of_eq ?_) e2)
    rw [Real.norm_eq_abs]; congr 2; funext w; ring
  have e3 := h1 d hd
  have e4 := h2 d hd R hR
  have e5 : ε * gauss d 0 ≤ ε / d^6 := by
    have := mul_le_mul_of_nonneg_left (gauss_zero_le hd0) hε
    rwa [mul_one_div] at this
  have e6 : C2 / d^6 * Real.exp (-(d^2) * R^2 / 4) = C2 * (Real.exp (-(d^2) * R^2 / 4) / d^6) := by
    ring
  rw [e6] at e4
  set T := Real.exp (-(d^2) * R^2 / 4) / d^6
  have hT : 0 ≤ T := by positivity
  have hE : 0 ≤ ε / d^6 := by positivity
  have hd2 : 0 ≤ d^2 := by positivity
  nlinarith [mul_nonneg hC2.le hd2, mul_nonneg hC2.le hE, mul_nonneg hC1.le hT,
    mul_nonneg hC1.le hE]

end Z6.TwoPoint.Contact
end
