module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-!
# Change of variables for the clock filter radial integrals

clk:filter
-/

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

namespace Auxiliary677

/-- Substitution r = 4y/(5-y) on the unit interval for a function continuous on the interval. -/
private theorem substIcc (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) :
    ∫ y in (0 : ℝ)..1, g (4 * y / (5 - y)) * (20 / (5 - y) ^ 2) = ∫ r in (0 : ℝ)..1, g r := by
  have h5 : ∀ y ∈ Set.uIcc (0 : ℝ) 1, 5 - y ≠ 0 := by
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    linarith [hy.2]
  have key := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := 1) (f := fun y : ℝ => 4 * y / (5 - y)) (f' := fun y => 20 / (5 - y) ^ 2)
    (g := g) ?_ ?_ ?_
  · simpa [show (4 : ℝ) / (5 - 1) = 1 by norm_num] using key
  · intro y hy
    have h := h5 y hy
    have : HasDerivAt (fun y : ℝ => 4 * y / (5 - y))
        ((4 * (5 - y) - 4 * y * (-1)) / (5 - y) ^ 2) y := by
      apply HasDerivAt.div
      · simpa using (hasDerivAt_id y).const_mul 4
      · simpa using (hasDerivAt_id y).const_sub 5
      · exact h
    convert this using 1
    ring
  · exact ContinuousOn.div continuousOn_const (by fun_prop)
      (fun y hy => pow_ne_zero 2 (h5 y hy))
  · refine hg.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.uIcc_of_le zero_le_one] at hy
    have : (0 : ℝ) < 5 - y := by linarith [hy.2]
    constructor
    · have := hy.1; positivity
    · rw [div_le_one this]; linarith [hy.2]

private theorem radial_integral (f : ℝ → ℝ) :
    ∫ r, f r ∂clockRadialMeasure = ∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * f r := by
  unfold clockRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  simp (disch := positivity) [ENNReal.toReal_ofReal, smul_eq_mul]

end Auxiliary677

/-- The Jacobian is for the inverse variable r = 4y/(5−y). Its endpoint formulas use interval
integrals and the localization formula a radial integral. The exponent j−3 is an integer so it can
be negative. -/
theorem clock_filter_radial_change_of_variables (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    let toY (r : ℝ) := 5 * r / (4 + r)
    let toR (y : ℝ) := 4 * y / (5 - y)
    let F := clockFilterKernel m 1
    let A (y : ℝ) := y ^ m * (1 - y) / (5 - y) ^ 2
    let B (y : ℝ) := y ^ (m + 1) / (5 - y) ^ 2
    let D (y : ℝ) := y ^ (m - j) * (1 - y) ^ 2 * (5 - y) ^ ((j : ℤ) - 3)
    let weight (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      toY r ∈ Set.Icc 0 1 ∧ toR (toY r) = r ∧
      clockFilterKernel m r = (1 / 5) ^ (m + 1) * (5 - toY r) * (toY r) ^ m) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1,
      toR y ∈ Set.Icc 0 1 ∧ toY (toR y) = y ∧
      HasDerivAt toR (20 / (5 - y) ^ 2) y) ∧
    IntervalIntegrable A volume 0 1 ∧ IntervalIntegrable B volume 0 1 ∧
    IntervalIntegrable D volume 0 1 ∧ Integrable weight clockRadialMeasure ∧
    clockFilterAlpha m / F = 50 * (∫ y in (0 : ℝ)..1, A y) ∧
    clockFilterKappa m / F = 40 * (∫ y in (0 : ℝ)..1, B y) ∧
    (∫ r, weight r ∂clockRadialMeasure) / F =
      (375 / (4 : ℝ) ^ j) * (∫ y in (0 : ℝ)..1, D y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  intro toY toR F A B D weight
  have h5 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 5 - y ≠ 0 := by
    intro y hy; linarith [hy.2]
  have hK : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      clockFilterKernel (j + k) r = (1 / 5) ^ (j + k + 1) * (5 - toY r) * (toY r) ^ (j + k) := by
    intro r hr
    have h4 : (4 + r) ≠ 0 := by linarith [hr.1]
    simp only [toY, clockFilterKernel]
    have : (1 + r / 4) = (4 + r) / 4 := by ring
    rw [this]
    have h5 : 5 - 5 * r / (4 + r) = 20 / (4 + r) := by field_simp; ring
    rw [h5]
    simp only [div_pow, mul_pow, pow_succ]
    field_simp
    ring
  have hR : ∀ y ∈ Set.Icc (0 : ℝ) 1, toR y ∈ Set.Icc (0 : ℝ) 1 ∧ toY (toR y) = y := by
    intro y hy
    have h : (0 : ℝ) < 5 - y := by linarith [hy.2]
    refine ⟨⟨by have := hy.1; simp only [toR]; positivity, ?_⟩, ?_⟩
    · simp only [toR]; rw [div_le_one h]; linarith [hy.2]
    · simp only [toY, toR]
      have : 4 + 4 * y / (5 - y) = 20 / (5 - y) := by field_simp; ring
      rw [this]; field_simp; ring
  have hD : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt toR (20 / (5 - y) ^ 2) y := by
    intro y hy
    have h := h5 y hy
    have : HasDerivAt (fun y : ℝ => 4 * y / (5 - y))
        ((4 * (5 - y) - 4 * y * (-1)) / (5 - y) ^ 2) y := by
      apply HasDerivAt.div
      · simpa using (hasDerivAt_id y).const_mul 4
      · simpa using (hasDerivAt_id y).const_sub 5
      · exact h
    convert this using 1
    ring
  have hKc : ContinuousOn (clockFilterKernel (j + k)) (Set.Icc 0 1) := by
    unfold clockFilterKernel
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_
    have := hr.1; positivity
  have hKy : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      clockFilterKernel (j + k) (toR y) = (1 / 5) ^ (j + k + 1) * (5 - y) * y ^ (j + k) := by
    intro y hy
    rw [hK _ (hR y hy).1, (hR y hy).2]
  have hF : F = 4 / 5 * (1 / 5) ^ (j + k) := clockFilterKernel_one _
  have hF0 : F ≠ 0 := by rw [hF]; positivity
  have uI : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 1) → IntervalIntegrable g volume 0 1 := by
    intro g hg
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le zero_le_one]
  have cA : ContinuousOn A (Set.Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => pow_ne_zero 2 (h5 y hy)
  have cB : ContinuousOn B (Set.Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => pow_ne_zero 2 (h5 y hy)
  have cD : ContinuousOn D (Set.Icc 0 1) :=
    ContinuousOn.mul (by fun_prop)
      (ContinuousOn.zpow₀ (by fun_prop) _ fun y hy => Or.inl (h5 y hy))
  -- the continuous version of the weight
  set G : ℝ → ℝ := fun r => 3 * (1 - r) ^ 2 * (r ^ k / 4 ^ (j + k) / (1 + r / 4) ^ (j + k + 1))
    with hG
  have cG : ContinuousOn G (Set.Icc 0 1) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro r hr
    have := hr.1; positivity
  have hGw : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 3 * (1 - r) ^ 2 * weight r = G r := by
    intro r hr
    have : r ≠ 0 := hr.1.ne'
    simp only [weight, G, clockFilterKernel]
    rw [div_pow, pow_add]
    field_simp
  have hGy : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      G (toR y) * (20 / (5 - y) ^ 2) = F * (375 / (4 : ℝ) ^ j) * D y := by
    intro y hy
    have h := h5 y hy
    simp only [G, toR, D, hF]
    rw [show (j + k - j) = k by omega, zpow_sub₀ h, zpow_natCast, zpow_ofNat]
    have e : 1 + 4 * y / (5 - y) / 4 = 5 / (5 - y) := by field_simp; ring
    rw [e]
    simp only [div_pow, mul_pow, pow_succ, pow_add]
    field_simp
    ring
  have hY : ∀ r ∈ Set.Icc (0 : ℝ) 1, toY r ∈ Set.Icc (0 : ℝ) 1 ∧ toR (toY r) = r := by
    intro r hr
    have h4 : (0 : ℝ) < 4 + r := by linarith [hr.1]
    refine ⟨⟨by have := hr.1; simp only [toY]; positivity, ?_⟩, ?_⟩
    · simp only [toY]; rw [div_le_one h4]; linarith [hr.2]
    · simp only [toY, toR]
      have : 5 - 5 * r / (4 + r) = 20 / (4 + r) := by field_simp; ring
      rw [this]; field_simp; ring
  have hint : ∀ y ∈ Set.uIcc (0 : ℝ) 1, y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y hy; rwa [Set.uIcc_of_le zero_le_one] at hy
  refine ⟨fun r hr => ⟨(hY r hr).1, (hY r hr).2, hK r hr⟩,
    fun y hy => ⟨(hR y hy).1, (hR y hy).2, hD y hy⟩, uI _ cA, uI _ cB, uI _ cD, ?_, ?_, ?_, ?_⟩
  · -- integrability of the weight
    unfold clockRadialMeasure
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hGi : IntegrableOn G (Set.Ioo (0 : ℝ) 1) :=
      (cG.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    refine hGi.congr_fun_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr => ?_)
    rw [← hGw r ⟨hr.1, hr.2.le⟩]
    show _ = (ENNReal.ofReal (3 * (1 - r) ^ 2)).toReal • weight r
    rw [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 3 * (1 - r) ^ 2 by positivity), smul_eq_mul]
  · have hα : ∫ r in (0 : ℝ)..1, (1 - r) * clockFilterKernel (j + k) r =
        100 * (1 / 5) ^ (j + k + 1) * ∫ y in (0 : ℝ)..1, A y := by
      rw [← Auxiliary677.substIcc (fun r => (1 - r) * clockFilterKernel (j + k) r)
        ((continuousOn_const.sub continuousOn_id).mul hKc), ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      have hy := hint y hy
      have h := h5 y hy
      simp only [A]
      rw [hKy y hy]
      field_simp
      ring
    rw [clockFilterAlpha, hα, hF]
    field_simp
    ring
  · have hκ : ∫ r in (0 : ℝ)..1, r * clockFilterKernel (j + k) r =
        80 * (1 / 5) ^ (j + k + 1) * ∫ y in (0 : ℝ)..1, B y := by
      rw [← Auxiliary677.substIcc (fun r => r * clockFilterKernel (j + k) r)
        (continuousOn_id.mul hKc), ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      have hy := hint y hy
      have h := h5 y hy
      simp only [B]
      rw [hKy y hy]
      field_simp
      ring
    rw [clockFilterKappa, hκ, hF]
    field_simp
    ring
  · rw [Auxiliary677.radial_integral]
    have h1 : ∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * weight r = ∫ r in (0 : ℝ)..1, G r := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc hGw
    have h2 : ∫ y in (0 : ℝ)..1, G (4 * y / (5 - y)) * (20 / (5 - y) ^ 2) =
        F * (375 / (4 : ℝ) ^ j) * ∫ y in (0 : ℝ)..1, D y := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      exact hGy y (hint y hy)
    rw [h1, ← Auxiliary677.substIcc G cG, h2]
    field_simp

end Z6
