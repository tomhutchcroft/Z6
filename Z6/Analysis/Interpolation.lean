module

public import Z6.Analysis.FiniteDifference
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Differentiation of a small transform

Optimization of the step size in the finite-difference bound of
`Z6.finite_difference_bound`, giving `‖f''(0)‖ ≤ C (ε + ε^(1-1/m) K^(1/m))`.
-/

public section

universe u

namespace Z6

namespace Interpolation

private lemma tail_le {m : ℕ} (hm : 2 ≤ m) {ε K h : ℝ} (hh : 0 < h)
    (hKh : K * h ^ (2 * m) ≤ ε) : K * h ^ (2 * m - 2) ≤ ε * (h ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc K * h ^ (2 * m - 2) * h ^ 2 = K * h ^ (2 * m) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
    _ ≤ ε := hKh

end Interpolation

/-- A strengthening of the interpolation lemma to normed real spaces (completeness is not needed): for
each `m ≥ 2` there is `C` (independent of `E`) such that for every `f ∈ C^(2m)([-1,1]; E)` with
`‖f‖ ≤ ε` and `‖f^((2m))‖ ≤ K` on `[-1,1]`, `‖f''(0)‖ ≤ C (ε + ε^(1-1/m) K^(1/m))`. -/
theorem interpolation_bound {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (ε K : ℝ),
      ContDiffOn ℝ ((2 * m : ℕ) : WithTop ℕ∞) f (Set.Icc (-1) 1) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t‖ ≤ ε) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖iteratedDerivWithin (2 * m) f (Set.Icc (-1) 1) t‖ ≤ K) →
        ‖iteratedDerivWithin 2 f (Set.Icc (-1) 1) 0‖ ≤
          C * (ε + ε ^ (1 - 1 / (m : ℝ)) * K ^ (1 / (m : ℝ))) := by
  obtain ⟨C, hC⟩ := finite_difference_bound hm
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hm1' : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set C0 : ℝ := |C| with hC0
  have hC0n : 0 ≤ C0 := abs_nonneg C
  refine ⟨2 * C0 * (((m : ℝ) - 1) ^ 2 + 1), fun E _ _ f ε K hf hε hK => ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 h0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h0)
  have hbd : ∀ h : ℝ, 0 < h → h ≤ 1 / ((m : ℝ) - 1) →
      ‖iteratedDerivWithin 2 f (Set.Icc (-1) 1) 0‖ ≤
        C0 * (ε * (h ^ 2)⁻¹ + K * h ^ (2 * m - 2)) := fun h hh hh1 =>
    (hC E f ε K hf hε hK h hh hh1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C)
        (by positivity))
  have hexp : (1 - 1 / (m : ℝ)) ≠ 0 := by
    have : 1 / (m : ℝ) < 1 := by rw [div_lt_one hmpos]; exact hm1
    linarith
  have hs : (0 : ℝ) < 1 / ((m : ℝ) - 1) := by positivity
  rcases hε0.eq_or_lt with hε0' | hεpos
  · -- ε = 0
    subst hε0'
    rw [Real.zero_rpow hexp]
    have hlim : Filter.Tendsto (fun h : ℝ => C0 * (K * h ^ (2 * m - 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous fun h : ℝ => C0 * (K * h ^ (2 * m - 2)) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have e : C0 * (K * (0 : ℝ) ^ (2 * m - 2)) = 0 := by
        have : 2 * m - 2 ≠ 0 := by omega
        simp [this]
      rwa [e] at this
    have := ge_of_tendsto hlim
      (Filter.mem_of_superset (Ioc_mem_nhdsGT hs) fun h hh => by
        show _ ≤ C0 * (K * h ^ (2 * m - 2))
        simpa only [zero_mul, zero_add] using hbd h hh.1 hh.2)
    simpa using this
  rcases hK0.eq_or_lt with hK0' | hKpos
  · subst hK0'
    have := hbd (1 / ((m : ℝ) - 1)) hs le_rfl
    have e : (1 / ((m : ℝ) - 1) ^ 2 : ℝ) = 1 / ((m : ℝ) - 1) ^ 2 := rfl
    rw [Real.zero_rpow (by positivity), mul_zero, add_zero]
    calc _ ≤ _ := this
      _ = C0 * ((m - 1) ^ 2) * ε := by
        rw [zero_mul, add_zero, one_div, inv_pow, inv_inv]; ring
      _ ≤ _ := by
        have : 0 ≤ ε * (C0 * ((m - 1) ^ 2)) := by positivity
        nlinarith [sq_nonneg ((m : ℝ) - 1), mul_nonneg hC0n hε0]
  · -- ε, K > 0
    set r : ℝ := (ε / K) ^ (1 / (2 * (m : ℝ))) with hr
    have hrpos : 0 < r := Real.rpow_pos_of_pos (div_pos hεpos hKpos) _
    have hr2 : r ^ 2 = (ε / K) ^ (1 / (m : ℝ)) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hεpos hKpos).le]
      congr 1
      push_cast
      field_simp
    have hr2m : r ^ (2 * m) = ε / K := by
      rw [pow_mul, hr2, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hεpos hKpos).le]
      have : 1 / (m : ℝ) * m = 1 := by field_simp
      rw [this, Real.rpow_one]
    set h : ℝ := min (1 / ((m : ℝ) - 1)) r with hh
    have hhpos : 0 < h := lt_min hs hrpos
    have hh1 : h ≤ 1 / ((m : ℝ) - 1) := min_le_left _ _
    have hhr : h ≤ r := min_le_right _ _
    have hKh : K * h ^ (2 * m) ≤ ε := by
      have : h ^ (2 * m) ≤ r ^ (2 * m) := pow_le_pow_left₀ hhpos.le hhr _
      rw [hr2m] at this
      calc K * h ^ (2 * m) ≤ K * (ε / K) := mul_le_mul_of_nonneg_left this hK0
        _ = ε := by field_simp
    have hb := (hbd h hhpos hh1).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add_right (Interpolation.tail_le hm hhpos hKh) _) hC0n)
    have hpos1 : 0 ≤ ε * (h ^ 2)⁻¹ := by positivity
    have hpos2 : 0 ≤ ε ^ (1 - 1 / (m : ℝ)) * K ^ (1 / (m : ℝ)) := by positivity
    rcases min_choice (1 / ((m : ℝ) - 1)) r with hc | hc
    · have hε' : ε * (h ^ 2)⁻¹ = ((m : ℝ) - 1) ^ 2 * ε := by
        rw [(hh.trans hc), one_div, inv_pow, inv_inv]; ring
      rw [hε'] at hb
      have : 0 ≤ C0 * ε := by positivity
      nlinarith [mul_nonneg hC0n hpos2, mul_nonneg (mul_nonneg hC0n hεpos.le) (sq_nonneg ((m : ℝ) - 1))]
    · have hε' : ε * (h ^ 2)⁻¹ = ε ^ (1 - 1 / (m : ℝ)) * K ^ (1 / (m : ℝ)) := by
        rw [(hh.trans hc), hr2, ← Real.inv_rpow (div_pos hεpos hKpos).le, inv_div,
          Real.div_rpow hKpos.le hεpos.le, Real.rpow_sub hεpos, Real.rpow_one]
        field_simp
      rw [hε'] at hb
      nlinarith [mul_nonneg hC0n hpos2, mul_nonneg hC0n hεpos.le]

end Z6
