module

public import Z6.TwoPoint.Defs

/-!
# Arithmetic of the profile bounds
`t` is the time, `d` the coupling, of order `1/t`; `x` is the scaled frequency, `φ`, `Q`, `a` the
values of the transforms of `μ`, `q` and of `σ̂/φ²`.
-/

public section
open Set
open scoped ComplexConjugate

namespace Z6.TwoPoint.Inputs

theorem rpow_mono_exp {t a b : ℝ} (ht : 1 ≤ t) (h : a ≤ b) : t ^ a ≤ t ^ b :=
  Real.rpow_le_rpow_of_exponent_le ht h

/-- Negative powers of the coupling dominate powers of the time. -/
theorem coupling_power {t d p : ℝ} (ht : 1 ≤ t) (hd0 : 0 < d) (hd : d ≤ 1 / t) (hp : 0 ≤ p) :
    t ^ p ≤ d ^ (-p) ∧ d ^ p ≤ t ^ (-p) := by
  have ht0 : 0 < t := by linarith
  have h1 : d ^ p ≤ t ^ (-p) := by
    refine (Real.rpow_le_rpow hd0.le hd hp).trans (le_of_eq ?_)
    rw [one_div, Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
  refine ⟨?_, h1⟩
  rw [Real.rpow_neg hd0.le]
  rw [Real.rpow_neg ht0.le] at h1
  exact (le_inv_comm₀ (by positivity) (by positivity)).1 h1

/-- The two frequency conditions in (b), (c) and (d) of `tp:stops`. -/
theorem windows {t d x : ℝ} (ht : 1 ≤ t) (hd0 : 0 < d) (hd : d ≤ 1 / t)
    (hx : x ≤ t ^ (1 / 2000000 : ℝ)) :
    max 1 x ≤ t ^ (1 / 2000000 : ℝ) ∧ max 1 x ≤ 4 * d ^ (-(1 / 128 : ℝ)) ∧
      x ≤ 2 * d ^ (-(1 / 1000000 : ℝ)) ∧ x ≤ 2 * d ^ (-(1 / 128 : ℝ)) := by
  have h1 : 1 ≤ t ^ (1 / 2000000 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have h2 := (coupling_power (p := 1 / 128) ht hd0 hd (by norm_num)).1
  have h3 := (coupling_power (p := 1 / 1000000) ht hd0 hd (by norm_num)).1
  have h4 : t ^ (1 / 2000000 : ℝ) ≤ t ^ (1 / 128 : ℝ) := rpow_mono_exp ht (by norm_num)
  have h5 : t ^ (1 / 2000000 : ℝ) ≤ t ^ (1 / 1000000 : ℝ) := rpow_mono_exp ht (by norm_num)
  have h6 := max_le h1 hx
  exact ⟨h6, by linarith, by linarith, by linarith⟩

/-- Errors of the scalar comparison, `tp:stops` (b). -/
theorem scalar_errors {A t d x φ a : ℝ} (hA : 1 ≤ A) (ht : 1 ≤ t) (hd0 : 0 < d) (hd : d ≤ 1 / t)
    (hx : x ≤ t ^ (1 / 2000000 : ℝ)) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1)
    (h1 : |φ⁻¹ - 1 - x ^ 2 / 12| ≤ A * max 1 x ^ 4 * Real.sqrt d)
    (h2 : |a - 1| ≤ A * max 1 x ^ 4 * d * Real.log (1 / d)) :
    |φ - 1 / (1 + x ^ 2 / 12)| ≤ A * t ^ (-(49 / 100) : ℝ) ∧
      |a - 1| ≤ 4 * A * t ^ (-(49 / 100) : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hR := (windows ht hd0 hd hx).1
  have hR0 : 0 ≤ max 1 x := zero_le_one.trans (le_max_left _ _)
  have hR4 : max 1 x ^ 4 ≤ t ^ (4 / 2000000 : ℝ) := by
    refine (pow_le_pow_left₀ hR0 hR 4).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hsd : Real.sqrt d ≤ t ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact (coupling_power ht hd0 hd (by norm_num)).2
  constructor
  · set ψ := 1 / (1 + x ^ 2 / 12) with hψ
    have hden : 0 < 1 + x ^ 2 / 12 := by positivity
    have hψ0 : 0 < ψ := by positivity
    have hψ1 : ψ ≤ 1 := by rw [hψ, div_le_one hden]; nlinarith [sq_nonneg x]
    have e : φ - ψ = -(φ * ψ * (φ⁻¹ - 1 - x ^ 2 / 12)) := by rw [hψ]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (mul_pos hφ0 hψ0)]
    calc _ ≤ 1 * |φ⁻¹ - 1 - x ^ 2 / 12| := by
          gcongr; nlinarith
      _ ≤ A * t ^ (4 / 2000000 : ℝ) *
        t ^ (-(1 / 2) : ℝ) := by rw [one_mul]; exact h1.trans (by gcongr)
      _ = A * t ^ (4 / 2000000 + -(1 / 2) : ℝ) := by rw [mul_assoc, ← Real.rpow_add ht0]
      _ ≤ _ := by gcongr; norm_num
  · have hl : Real.log (1 / d) ≤ 4 * d ^ (-(1 / 4) : ℝ) := by
      have := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / d) (by norm_num : (0 : ℝ) < 1 / 4)
      rw [one_div d, Real.inv_rpow hd0.le, ← Real.rpow_neg hd0.le] at this
      rw [one_div d]; linarith
    have hdl : d * Real.log (1 / d) ≤ 4 * t ^ (-(3 / 4) : ℝ) := by
      calc _ ≤ d * (4 * d ^ (-(1 / 4) : ℝ)) := by gcongr
        _ = 4 * d ^ (3 / 4 : ℝ) := by
          rw [show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, Real.rpow_add hd0, Real.rpow_one]; ring
        _ ≤ _ := by gcongr; exact (coupling_power ht hd0 hd (by norm_num)).2
    calc |a - 1| ≤ A * max 1 x ^ 4 * (d * Real.log (1 / d)) := by rw [← mul_assoc]; exact h2
      _ ≤ A * max 1 x ^ 4 * (4 * t ^ (-(3 / 4) : ℝ)) := by gcongr
      _ ≤ A * t ^ (4 / 2000000 : ℝ) * (4 * t ^ (-(3 / 4) : ℝ)) := by gcongr
      _ = 4 * A * t ^ (4 / 2000000 + -(3 / 4) : ℝ) := by rw [Real.rpow_add ht0]; ring
      _ ≤ _ := by gcongr; norm_num

/-- Source: `tp:profiles`, step 1, for real numbers. -/
theorem profile_errors {A t d x φ Q a : ℝ} {I : ℂ} (hA : 1 ≤ A) (ht : 1 ≤ t) (hd0 : 0 < d)
    (hd : d ≤ 1 / t) (hx0 : 0 ≤ x) (hx : x ≤ t ^ (1 / 2000000 : ℝ)) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1)
    (hQ1 : |Q| ≤ 1)
    (h1 : |φ⁻¹ - 1 - x ^ 2 / 12| ≤ A * max 1 x ^ 4 * Real.sqrt d)
    (h2 : |a - 1| ≤ A * max 1 x ^ 4 * d * Real.log (1 / d))
    (h3 : 1 / (1 + x ^ 2 / 12) / A ≤ φ)
    (h4 : |Q / φ ^ 2 - 1| ≤ A * d ^ (1 / 32 : ℝ))
    (h5 : ‖I - (a : ℂ) * (Q : ℂ) * (Q : ℂ)‖ ≤ A / φ * d ^ (1 / 600 : ℝ)) :
    |φ - 1 / (1 + x ^ 2 / 12)| + |Q - (1 / (1 + x ^ 2 / 12)) ^ 2| ≤ 4 * A * t ^ (-(1/40) : ℝ) ∧
    ‖I - ((1 / (1 + x ^ 2 / 12) : ℝ) : ℂ) ^ 4‖ ≤ (2 * A ^ 2 + 12 * A) * t ^ (-(1/700) : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨e1, e2⟩ := scalar_errors hA ht hd0 hd hx hφ0 hφ1 h1 h2
  have hden : 0 < 1 + x ^ 2 / 12 := by positivity
  have hψ1 : 1 / (1 + x ^ 2 / 12) ≤ 1 := by rw [div_le_one hden]; nlinarith [sq_nonneg x]
  have hψ0 : 0 < 1 / (1 + x ^ 2 / 12) := by positivity
  have hAφ : A / φ ≤ A ^ 2 * (1 + x ^ 2 / 12) := by
    rw [div_le_iff₀ hφ0]
    have : 1 / (1 + x ^ 2 / 12) / A * (A ^ 2 * (1 + x ^ 2 / 12)) = A := by field_simp
    calc A = 1 / (1 + x ^ 2 / 12) / A * (A ^ 2 * (1 + x ^ 2 / 12)) := this.symm
      _ ≤ φ * (A ^ 2 * (1 + x ^ 2 / 12)) := by gcongr
      _ = _ := by ring
  set ψ := 1 / (1 + x ^ 2 / 12) with hψ
  have p1 : t ^ (-(49 / 100) : ℝ) ≤ t ^ (-(1 / 40) : ℝ) := rpow_mono_exp ht (by norm_num)
  have p2 : d ^ (1 / 32 : ℝ) ≤ t ^ (-(1 / 40) : ℝ) :=
    (coupling_power ht hd0 hd (by norm_num)).2.trans (rpow_mono_exp ht (by norm_num))
  have p3 : t ^ (-(1 / 40) : ℝ) ≤ t ^ (-(1 / 700) : ℝ) := rpow_mono_exp ht (by norm_num)
  set E := t ^ (-(1 / 40) : ℝ) with hE
  have e1' : |φ - ψ| ≤ A * E := e1.trans (by gcongr)
  have e2' : |a - 1| ≤ 4 * A * E := e2.trans (by gcongr)
  have e3 : |Q - φ ^ 2| ≤ A * E := by
    have e : Q - φ ^ 2 = φ ^ 2 * (Q / φ ^ 2 - 1) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 1 * (A * d ^ (1 / 32 : ℝ)) := by gcongr; exact pow_le_one₀ hφ0.le hφ1
      _ ≤ _ := by rw [one_mul]; gcongr
  have e4 : |φ ^ 2 - ψ ^ 2| ≤ 2 * (A * E) := by
    have e : φ ^ 2 - ψ ^ 2 = (φ + ψ) * (φ - ψ) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    gcongr; linarith
  have e5 : |Q - ψ ^ 2| ≤ 3 * (A * E) := by
    have := abs_sub_le Q (φ ^ 2) (ψ ^ 2); linarith
  refine ⟨by linarith, ?_⟩
  have q1 : A / φ * d ^ (1 / 600 : ℝ) ≤ 2 * A ^ 2 * t ^ (-(1 / 700) : ℝ) := by
    have hx2 : 1 + x ^ 2 / 12 ≤ 2 * t ^ (2 / 2000000 : ℝ) := by
      have h6 : x ^ 2 ≤ t ^ (2 / 2000000 : ℝ) := by
        refine (pow_le_pow_left₀ hx0 hx 2).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
      have h7 : 1 ≤ t ^ (2 / 2000000 : ℝ) := Real.one_le_rpow ht (by norm_num)
      linarith
    calc _ ≤ A ^ 2 * (2 * t ^ (2 / 2000000 : ℝ)) * t ^ (-(1 / 600) : ℝ) := by
          gcongr
          · exact hAφ.trans (by gcongr)
          · exact (coupling_power ht hd0 hd (by norm_num)).2
      _ = 2 * A ^ 2 * t ^ (2 / 2000000 + -(1 / 600) : ℝ) := by rw [Real.rpow_add ht0]; ring
      _ ≤ _ := by gcongr; norm_num
  have q2 : |a * Q * Q - ψ ^ 4| ≤ 12 * A * E := by
    have e : a * Q * Q - ψ ^ 4 = (a - 1) * Q ^ 2 + (Q - ψ ^ 2) * (Q + ψ ^ 2) := by ring
    have b1 : |(a - 1) * Q ^ 2| ≤ 4 * A * E := by
      rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hQ1)).trans e2'
    have b2 : |(Q - ψ ^ 2) * (Q + ψ ^ 2)| ≤ 3 * (A * E) * 2 := by
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      have : |ψ ^ 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact pow_le_one₀ hψ0.le hψ1
      linarith
    rw [e]
    have hAE : 0 ≤ A * E := by positivity
    refine (abs_add_le _ _).trans ?_
    linarith
  have q3 : ‖(a : ℂ) * (Q : ℂ) * (Q : ℂ) - (ψ : ℂ) ^ 4‖ ≤ 12 * A * E := by
    have : (a : ℂ) * (Q : ℂ) * (Q : ℂ) - (ψ : ℂ) ^ 4 = ((a * Q * Q - ψ ^ 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real]; exact q2
  calc _ ≤ ‖I - (a : ℂ) * (Q : ℂ) * (Q : ℂ)‖ + ‖(a : ℂ) * (Q : ℂ) * (Q : ℂ) - (ψ : ℂ) ^ 4‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * A ^ 2 * t ^ (-(1 / 700) : ℝ) + 12 * A * t ^ (-(1 / 700) : ℝ) :=
        add_le_add (h5.trans q1) (q3.trans (by gcongr))
    _ = _ := by ring

/-- Source: `tp:profiles`, step 1, last estimate, for real numbers. -/
theorem residual_errors {A t d x φ a : ℝ} (hA : 1 ≤ A) (ht : 1 ≤ t) (hd0 : 0 < d) (hd : d ≤ 1 / t)
    (hx : x ≤ t ^ (1 / 2000000 : ℝ)) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1)
    (h1 : |φ⁻¹ - 1 - x ^ 2 / 12| ≤ A * max 1 x ^ 4 * Real.sqrt d)
    (h2 : |a - 1| ≤ A * max 1 x ^ 4 * d * Real.log (1 / d)) :
    Real.sqrt d + ‖((a * φ : ℝ) : ℂ) - ((1 / (1 + x ^ 2 / 12) : ℝ) : ℂ)‖ ≤
      6 * A * t ^ (-(45/100) : ℝ) := by
  obtain ⟨e1, e2⟩ := scalar_errors hA ht hd0 hd hx hφ0 hφ1 h1 h2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set ψ := 1 / (1 + x ^ 2 / 12)
  have hs : Real.sqrt d ≤ t ^ (-(45 / 100) : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (coupling_power ht hd0 hd (by norm_num)).2.trans (rpow_mono_exp ht (by norm_num))
  have p1 : t ^ (-(49 / 100) : ℝ) ≤ t ^ (-(45 / 100) : ℝ) := rpow_mono_exp ht (by norm_num)
  have hE : 0 ≤ t ^ (-(45 / 100) : ℝ) := by positivity
  set E := t ^ (-(45 / 100) : ℝ)
  have b1 : |a * φ - φ| ≤ 4 * A * E := by
    have : a * φ - φ = (a - 1) * φ := by ring
    rw [this, abs_mul, abs_of_pos hφ0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hφ1).trans (e2.trans (by gcongr))
  have b2 : |φ - ψ| ≤ A * E := e1.trans (by gcongr)
  have b3 := abs_sub_le (a * φ) φ ψ
  have b4 : E ≤ A * E := le_mul_of_one_le_left hE hA
  linarith

/-- The logarithm in the weak norm, for the coupling between `1/(11t)` and `1/t`. -/
theorem log_cost {A t d : ℝ} (hA : 0 ≤ A) (ht : 1 ≤ t) (hd1 : 1 / (11 * t) ≤ d) (hd : d ≤ 1 / t) :
    0 ≤ A * (1 + Real.log (1 / d) ^ 4) ∧
    (A * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 3 : ℝ) ≤
      (82 * A) ^ (1 / 3 : ℝ) * (1 + Real.log t) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd1
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht
  have l0 : 0 ≤ Real.log (1 / d) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hd0, one_mul]
    exact hd.trans (by rw [div_le_one ht0]; exact ht)
  have l1 : Real.log (1 / d) ≤ 3 * (1 + Real.log t) := by
    have h1 : 1 / d ≤ 11 * t := by
      rw [div_le_iff₀ hd0]; rw [div_le_iff₀ (by positivity)] at hd1; linarith
    have h2 : Real.log 11 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h3 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3 ⊢; linarith
    have h4 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) ht0.ne'] at h4
    linarith
  refine ⟨by positivity, ?_⟩
  set y := 1 + Real.log t with hy
  have hy1 : 1 ≤ y := by linarith
  have h1 : A * (1 + Real.log (1 / d) ^ 4) ≤ 82 * A * y ^ 6 := by
    have h2 : Real.log (1 / d) ^ 4 ≤ 81 * y ^ 4 :=
      (pow_le_pow_left₀ l0 l1 4).trans (le_of_eq (by ring))
    have h3 : y ^ 4 ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by norm_num)
    have h4 : 1 ≤ y ^ 6 := one_le_pow₀ hy1
    calc _ ≤ A * (82 * y ^ 6) := by gcongr; linarith
      _ = _ := by ring
  refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
  norm_num

end Z6.TwoPoint.Inputs
end
