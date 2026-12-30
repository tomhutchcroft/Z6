module

public import Z6.TwoPoint.Contact.Square

/-!
# Powers of `t` in the upper bound
Source: `tp:smooth`, step 3.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- The rare term costs `t^(-2)(1+D)`. Source: `eq:tp-paid`. -/
theorem rare_power {t α P Q D g : ℝ} (ht : 1 ≤ t) (hα0 : 0 < α) (hα : α < 1/10000000) (hP : 0 < P)
    (hQ : 0 < Q) (hD : 0 < D) (hg : g ≤ t) :
    2 * g * (D * (P / t^20) + (1 + Q * (1 + Real.log t)^2) *
      D ^ (3/4 : ℝ) * (P / t^20) ^ (1/4 : ℝ)) ≤
      2 * (P + (1 + Q) * P ^ (1/4 : ℝ)) * t ^ (-(α/16)) * (1 + D) := by
  have ht0 : 0 < t := by linarith
  have q4 : D ^ (3/4 : ℝ) ≤ 1 + D := by
    rcases le_total D 1 with hD1 | hD1
    · exact (Real.rpow_le_one hD.le hD1 (by norm_num)).trans (by linarith)
    · calc D ^ (3/4 : ℝ) ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        _ ≤ 1 + D := by rw [Real.rpow_one]; linarith
  have q5 : (1 + Real.log t)^2 ≤ t^2 := by
    have l1 := Real.log_le_sub_one_of_pos ht0
    have l2 := Real.log_nonneg ht
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have q6 : (P / t^20) ^ (1/4 : ℝ) = P ^ (1/4 : ℝ) / t^5 := by
    rw [Real.div_rpow hP.le (by positivity), ← Real.rpow_natCast t 20, ← Real.rpow_mul ht0.le,
      ← Real.rpow_natCast t 5]
    norm_num
  have ht2 : 1 ≤ t^2 := one_le_pow₀ ht
  have q7 : 1 + Q * (1 + Real.log t)^2 ≤ (1 + Q) * t^2 := by
    have := mul_le_mul_of_nonneg_left q5 hQ.le
    linarith
  have q8 : t⁻¹ ^ 2 ≤ t ^ (-(α/16)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht0.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)
  have p0 : 0 < P ^ (1/4 : ℝ) := by positivity
  have r1 : D * (P / t^20) ≤ (1 + D) * (P / t^3) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left hP.le (by positivity) (pow_le_pow_right₀ ht (by norm_num))
  have r2 : (1 + Q * (1 + Real.log t)^2) * D ^ (3/4 : ℝ) * (P / t^20) ^ (1/4 : ℝ) ≤
      (1 + Q) * t^2 * (1 + D) * (P ^ (1/4 : ℝ) / t^5) := by
    rw [q6]
    exact mul_le_mul_of_nonneg_right (mul_le_mul q7 q4 (by positivity) (by positivity))
      (by positivity)
  generalize P ^ (1/4 : ℝ) = p at *
  calc _ ≤ 2 * t * ((1 + D) * (P / t^3) + (1 + Q) * t^2 * (1 + D) * (p / t^5)) :=
        mul_le_mul (by linarith) (add_le_add r1 r2) (by positivity) (by positivity)
    _ = 2 * (P + (1 + Q) * p) * t⁻¹ ^ 2 * (1 + D) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q8 (by positivity))
        (by linarith)

/-- `d/h² = d^(1/2)` for `h = d^(1/4)`. -/
theorem cut_power {t α : ℝ} (ht : 1 ≤ t) (hα0 : 0 < α) :
    t ^ (-α) / ((t ^ (-α)) ^ (1/4 : ℝ))^2 ≤ t ^ (-(α/16)) := by
  have ht0 : 0 < t := by linarith
  have q2 : ((t ^ (-α)) ^ (1/4 : ℝ))^2 = t ^ (-(α/2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
    congr 1; push_cast; ring
  rw [q2, ← Real.rpow_sub ht0]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)

theorem quarter_power {t : ℝ} (ht : 1 ≤ t) (α : ℝ) :
    ((t ^ (-α)) ^ (1/4 : ℝ)) ^ (1/4 : ℝ) = t ^ (-(α/16)) := by
  have ht0 : 0 ≤ t := by linarith
  rw [← Real.rpow_mul ht0, ← Real.rpow_mul ht0]; ring_nf

/-- The Gaussian tail at radius `t^(1/2000000)`. -/
theorem tail_power {t α : ℝ} (ht : 1 ≤ t) (hα : α < 1/10000000) (q : ℝ)
    (e1 : Real.exp (-(1/4) * t ^ (1/2000000 : ℝ)) ≤ t ^ (-q)) :
    Real.exp (-((t ^ (-α))^2) * (t ^ (1/2000000 : ℝ))^2 / 4) ≤ t ^ (-q) := by
  have ht0 : 0 < t := by linarith
  have c1 : t ^ (1/2000000 : ℝ) ≤ (t ^ (-α))^2 * (t ^ (1/2000000 : ℝ))^2 := by
    rw [dpow ht, ← Real.rpow_natCast (t ^ (1/2000000 : ℝ)), ← Real.rpow_mul ht0.le,
      ← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)
  exact (Real.exp_le_exp.2 (by linarith)).trans e1

end Z6.TwoPoint.Contact
end
