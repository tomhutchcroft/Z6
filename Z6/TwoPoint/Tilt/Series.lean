module

public import Z6.TwoPoint.Tilt.Disk

/-!
# The disk bound for sums of exponentials
The function `(1 + z²/12) ∑ c₁ e^{i z t₁} - ∑ c₂ e^{i z t₂}` expanded at zero.
-/

public section
open scoped Nat

namespace Z6.TwoPoint.Tilt

variable {ι κ : Type*}

private theorem norm_term (c : ι → ℂ) (t : ι → ℝ) (z : ℂ) (k : ι) (n : ℕ) :
    ‖c k * ((Complex.I * t k * z) ^ n / n !)‖ = ‖c k‖ * ((|t k| * ‖z‖) ^ n / n !) := by
  simp [norm_pow]

private theorem real_exp_hasSum (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n !) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private theorem complex_exp_hasSum (x : ℂ) :
    HasSum (fun n : ℕ => x ^ n / n !) (Complex.exp x) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- `∑ c e^{i z t}` is a power series on the disk of radius `b`, with absolute coefficient sum
at most `∑ ‖c‖ e^{b |t|}`. -/
theorem exists_series (c : ι → ℂ) (t : ι → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hs : Summable fun k => ‖c k‖ * Real.exp (b * |t k|)) :
    ∃ a : ℕ → ℂ,
      (∀ z : ℂ, ‖z‖ ≤ b → HasSum (fun n => z ^ n • a n)
        (∑' k, c k * Complex.exp (Complex.I * t k * z))) ∧
      Summable (fun n => ‖a n‖ * b ^ n) ∧
      (∑' n, ‖a n‖ * b ^ n) ≤ ∑' k, ‖c k‖ * Real.exp (b * |t k|) := by
  -- absolute summability of the double series
  have hdom : Summable (fun p : ι × ℕ => ‖c p.1‖ * ((|t p.1| * b) ^ p.2 / p.2 !)) := by
    refine (summable_prod_of_nonneg fun p => by
      simp only [Pi.zero_apply]; positivity).2 ⟨fun k => ?_, ?_⟩
    · exact ((real_exp_hasSum (|t k| * b)).mul_left ‖c k‖).summable
    · refine hs.congr fun k => ?_
      rw [((real_exp_hasSum (|t k| * b)).mul_left ‖c k‖).tsum_eq, mul_comm b]
  have hterm (z : ℂ) (hz : ‖z‖ ≤ b) :
      Summable (fun p : ι × ℕ => c p.1 * ((Complex.I * t p.1 * z) ^ p.2 / p.2 !)) := by
    refine Summable.of_norm_bounded hdom fun p => ?_
    rw [norm_term]
    gcongr
  have hbn : ‖(b : ℂ)‖ ≤ b := by rw [Complex.norm_real, Real.norm_of_nonneg hb]
  have hcoef (n : ℕ) : Summable (fun k => ‖c k * ((Complex.I * t k) ^ n / n !)‖ * b ^ n) := by
    refine (hdom.comp_injective (i := fun k : ι => (k, n))
      fun x y h => congrArg Prod.fst h).congr fun k => ?_
    simp only [Function.comp, norm_mul, norm_div, norm_pow, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, mul_pow]
    ring
  let a : ℕ → ℂ := fun n => ∑' k, c k * ((Complex.I * t k) ^ n / n !)
  have hle (n : ℕ) : ‖a n‖ * b ^ n ≤ ∑' k, ‖c k‖ * ((|t k| * b) ^ n / n !) := by
    have h0 : ‖a n‖ * b ^ n = ‖∑' k, c k * ((Complex.I * t k) ^ n / n !) * (b : ℂ) ^ n‖ := by
      rw [tsum_mul_right, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb]
    rw [h0]
    refine tsum_of_norm_bounded (hdom.comp_injective (i := fun k : ι => (k, n))
      fun x y h => congrArg Prod.fst h).hasSum fun k => le_of_eq ?_
    simp only [Function.comp, norm_mul, norm_div, norm_pow, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, mul_pow, abs_of_nonneg hb]
    ring
  have hswap := hdom.prod_symm
  have hmaj : HasSum (fun n : ℕ => ∑' k, ‖c k‖ * ((|t k| * b) ^ n / n !))
      (∑' k, ‖c k‖ * Real.exp (b * |t k|)) := by
    have h1 : (∑' p : ι × ℕ, ‖c p.1‖ * ((|t p.1| * b) ^ p.2 / p.2 !)) =
        ∑' k, ‖c k‖ * Real.exp (b * |t k|) := by
      rw [hdom.tsum_prod]
      refine tsum_congr fun k => ?_
      rw [((real_exp_hasSum (|t k| * b)).mul_left ‖c k‖).tsum_eq, mul_comm b]
    rw [← h1]
    have h2 := (Equiv.prodComm ℕ ι).hasSum_iff.2 hdom.hasSum
    exact h2.prod_fiberwise fun n => (hswap.prod_factor n).hasSum
  refine ⟨a, fun z hz => ?_, ?_, ?_⟩
  · have h1 : (∑' p : ι × ℕ, c p.1 * ((Complex.I * t p.1 * z) ^ p.2 / p.2 !)) =
        ∑' k, c k * Complex.exp (Complex.I * t k * z) := by
      rw [(hterm z hz).tsum_prod]
      refine tsum_congr fun k => ?_
      have h := (complex_exp_hasSum (Complex.I * t k * z)).mul_left (c k)
      exact h.tsum_eq
    rw [← h1]
    have h2 := (Equiv.prodComm ℕ ι).hasSum_iff.2 (hterm z hz).hasSum
    refine h2.prod_fiberwise fun n => ?_
    have h3 := ((hterm z hz).prod_symm.prod_factor n).hasSum
    have h4 : z ^ n • a n =
        ∑' k, c k * ((Complex.I * t k * z) ^ n / n !) := by
      rw [smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      ring
    rw [h4]
    exact h3
  · exact Summable.of_nonneg_of_le (fun n => by positivity) hle hmaj.summable
  · refine (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun n => by positivity) hle
      hmaj.summable) hmaj.summable).trans hmaj.tsum_eq.le

private theorem shift_series {a : ℕ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (ha : Summable (fun n => ‖a n‖ * b ^ n)) :
    ∃ a' : ℕ → ℂ,
      (∀ z g : ℂ, HasSum (fun n => z ^ n • a n) g → HasSum (fun n => z ^ n • a' n) (z ^ 2 * g)) ∧
      Summable (fun n => ‖a' n‖ * b ^ n) ∧ (∑' n, ‖a' n‖ * b ^ n) ≤ ∑' n, ‖a n‖ * b ^ n := by
  let a' : ℕ → ℂ := fun n => if n < 2 then 0 else a (n - 2)
  have h0 : a' 0 = 0 := by simp [a']
  have h1 : a' 1 = 0 := by simp [a']
  have h2 (n : ℕ) : a' (n + 2) = a n := by simp [a']
  have hs : HasSum (fun n => ‖a' n‖ * b ^ n) (b ^ 2 * ∑' n, ‖a n‖ * b ^ n) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, norm_zero, zero_mul, add_zero,
      sub_zero]
    refine (ha.hasSum.mul_left (b ^ 2)).congr_fun fun n => ?_
    rw [h2]; ring
  refine ⟨a', fun z g hg => ?_, hs.summable, ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, smul_zero, add_zero, sub_zero]
    refine (hg.mul_left (z ^ 2)).congr_fun fun n => ?_
    rw [h2, smul_eq_mul, smul_eq_mul]; ring
  · rw [hs.tsum_eq]
    exact mul_le_of_le_one_left (tsum_nonneg fun n => by positivity) (pow_le_one₀ hb hb1)

/-- The disk bound in the form used for the tilted row. -/
theorem exp_disk_bound {s b C M₁ M₂ : ℝ} (hs : Real.exp 50 ≤ s) (hb : 0 < b) (hb1 : b ≤ 1)
    (hC : 0 < C) (c₁ : ι → ℂ) (t₁ : ι → ℝ) (c₂ : κ → ℂ) (t₂ : κ → ℝ)
    (h₁ : Summable fun k => ‖c₁ k‖ * Real.exp (b * |t₁ k|))
    (h₂ : Summable fun k => ‖c₂ k‖ * Real.exp (b * |t₂ k|))
    (hM₁ : (∑' k, ‖c₁ k‖ * Real.exp (b * |t₁ k|)) ≤ M₁)
    (hM₂ : (∑' k, ‖c₂ k‖ * Real.exp (b * |t₂ k|)) ≤ M₂)
    (hM : 2 * M₁ + M₂ ≤ C * s ^ (2 / 7 : ℝ))
    (hreal : ∀ x : ℝ, |x| ≤ b * Real.exp (-100) →
      ‖(1 + (x : ℂ) ^ 2 / 12) * (∑' k, c₁ k * Complex.exp (Complex.I * t₁ k * x)) -
        ∑' k, c₂ k * Complex.exp (Complex.I * t₂ k * x)‖ ≤ C * s ^ (-(45 / 100) : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ b * Real.exp (-100)) :
    ‖(1 + z ^ 2 / 12) * (∑' k, c₁ k * Complex.exp (Complex.I * t₁ k * z)) -
        ∑' k, c₂ k * Complex.exp (Complex.I * t₂ k * z)‖ ≤ 3 * C * s ^ (-(40 / 100) : ℝ) := by
  obtain ⟨a₁, ha₁, hs₁, hm₁⟩ := exists_series c₁ t₁ hb.le h₁
  obtain ⟨a₂, ha₂, hs₂, hm₂⟩ := exists_series c₂ t₂ hb.le h₂
  obtain ⟨a₃, ha₃, hs₃, hm₃⟩ := shift_series hb.le hb1 hs₁
  have hle (n : ℕ) : ‖a₁ n + a₃ n / 12 - a₂ n‖ * b ^ n ≤
      ‖a₁ n‖ * b ^ n + ‖a₃ n‖ * b ^ n + ‖a₂ n‖ * b ^ n := by
    rw [← add_mul, ← add_mul]
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_right ?_ _)) _)
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (by norm_num)
  have hsum := (hs₁.add hs₃).add hs₂
  have hsa := Summable.of_nonneg_of_le (fun n => by positivity) hle hsum
  refine disk_bound (g := fun z => (1 + z ^ 2 / 12) *
    (∑' k, c₁ k * Complex.exp (Complex.I * t₁ k * z)) -
        ∑' k, c₂ k * Complex.exp (Complex.I * t₂ k * z))
    (a := fun n => a₁ n + a₃ n / 12 - a₂ n) hs hb hC (fun z hz => ?_) hsa ?_ hreal hz
  · have := ((ha₁ z hz).add ((ha₃ z _ (ha₁ z hz)).div_const 12)).sub (ha₂ z hz)
    convert this using 1
    · ext n; simp only [smul_eq_mul]; ring
    · ring
  · refine (hsa.tsum_le_tsum hle hsum).trans ?_
    rw [(hs₁.add hs₃).tsum_add hs₂, hs₁.tsum_add hs₃]
    linarith

end Z6.TwoPoint.Tilt
end
