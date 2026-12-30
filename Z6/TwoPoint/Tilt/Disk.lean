module

public import Mathlib

/-!
# Interpolation on a disk
Lagrange interpolation at `l + 1` equidistant real nodes, `l = ⌊log s / 50⌋`.
-/

public section
open Finset
open scoped Nat

namespace Z6.TwoPoint.Tilt

private theorem prod_erase_split (f : ℕ → ℝ) (i k : ℕ) :
    ∏ j ∈ (range (i + k + 1)).erase i, f j =
      (∏ j ∈ range i, f j) * ∏ j ∈ range k, f (i + 1 + j) := by
  induction k with
  | zero => simp [Finset.range_add_one]
  | succ k ih =>
    have h : (range (i + (k + 1) + 1)).erase i =
        insert (i + 1 + k) ((range (i + k + 1)).erase i) := by
      ext j
      simp only [mem_erase, mem_range, mem_insert]
      omega
    rw [h, prod_insert (by simp only [mem_erase, mem_range]; omega), ih, prod_range_succ]
    ring

private theorem prod_below (i : ℕ) : ∏ j ∈ range i, |(i : ℝ) - j| = i ! := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    push_cast
    simp only [add_sub_add_right_eq_sub, ih, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    ring

private theorem prod_above (i k : ℕ) :
    ∏ j ∈ range k, |(i : ℝ) - ((i + 1 + j : ℕ) : ℝ)| = k ! := by
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  refine prod_congr rfl fun j _ => ?_
  rw [show (i : ℝ) - (i + 1 + j) = -((j : ℝ) + 1) by ring, abs_neg, abs_of_nonneg (by positivity)]

private theorem prod_dist {l i : ℕ} (hi : i ≤ l) :
    ∏ j ∈ (range (l + 1)).erase i, |(i : ℝ) - j| = i ! * (l - i)! := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [prod_erase_split (fun j => |(i : ℝ) - j|), prod_below, prod_above, Nat.add_sub_cancel_left]

/-- The `i`th of `l + 1` equidistant nodes in `[-h, h]`. -/
private noncomputable def node (h : ℝ) (l i : ℕ) : ℝ := -h + 2 * h * i / l

private noncomputable def coef (h : ℝ) (l i : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ (range (l + 1)).erase i, (((node h l i : ℂ) - node h l j)⁻¹ * (z - node h l j))

private theorem abs_node {h : ℝ} (hh : 0 < h) {l i : ℕ} (hl : 0 < l) (hi : i ≤ l) :
    |node h l i| ≤ h := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : (i : ℝ) / l ≤ 1 := (div_le_one hl').2 (by exact_mod_cast hi)
  have h0 : (0 : ℝ) ≤ (i : ℝ) / l := by positivity
  rw [node, mul_div_assoc, abs_le]
  constructor <;> nlinarith

private theorem node_sub {h : ℝ} {l i j : ℕ} :
    node h l i - node h l j = 2 * h / l * ((i : ℝ) - j) := by
  simp only [node]; ring

private theorem coef_le {h : ℝ} (hh : 0 < h) {l i : ℕ} (hl : 0 < l) (hi : i ≤ l) {z : ℂ}
    (hz : ‖z‖ ≤ h) : ‖coef h l i z‖ ≤ (l : ℝ) ^ l / (i ! * (l - i)!) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  rw [coef, norm_prod, ← prod_dist hi]
  have hc : ((range (l + 1)).erase i).card = l := by
    rw [card_erase_of_mem (by simp; omega), card_range]; rfl
  calc _ ≤ ∏ j ∈ (range (l + 1)).erase i, ((l : ℝ) / |(i : ℝ) - j|) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
        have hj' := mem_erase.1 hj
        have hjl : j ≤ l := by have := mem_range.1 hj'.2; omega
        have hne : 0 < |(i : ℝ) - j| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hj'.1.symm))
        have h1 : ‖z - (node h l j : ℂ)‖ ≤ 2 * h := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith [abs_node hh hl hjl]
        rw [norm_mul, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, node_sub,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * h / l)]
        calc _ ≤ (2 * h / l * |(i : ℝ) - j|)⁻¹ * (2 * h) := by gcongr
          _ = _ := by field_simp
    _ = _ := by rw [prod_div_distrib, prod_const, hc]

private theorem sum_coef_le {h : ℝ} (hh : 0 < h) {l : ℕ} (hl : 0 < l) {z : ℂ} (hz : ‖z‖ ≤ h) :
    ∑ i ∈ range (l + 1), ‖coef h l i z‖ ≤ (2 * Real.exp 1) ^ l := by
  have h1 : ∑ i ∈ range (l + 1), (l : ℝ) ^ l / (i ! * (l - i)!) = (l : ℝ) ^ l / l ! * 2 ^ l := by
    have h2 : ((2 : ℝ)) ^ l = ∑ i ∈ range (l + 1), (l.choose i : ℝ) := by
      exact_mod_cast (Nat.sum_range_choose l).symm
    rw [h2, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_choose ℝ (by have := mem_range.1 hi; omega : i ≤ l)]
    have : (l ! : ℝ) ≠ 0 := by positivity
    field_simp
  have h3 : (l : ℝ) ^ l / l ! ≤ Real.exp 1 ^ l := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  calc _ ≤ ∑ i ∈ range (l + 1), (l : ℝ) ^ l / (i ! * (l - i)!) :=
        sum_le_sum fun i hi => coef_le hh hl (by have := mem_range.1 hi; omega) hz
    _ = _ := h1
    _ ≤ Real.exp 1 ^ l * 2 ^ l := by gcongr
    _ = _ := by rw [mul_pow, mul_comm]

private theorem pow_interp {h : ℝ} (hh : 0 < h) {l n : ℕ} (hl : 0 < l) (hn : n ≤ l) (z : ℂ) :
    z ^ n = ∑ i ∈ range (l + 1), coef h l i z * (node h l i : ℂ) ^ n := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hinj : Set.InjOn (fun i => (node h l i : ℂ)) (range (l + 1) : Finset ℕ) := by
    intro i _ j _ hij
    have h1 : node h l i - node h l j = 0 := sub_eq_zero.2 (Complex.ofReal_injective hij)
    rw [node_sub] at h1
    have h2 : (i : ℝ) - j = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (by positivity)
      · exact h
    exact_mod_cast sub_eq_zero.1 h2
  have hd : (Polynomial.X ^ n : Polynomial ℂ).degree < (range (l + 1)).card := by
    rw [Polynomial.degree_X_pow, card_range]
    exact_mod_cast Nat.lt_succ_of_le hn
  have := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hinj hd)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at this
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at this
  rw [this]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 1
  simp [coef, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Taylor tail on the small disk. -/
private theorem tail_le {b M : ℝ} (hb : 0 < b) {g : ℂ → E} {a : ℕ → E}
    (hg : ∀ z : ℂ, ‖z‖ ≤ b → HasSum (fun n => z ^ n • a n) (g z))
    (hs : Summable (fun n => ‖a n‖ * b ^ n)) (hM : (∑' n, ‖a n‖ * b ^ n) ≤ M) (l : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ b * Real.exp (-100)) :
    ‖g z - ∑ n ∈ range (l + 1), z ^ n • a n‖ ≤ Real.exp (-100) ^ (l + 1) * M := by
  have he : Real.exp (-100) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hzb : ‖z‖ ≤ b := hz.trans (mul_le_of_le_one_right hb.le he)
  have h1 := (hasSum_nat_add_iff' (l + 1)).2 (hg z hzb)
  have h2 := ((summable_nat_add_iff (l + 1)).2 hs).hasSum.mul_left (Real.exp (-100) ^ (l + 1))
  refine (h1.norm_le_of_bounded h2 fun n => ?_).trans ?_
  · rw [norm_smul, norm_pow]
    calc ‖z‖ ^ (n + (l + 1)) * ‖a (n + (l + 1))‖
        ≤ (b * Real.exp (-100)) ^ (n + (l + 1)) * ‖a (n + (l + 1))‖ := by gcongr
      _ = Real.exp (-100) ^ (l + 1) * (Real.exp (-100) ^ n *
          (‖a (n + (l + 1))‖ * b ^ (n + (l + 1)))) := by rw [mul_pow, pow_add (Real.exp _)]; ring
      _ ≤ Real.exp (-100) ^ (l + 1) * (1 * (‖a (n + (l + 1))‖ * b ^ (n + (l + 1)))) := by
          gcongr
          exact pow_le_one₀ (Real.exp_pos _).le he
      _ = _ := by rw [one_mul]
  · gcongr
    refine le_trans ?_ hM
    rw [← hs.sum_add_tsum_nat_add (l + 1)]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)

/-- Source: `tp:interp` (with the explicit constant `3`). -/
theorem disk_bound {s b C : ℝ} (hs : Real.exp 50 ≤ s) (hb : 0 < b) (hC : 0 < C)
    {g : ℂ → E} {a : ℕ → E}
    (hg : ∀ z : ℂ, ‖z‖ ≤ b → HasSum (fun n => z ^ n • a n) (g z))
    (ha : Summable (fun n => ‖a n‖ * b ^ n))
    (hM : (∑' n, ‖a n‖ * b ^ n) ≤ C * s ^ (2 / 7 : ℝ))
    (hreal : ∀ x : ℝ, |x| ≤ b * Real.exp (-100) → ‖g x‖ ≤ C * s ^ (-(45 / 100) : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ b * Real.exp (-100)) :
    ‖g z‖ ≤ 3 * C * s ^ (-(40 / 100) : ℝ) := by
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs
  have hlog : 50 ≤ Real.log s := (Real.le_log_iff_exp_le hs0).2 hs
  set l : ℕ := ⌊Real.log s / 50⌋₊ with hldef
  have hl1 : (l : ℝ) ≤ Real.log s / 50 := Nat.floor_le (by positivity)
  have hl2 : Real.log s / 50 < l + 1 := Nat.lt_floor_add_one _
  have hl : 0 < l := Nat.floor_pos.2 (by linarith)
  have hh : 0 < b * Real.exp (-100) := by positivity
  set h := b * Real.exp (-100)
  set u := s ^ (-(45 / 100) : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs0 _
  -- the tail
  have hT : Real.exp (-100) ^ (l + 1) * (C * s ^ (2 / 7 : ℝ)) ≤ C * u := by
    have : Real.exp (-100) ^ (l + 1) * s ^ (2 / 7 : ℝ) ≤ u := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hs0, hu, Real.rpow_def_of_pos hs0,
        ← Real.exp_add]
      apply Real.exp_le_exp.2
      push_cast
      nlinarith
    nlinarith
  have hP : ∀ y : ℂ, ‖y‖ ≤ h → ‖g y - ∑ n ∈ range (l + 1), y ^ n • a n‖ ≤ C * u :=
    fun y hy => (tail_le hb hg ha hM l hy).trans hT
  have hinter : ∑ n ∈ range (l + 1), z ^ n • a n =
      ∑ i ∈ range (l + 1), coef h l i z •
        ∑ n ∈ range (l + 1), (node h l i : ℂ) ^ n • a n := by
    simp_rw [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← sum_smul, ← pow_interp hh hl (by have := mem_range.1 hn; omega)]
  have hnode : ∀ i ∈ range (l + 1), ‖∑ n ∈ range (l + 1), (node h l i : ℂ) ^ n • a n‖ ≤
      2 * (C * u) := by
    intro i hi
    have hi' := abs_node hh hl (by have := mem_range.1 hi; omega : i ≤ l)
    have h1 := hP (node h l i) (by rwa [Complex.norm_real, Real.norm_eq_abs])
    have h2 := hreal _ hi'
    calc _ = ‖g (node h l i) - (g (node h l i) -
          ∑ n ∈ range (l + 1), (node h l i : ℂ) ^ n • a n)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hpoly : ‖∑ n ∈ range (l + 1), z ^ n • a n‖ ≤ (2 * Real.exp 1) ^ l * (2 * (C * u)) := by
    rw [hinter]
    refine (norm_sum_le _ _).trans ?_
    have h0 : 0 ≤ 2 * (C * u) := by positivity
    refine le_trans (sum_le_sum (g := fun i => ‖coef h l i z‖ * (2 * (C * u))) fun i hi => ?_) ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hnode i hi) (norm_nonneg _)
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_coef_le hh hl hz) h0
  have hpow : (2 * Real.exp 1) ^ l * u ≤ s ^ (-(40 / 100) : ℝ) := by
    have h2 : (2 : ℝ) * Real.exp 1 = Real.exp (Real.log 2 + 1) := by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [h2, ← Real.exp_nat_mul, hu, Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0,
      ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := Real.log_two_lt_d9
    have := Real.log_two_gt_d9
    nlinarith
  have hule : u ≤ s ^ (-(40 / 100) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ((Real.one_le_exp (by norm_num)).trans hs) (by norm_num)
  calc ‖g z‖ = ‖(g z - ∑ n ∈ range (l + 1), z ^ n • a n) + ∑ n ∈ range (l + 1), z ^ n • a n‖ := by
        rw [sub_add_cancel]
    _ ≤ C * u + (2 * Real.exp 1) ^ l * (2 * (C * u)) := (norm_add_le _ _).trans
        (add_le_add (hP z hz) hpoly)
    _ = C * u + 2 * C * ((2 * Real.exp 1) ^ l * u) := by ring
    _ ≤ C * s ^ (-(40 / 100) : ℝ) + 2 * C * s ^ (-(40 / 100) : ℝ) := by gcongr
    _ = _ := by ring

end Z6.TwoPoint.Tilt
end
