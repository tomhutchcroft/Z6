module

public import Mathlib

/-!
# Elementary asymptotics in the time
-/

@[expose] public noncomputable section
open Filter Set Asymptotics
open scoped Topology

namespace Z6.TwoPoint.Lower

/-- Squared logarithms are absorbed by any power. -/
theorem eventually_log_sq_le (s : ℝ) (hs : 0 < s) :
    ∀ᶠ t : ℝ in atTop, (1 + Real.log t) ^ 2 ≤ t ^ s := by
  have h1 : (fun t : ℝ => Real.log t) =o[atTop] fun t => t ^ (s / 2) :=
    isLittleO_log_rpow_atTop (by positivity)
  have h2 := h1.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have h3 := (tendsto_rpow_atTop (show 0 < s / 2 by positivity)).eventually_ge_atTop 2
  filter_upwards [h2, h3, eventually_ge_atTop 1] with t h2 h3 h4
  have hl := Real.log_nonneg h4
  have h0 : 0 < t := by linarith
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h2
  have e : t ^ s = (t ^ (s / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
  rw [e]
  gcongr
  linarith

/-- The far Gaussian loss is smaller than any power. -/
theorem eventually_far_le (α : ℝ) (hα : 0 < α) :
    ∀ᶠ t : ℝ in atTop, ((t ^ (-α)) ^ 6)⁻¹ * Real.exp (-(1 / (18 * t ^ (-α)))) ≤
      t ^ (-(α / 128)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7 : ℝ) (1 / 18) (by norm_num)).comp
    (tendsto_rpow_atTop hα)
  have h1 := h.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [h1, eventually_ge_atTop 1] with t h1 h2
  have h0 : 0 < t := by linarith
  simp only [Function.comp] at h1
  have ht : 0 < t ^ α := Real.rpow_pos_of_pos h0 α
  have e : t ^ (-α) = (t ^ α)⁻¹ := Real.rpow_neg h0.le α
  have e7 : (t ^ α) ^ (7 : ℝ) = (t ^ α) ^ 7 := by exact_mod_cast Real.rpow_natCast (t ^ α) 7
  rw [e7] at h1
  have h3 : ((t ^ (-α)) ^ 6)⁻¹ * Real.exp (-(1 / (18 * t ^ (-α)))) ≤ (t ^ α)⁻¹ := by
    rw [e, inv_pow, inv_inv, show -(1 / (18 * (t ^ α)⁻¹)) = -(1 / 18) * t ^ α by field_simp,
      ← one_div, le_div_iff₀ ht]
    calc _ = (t ^ α) ^ 7 * Real.exp (-(1 / 18) * t ^ α) := by ring
      _ ≤ 1 := h1.le
  refine h3.trans ?_
  rw [← e]
  exact Real.rpow_le_rpow_of_exponent_le h2 (by linarith)

/-- A function whose logarithm has slope at least `1/3` beats any power. -/
theorem eventually_inv_le_of_slope (f : ℝ → ℝ) (s : ℝ)
    (h : ∀ᶠ t : ℝ in atTop, 0 < f t ∧
      ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (f s)) u t) :
    ∀ᶠ t : ℝ in atTop, (f t)⁻¹ ≤ t ^ (-s) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  have hmono : MonotoneOn (fun t => Real.log (f t) - t / 3) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) ?_ ?_ ?_
    · intro t ht
      obtain ⟨-, u, -, hu⟩ := hT t ht
      exact (hu.sub ((hasDerivAt_id t).div_const 3)).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨-, u, -, hu⟩ := hT t (interior_subset ht)
      exact (hu.sub ((hasDerivAt_id t).div_const 3)).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨-, u, hu1, hu⟩ := hT t (interior_subset ht)
      have := (hu.sub ((hasDerivAt_id t).div_const 3)).deriv
      have e : deriv (fun t => Real.log (f t) - t / 3) t = u - 1 / 3 := this
      rw [e]; linarith [hu1.1]
  set c := Real.log (f T) - T / 3 with hc
  have h1 : (fun t : ℝ => Real.log t) =o[atTop] fun t => t := Real.isLittleO_log_id_atTop
  have h2 := h1.bound (show (0 : ℝ) < 1 / (6 * (|s| + 1)) by positivity)
  filter_upwards [h2, eventually_ge_atTop T, eventually_ge_atTop 1,
    eventually_ge_atTop (6 * |c|)] with t h2 h3 h4 h5
  have h0 : 0 < t := by linarith
  have hf := (hT t h3).1
  have hl := Real.log_nonneg h4
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg h0.le] at h2
  have h6 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h3) h3
  change c ≤ Real.log (f t) - t / 3 at h6
  have h7 : s * Real.log t ≤ t / 6 := by
    calc s * Real.log t ≤ (|s| + 1) * Real.log t := by
          gcongr; linarith [le_abs_self s]
      _ ≤ (|s| + 1) * (1 / (6 * (|s| + 1)) * t) := by gcongr
      _ = t / 6 := by field_simp
  have h8 : s * Real.log t ≤ Real.log (f t) := by
    have := neg_abs_le c
    linarith
  rw [Real.rpow_neg h0.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos h0 s) ?_
  rw [Real.rpow_def_of_pos h0, ← Real.le_log_iff_exp_le hf, mul_comm]
  exact h8

/-- Powers of a base at least one. -/
theorem rpow_mono' {t : ℝ} (ht : 1 ≤ t) {a b : ℝ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  Real.rpow_le_rpow_of_exponent_le ht h

theorem rpow_pow' {t : ℝ} (ht : 0 < t) (a : ℝ) (n : ℕ) : (t ^ a) ^ n = t ^ (a * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]

/-- The loss term. -/
theorem loss_scalars {α t D c₄ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1 / 100) (ht : 1 ≤ t)
    (hD : 0 < D) (h4 : 0 < c₄) :
    ((t ^ (-α)) ^ 6)⁻¹ * ((t ^ (-α)) ^ 8 / 2 + ((t ^ (-α)) ^ 16)⁻¹ * (D / (c₄ * t))) ≤
      t ^ (-(α / 128)) + 1 / c₄ * t ^ (-(α / 128)) * D := by
  have ht0 : 0 < t := by linarith
  set d := t ^ (-α) with hd
  have hd0 : 0 < d := Real.rpow_pos_of_pos ht0 _
  have e1 : (d ^ 6)⁻¹ * (d ^ 8 / 2) = d ^ 2 / 2 := by field_simp
  have e2 : (d ^ 6)⁻¹ * ((d ^ 16)⁻¹ * (D / (c₄ * t))) = 1 / c₄ * ((d ^ 22)⁻¹ * t⁻¹) * D := by
    field_simp
  have a1 : d ^ 2 ≤ t ^ (-(α / 128)) := by
    rw [hd, rpow_pow' ht0]; apply rpow_mono' ht; push_cast; linarith
  have a2 : (d ^ 22)⁻¹ * t⁻¹ ≤ t ^ (-(α / 128)) := by
    have e3 : (d ^ 22)⁻¹ * t⁻¹ = t ^ (22 * α - 1) := by
      rw [hd, rpow_pow' ht0, ← Real.rpow_neg ht0.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    rw [e3]; apply rpow_mono' ht; linarith
  rw [mul_add, e1, e2]
  refine add_le_add (by linarith [pow_pos hd0 2]) ?_
  gcongr

/-- The mass of the small clusters. -/
theorem small_scalars {α t D C₂ C₃ : ℝ} (hα : 0 < α) (ht : 1 ≤ t)
    (hD : 0 < D) (h2 : 0 < C₂) (h3 : 0 < C₃)
    (hlog : (1 + Real.log t) ^ 2 ≤ t ^ (α / 128)) :
    let δ := C₂ * ((t ^ (-α)) ^ (1/4 : ℝ)) ^ (1/4 : ℝ)
    D * δ + (1 + C₃ * (1 + Real.log t) ^ 2) * D ^ (3/4 : ℝ) * δ ^ (1/4 : ℝ) ≤
      (C₂ + (1 + C₃) * C₂ ^ (1/4 : ℝ)) * t ^ (-(α / 128)) * (1 + D) := by
  intro δ
  have ht0 : 0 < t := by linarith
  set q := t ^ (-(α / 128)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos ht0 _
  have hh4 : ((t ^ (-α)) ^ (1/4 : ℝ)) ^ (1/4 : ℝ) = t ^ (-α / 16) := by
    rw [← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hδ : δ = C₂ * t ^ (-α / 16) := by simp only [δ]; rw [hh4]
  have hL0 : 1 ≤ (1 + Real.log t) ^ 2 := one_le_pow₀ (by linarith [Real.log_nonneg ht])
  have hc : 0 < C₂ ^ (1/4 : ℝ) := Real.rpow_pos_of_pos h2 _
  have hp : 0 < t ^ (-α / 64) := Real.rpow_pos_of_pos ht0 _
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have b1 : δ ≤ C₂ * q := by
    rw [hδ, hq]; gcongr
    linarith
  have b2 : (1 + C₃ * (1 + Real.log t) ^ 2) * δ ^ (1/4 : ℝ) ≤ (1 + C₃) * C₂ ^ (1/4 : ℝ) * q := by
    have e : δ ^ (1/4 : ℝ) = C₂ ^ (1/4 : ℝ) * t ^ (-α / 64) := by
      rw [hδ, Real.mul_rpow h2.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
      congr 2; ring
    have e2 : t ^ (α / 128) * t ^ (-α / 64) = q := by
      rw [← Real.rpow_add ht0, hq]; congr 1; ring
    have e3 : 1 + C₃ * (1 + Real.log t) ^ 2 ≤ (1 + C₃) * t ^ (α / 128) := by
      have := mul_le_mul_of_nonneg_left hlog h3.le
      linarith
    calc _ ≤ ((1 + C₃) * t ^ (α / 128)) * δ ^ (1/4 : ℝ) := by gcongr
      _ = (1 + C₃) * C₂ ^ (1/4 : ℝ) * (t ^ (α / 128) * t ^ (-α / 64)) := by rw [e]; ring
      _ = _ := by rw [e2]
  have hD34 : D ^ (3/4 : ℝ) ≤ 1 + D := by
    rcases le_total D 1 with h | h
    · linarith [Real.rpow_le_one hD.le h (show (0:ℝ) ≤ 3/4 by norm_num)]
    · have := Real.rpow_le_rpow_of_exponent_le h (show (3/4 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at this; linarith
  have c1 : D * δ ≤ (1 + D) * (C₂ * q) :=
    mul_le_mul (by linarith) b1 hδ0.le (by linarith)
  have c2 := mul_le_mul hD34 b2 (by positivity) (by linarith)
  calc _ = D * δ + D ^ (3/4 : ℝ) * ((1 + C₃ * (1 + Real.log t) ^ 2) * δ ^ (1/4 : ℝ)) := by ring
    _ ≤ (1 + D) * (C₂ * q) + (1 + D) * ((1 + C₃) * C₂ ^ (1/4 : ℝ) * q) := add_le_add c1 c2
    _ = _ := by ring

theorem cutoff_scalars {α t : ℝ} (hα : 0 < α) (ht : 1 ≤ t) :
    t ^ (-α) / ((t ^ (-α)) ^ (1/4 : ℝ)) ^ 2 ≤ t ^ (-(α / 128)) := by
  have ht0 : 0 < t := by linarith
  rw [← Real.rpow_mul ht0.le, rpow_pow' ht0, div_eq_mul_inv, ← Real.rpow_neg ht0.le,
    ← Real.rpow_add ht0]
  apply rpow_mono' ht; push_cast; linarith

/-- Adding the four errors. -/
theorem add_errors {q D E₁ E₂ E₃ E₄ C₀ C₁ K c : ℝ} (hq : 0 < q) (hD : 0 < D) (h0 : 0 < C₀)
    (h1 : 0 < C₁) (hc : 0 < c) (e1 : E₁ ≤ q + c * q * D) (e2 : E₂ ≤ q)
    (e3 : E₃ ≤ K * q * (1 + D)) (e4 : E₄ ≤ q) :
    E₁ + 2 * (E₂ + (1 + C₀) * E₃) + C₁ * E₄ ≤
      (C₁ + 1 + c + 2 * (1 + (1 + C₀) * K)) * q * (1 + D) := by
  have g : q ≤ q * (1 + D) := le_mul_of_one_le_right hq.le (by linarith)
  have g1 : E₁ ≤ q * (1 + D) + c * (q * (1 + D)) := by
    have : c * q * D ≤ c * (q * (1 + D)) := by
      rw [mul_assoc]; gcongr; linarith
    linarith
  have g3 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 1 + C₀ by linarith)
  have g4 := mul_le_mul_of_nonneg_left (e4.trans g) h1.le
  have g2 := e2.trans g
  calc _ ≤ (q * (1 + D) + c * (q * (1 + D))) + 2 * (q * (1 + D) + (1 + C₀) * (K * q * (1 + D))) +
        C₁ * (q * (1 + D)) :=
        add_le_add (add_le_add g1 (mul_le_mul_of_nonneg_left (add_le_add g2 g3) (by norm_num))) g4
    _ = _ := by ring

end Z6.TwoPoint.Lower
end
