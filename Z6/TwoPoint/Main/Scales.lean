module

public import Z6.TwoPoint.Main.Basics
public import Z6.TwoPoint.Gauss

/-!
# The factor `unitFactor` and elementary exponential bounds
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-! ### Elementary inequalities -/

theorem rpow_le_one_add_sq {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    x ^ p ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h hp
    nlinarith [sq_nonneg x]
  · have : x ^ p ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hp2
    rw [Real.rpow_two] at this
    linarith

theorem one_add_sq_le_exp {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → 1 + x ^ 2 ≤ C * Real.exp (c * x) := by
  refine ⟨1 + 2 / c ^ 2, by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * x) (by positivity) 2
  have h1 := Real.one_le_exp (by positivity : 0 ≤ c * x)
  have h2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2] at h
  have h3 : x ^ 2 = 2 / c ^ 2 * ((c * x) ^ 2 / 2) := by field_simp
  rw [add_mul, one_mul]
  refine add_le_add h1 ?_
  rw [h3]
  gcongr

/-- `x^p e^{-cx} ≤ C x^q e^{-kx}` when `0 ≤ p - q ≤ 2` and `k < c`. -/
theorem rpow_exp_le {c k : ℝ} (hk : k < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, q ≤ p → p ≤ q + 2 → ∀ x : ℝ, 0 < x →
      x ^ p * Real.exp (-c * x) ≤ C * (x ^ q * Real.exp (-k * x)) := by
  obtain ⟨C, hC, h⟩ := one_add_sq_le_exp (sub_pos.2 hk)
  refine ⟨C, hC, fun p q h1 h2 x hx => ?_⟩
  have h3 := rpow_le_one_add_sq hx.le (sub_nonneg.2 h1) (by linarith : p - q ≤ 2)
  have h4 : x ^ p = x ^ q * x ^ (p - q) := by rw [← Real.rpow_add hx]; ring_nf
  have h5 : Real.exp (-k * x) = Real.exp ((c - k) * x) * Real.exp (-c * x) := by
    rw [← Real.exp_add]; ring_nf
  have h6 := h x hx.le
  rw [h4, h5]
  calc x ^ q * x ^ (p - q) * Real.exp (-c * x)
      ≤ x ^ q * (C * Real.exp ((c - k) * x)) * Real.exp (-c * x) := by
        gcongr; exact h3.trans h6
    _ = _ := by ring

/-! ### The factor `unitFactor` -/

theorem Clock.unitFactor_eq {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) {t r : ℝ}
    (ht : 0 < t) (hr : 2 ≤ r) :
    unitFactor L t r =
      (r / len L t) ^ 4 / (flowS L (intAt L t) * (2 * Real.log r) ^ (1 / 21 : ℝ)) := by
  have h1 := H.len_sq ht.le
  have h2 := H.len_pos ht
  have h3 := H.S_pos ht
  have h4 : 0 < (2 * Real.log r) ^ (1 / 21 : ℝ) := by
    have := one_le_two_log hr
    positivity
  have hr0 : 0 < r := by linarith
  have h5 : Real.exp t = len L t ^ 2 / flowS L (intAt L t) := by
    rw [h1]; field_simp
  rw [unitFactor, H.chi ht.le, h5, gaugeU]
  field_simp

theorem Clock.unitFactor_pos {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) {t r : ℝ}
    (ht : 0 < t) (hr : 2 ≤ r) : 0 < unitFactor L t r := by
  have := gaugeU_pos hr
  have := H.len_pos ht
  rw [unitFactor, H.chi ht.le]
  positivity

theorem Clock.S_lower {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) :
    ∀ᶠ t : ℝ in atTop, cS / 2 * t ^ (-(1 / 21) : ℝ) ≤ flowS L (intAt L t) := by
  have := H.cS_pos
  filter_upwards [H.S_lim.eventually (lt_mem_nhds (by linarith : cS / 2 < cS)),
    eventually_gt_atTop 0] with t h ht
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact h.le

theorem Clock.G_upper {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) :
    ∀ᶠ t : ℝ in atTop, 0 < flowG L (intAt L t) ∧
      (flowG L (intAt L t))⁻¹ ≤ 2 / cG * t ^ (2 / 7 : ℝ) := by
  have := H.cG_pos
  filter_upwards [H.G_lim.eventually (lt_mem_nhds (by linarith : cG / 2 < cG)),
    eventually_gt_atTop 0] with t h ht
  have hp : 0 < t ^ (2 / 7 : ℝ) := by positivity
  have hg : 0 < flowG L (intAt L t) :=
    pos_of_mul_pos_left ((by positivity : 0 < cG / 2).trans h) hp.le
  refine ⟨hg, ?_⟩
  rw [inv_le_iff_one_le_mul₀ hg]
  have h2 : 2 / cG * (cG / 2) = 1 := by field_simp
  calc (1 : ℝ) = 2 / cG * (cG / 2) := h2.symm
    _ ≤ 2 / cG * (flowG L (intAt L t) * t ^ (2 / 7 : ℝ)) := by gcongr
    _ = _ := by ring

/-- `t ≤ 4 log ξ` at late times. -/
theorem Clock.time_le_log {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) :
    ∀ᶠ t : ℝ in atTop, t ≤ 4 * Real.log (len L t) := by
  have hc := H.cS_pos
  have h1 : Tendsto (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-(1/2) * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)
  filter_upwards [H.S_lower, eventually_ge_atTop 1,
    h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cS / 2))] with t hS ht h2
  have ht0 : 0 < t := by linarith
  have hl := H.len_pos ht0
  have h3 : Real.exp (t / 2) ≤ len L t ^ 2 := by
    rw [H.len_sq ht0.le]
    have h4 : Real.exp (-(1/2) * t) ≤ flowS L (intAt L t) := by
      refine le_trans ?_ hS
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h5 : t ^ (1 / 21 : ℝ) ≤ t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      calc _ ≤ Real.exp (-(1/2) * t) * t ^ (1 : ℝ) := by gcongr
        _ ≤ _ := by rw [mul_comm]; exact h2.le
    calc Real.exp (t / 2) = Real.exp (-(1/2) * t) * Real.exp t := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr
  have h6 := Real.log_le_log (Real.exp_pos _) h3
  rw [Real.log_exp, Real.log_pow] at h6
  push_cast at h6
  linarith

/-- Source: `tp:crude`, step 1. -/
theorem Clock.unitFactor_le {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ r : ℝ, 6 ≤ r →
      unitFactor L t r ≤ C * t ^ (1 / 21 : ℝ) * (r / len L t) ^ 4 ∧
      unitFactor L t r ≤ C * ((r / len L t) ^ (7 / 2 : ℝ) + (r / len L t) ^ 4) := by
  have hc := H.cS_pos
  refine ⟨8 / cS, by positivity, ?_⟩
  filter_upwards [H.S_lower, eventually_ge_atTop 1, H.time_le_log] with t hS ht hlog r hr
  have ht0 : 0 < t := by linarith
  have hl := H.len_pos ht0
  have hr0 : 0 < r := by linarith
  have hS0 := H.S_pos ht0
  have h2l := one_le_two_log (by linarith : 2 ≤ r)
  set ρ := r / len L t with hρ
  have hρ0 : 0 < ρ := by positivity
  have ht21 : 0 < t ^ (1 / 21 : ℝ) := by positivity
  have hl21 : 0 < (2 * Real.log r) ^ (1 / 21 : ℝ) := by positivity
  have key : unitFactor L t r ≤ 2 / cS * (t / (2 * Real.log r)) ^ (1 / 21 : ℝ) * ρ ^ 4 := by
    rw [H.unitFactor_eq ht0 (by linarith), Real.div_rpow ht0.le (by linarith)]
    rw [Real.rpow_neg ht0.le] at hS
    calc ρ ^ 4 / (flowS L (intAt L t) * (2 * Real.log r) ^ (1 / 21 : ℝ))
        ≤ ρ ^ 4 / (cS / 2 * (t ^ (1 / 21 : ℝ))⁻¹ * (2 * Real.log r) ^ (1 / 21 : ℝ)) := by
          gcongr
      _ = _ := by field_simp
  constructor
  · refine key.trans ?_
    have h1 : (t / (2 * Real.log r)) ^ (1 / 21 : ℝ) ≤ t ^ (1 / 21 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (div_le_self ht0.le h2l) (by norm_num)
    have h2 : 2 / cS ≤ 8 / cS := by gcongr; norm_num
    gcongr
  · refine key.trans ?_
    have hlr : 1 ≤ Real.log r := by
      rw [Real.le_log_iff_exp_le hr0]
      linarith [Real.exp_one_lt_d9]
    have h1 : Real.log (len L t) = Real.log r + Real.log ρ⁻¹ := by
      rw [← Real.log_mul hr0.ne' (by positivity), hρ]
      congr 1
      field_simp
    have h2 : Real.log ρ⁻¹ ≤ 2 * ρ⁻¹ ^ (1 / 2 : ℝ) := by
      have := Real.log_le_rpow_div (x := ρ⁻¹) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hq : 0 < ρ⁻¹ ^ (1 / 2 : ℝ) := by positivity
    have h3 : t / (2 * Real.log r) ≤ 2 + 4 * ρ⁻¹ ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 : (t / (2 * Real.log r)) ^ (1 / 21 : ℝ) ≤ 4 * (1 + ρ⁻¹ ^ (1 / 2 : ℝ)) := by
      have h5 : (t / (2 * Real.log r)) ^ (1 / 21 : ℝ) ≤ 1 + t / (2 * Real.log r) := by
        have h0 : 0 < t / (2 * Real.log r) := by positivity
        rcases le_total (t / (2 * Real.log r)) 1 with h | h
        · linarith [Real.rpow_le_one h0.le h (by norm_num : (0 : ℝ) ≤ 1 / 21)]
        · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 21 : ℝ) ≤ 1)
          rw [Real.rpow_one] at this
          linarith
      linarith
    have h6 : ρ⁻¹ ^ (1 / 2 : ℝ) * ρ ^ 4 = ρ ^ (7 / 2 : ℝ) := by
      rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le, ← Real.rpow_natCast,
        ← Real.rpow_add hρ0]
      norm_num
    calc _ ≤ 2 / cS * (4 * (1 + ρ⁻¹ ^ (1 / 2 : ℝ))) * ρ ^ 4 := by gcongr
      _ = 8 / cS * (ρ⁻¹ ^ (1 / 2 : ℝ) * ρ ^ 4 + ρ ^ 4) := by ring
      _ = _ := by rw [h6]

/-- The main term. Source: `tp:crude`, step 1. -/
theorem Clock.main_le {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ r : ℝ, 6 ≤ r →
      ∀ d ∈ Ioc (0 : ℝ) 1,
      0 < unitFactor L t r * smoothKernelH d (r / len L t) ∧
      unitFactor L t r * smoothKernelH d (r / len L t) ≤
        C * ((r / len L t) ^ (3 / 2 : ℝ) + (r / len L t) ^ (2 : ℝ)) *
          Real.exp (-c * (r / len L t)) := by
  obtain ⟨K, hK, h⟩ := H.unitFactor_le
  obtain ⟨-, -, -, -, -, -, -, -, C, c, hC, hc, hH⟩ := heatInverse
  refine ⟨K * (Real.exp 6 * C), c, by positivity, hc, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with t h1 ht r hr d hd
  have hl := H.len_pos ht
  have hu := H.unitFactor_pos ht (by linarith : 2 ≤ r)
  set ρ := r / len L t with hρ
  have hρ0 : 0 < ρ := by have : 0 < r := by linarith
                         positivity
  obtain ⟨h2, h3⟩ := hH ρ hρ0
  obtain ⟨h4, h5⟩ := h3 d hd
  refine ⟨mul_pos hu h4, ?_⟩
  have h6 : smoothKernelH d ρ ≤ Real.exp 6 * (C / ρ ^ 2 * Real.exp (-c * ρ)) := by
    refine h5.trans ?_
    have hd2 : d ^ 2 ≤ 1 := pow_le_one₀ hd.1.le hd.2
    have h7 : Real.exp (6 * d ^ 2) ≤ Real.exp 6 := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ Real.exp (6 * d ^ 2) * (C / ρ ^ 2 * Real.exp (-c * ρ)) := by gcongr
      _ ≤ _ := by gcongr
  have e1 : ρ ^ (7 / 2 : ℝ) = ρ ^ (3 / 2 : ℝ) * ρ ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hρ0]; norm_num
  have e2 : ρ ^ (2 : ℝ) = ρ ^ 2 := Real.rpow_two ρ
  calc _ ≤ K * (ρ ^ (7 / 2 : ℝ) + ρ ^ 4) * (Real.exp 6 * (C / ρ ^ 2 * Real.exp (-c * ρ))) :=
        mul_le_mul (h1 r hr).2 h6 h4.le (by positivity)
    _ = _ := by rw [e1, e2]; field_simp

end Z6.TwoPoint.Main
end
