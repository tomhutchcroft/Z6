module

public import Z6.TwoPoint.Contact.Late

/-!
# The square of the contact error
Source: `tp:square`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- Powers of `d = t^(-α)`. -/
theorem dpow {t : ℝ} (ht : 1 ≤ t) (α : ℝ) (n : ℕ) : (t ^ (-α)) ^ n = t ^ (-(α * n)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf

theorem dpow_div {t : ℝ} (ht : 1 ≤ t) (α a : ℝ) (n : ℕ) :
    t ^ a / (t ^ (-α)) ^ n = t ^ (a + α * n) := by
  have h0 : 0 < t := by linarith
  rw [dpow ht, Real.rpow_neg h0.le, div_inv_eq_mul, ← Real.rpow_add h0]

/-- Source: `tp:square`. -/
theorem contactSquare_proof :
    EventuallyThin fun L α C t =>
      let d := t ^ (-α)
      contactSqErr L (intAt L t) d ≤ ENNReal.ofReal (C * d^2) := by
  obtain ⟨κ, hκ, CC, hCC, hcyc⟩ := late_cycle
  obtain ⟨C1, hC1, hfix⟩ := square_fixed
  obtain ⟨C2, hC2, hcmp⟩ := freq_compare
  filter_upwards [late_basic, late_freq, hcyc] with L hb hf hcyc
  obtain ⟨hL, hb⟩ := hb
  obtain ⟨C3, hC3, hf⟩ := hf
  refine ⟨min (1/10000000) (κ/2), by positivity, fun α hα => ?_⟩
  have hα0 := hα.1
  have hα1 : α < 1/10000000 := hα.2.trans_le (min_le_left _ _)
  have hα2 : α < κ/2 := hα.2.trans_le (min_le_right _ _)
  have h4 : (0 : ℝ) < continuumC4 := by unfold continuumC4; positivity
  refine ⟨continuumC4 * CC + C1 + C2 * (2 + C3), by positivity, ?_⟩
  have e1 := exp_neg_rpow_le_rpow (p := 1/2000000) (a := 1/4) (by norm_num) (by norm_num) (8*α)
  have e2 := exp_neg_rpow_le_rpow (p := 1) (a := 1/4) one_pos (by norm_num) (15*α)
  filter_upwards [hb, hf, hcyc, e1, e2] with t hb hf hcyc e1 e2
  obtain ⟨ht, hsub, -, hβ, hG, hξ⟩ := hb
  obtain ⟨hf0, hf⟩ := hf
  have ht0 : 0 < t := by linarith
  have hξ0 : 0 < corrLength L (intAt L t) := (Real.exp_pos _).trans_le hξ
  rw [Real.rpow_one] at e2
  have hξi : (corrLength L (intAt L t))⁻¹ ≤ t ^ (-(15*α)) := by
    refine le_trans ?_ e2
    rw [show -(1/4) * t = -(t/4) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hξ
  have hd : t ^ (-α) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)⟩
  have mono : ∀ {a b : ℝ}, a ≤ b → t ^ a ≤ t ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le ht h
  have hd2 : (t ^ (-α))^2 = t ^ (-(2*α)) := by rw [dpow ht]; norm_num; ring_nf
  have h1 := hfix L hL (intAt L t) hβ hsub hξ0 hG _ hd (hξi.trans (mono (by linarith)))
  have hR : 1 ≤ t ^ (1/2000000 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have h2 := hcmp L hL (intAt L t) hsub hξ0 hG _ hd (t ^ (1/2000000 : ℝ))
    (C3 * t ^ (-(1/700) : ℝ)) hR (by positivity) hf0 (fun w hw => ⟨(hf w hw).1,
      (hf w hw).2.1.trans (mul_le_mul_of_nonneg_left (mono (by norm_num)) hC3.le)⟩)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  -- each error is at most a constant times `d²`
  have b1 : C1 * (corrLength L (intAt L t))⁻¹ / (t ^ (-α))^13 ≤ C1 * (t ^ (-α))^2 := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC1.le
    refine (div_le_div_of_nonneg_right hξi (by positivity)).trans ?_
    rw [dpow_div ht, hd2]
    exact mono (by push_cast; linarith)
  have b2 : C3 * t ^ (-(1/700) : ℝ) / (t ^ (-α))^6 ≤ C3 * (t ^ (-α))^2 := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC3.le
    rw [dpow_div ht, hd2]
    exact mono (by push_cast; linarith)
  have b3 : Real.exp (-((t ^ (-α))^2) * (t ^ (1/2000000 : ℝ))^2 / 4) / (t ^ (-α))^6 ≤
      (t ^ (-α))^2 := by
    have c1 : t ^ (1/2000000 : ℝ) ≤ (t ^ (-α))^2 * (t ^ (1/2000000 : ℝ))^2 := by
      rw [hd2, ← Real.rpow_natCast (t ^ (1/2000000 : ℝ)), ← Real.rpow_mul ht0.le,
        ← Real.rpow_add ht0]
      exact mono (by push_cast; linarith)
    have c2 : Real.exp (-((t ^ (-α))^2) * (t ^ (1/2000000 : ℝ))^2 / 4) ≤ t ^ (-(8*α)) :=
      (Real.exp_le_exp.2 (by linarith)).trans e1
    refine (div_le_div_of_nonneg_right c2 (by positivity)).trans ?_
    rw [dpow_div ht, hd2]
    exact mono (by push_cast; linarith)
  have b4 : normalizedCycleSum L (intAt L t) 2 (markVector [0,1]) - 1 ≤ CC * (t ^ (-α))^2 := by
    refine hcyc.trans (mul_le_mul_of_nonneg_left ?_ hCC.le)
    rw [hd2]; exact mono (by linarith)
  have b5 := mul_le_mul_of_nonneg_left b4 h4.le
  have b6 := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl ((t ^ (-α))^2)) b2) b3) hC2.le
  linarith

end Z6.TwoPoint.Contact
end
