module

public import Mathlib
public import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux4

public section

namespace Z6
namespace Auxiliary383

/-- The frequency times the scale at `y` against the scale at `β`. -/
theorem scale_core {Cw d H h xiy xib tf ξy ξb R : ℝ} (hCw : 0 < Cw) (hd : 0 < d)
    (hdw : d ≤ (1 / (2 * Cw)) ^ 2) (hHdef : H = Real.log (1 / d)) (hH2 : H / 2 ≤ h)
    (hxib : 0 < xib) (hxi' : |xiy / (xib * Real.exp (-h)) - 1| ≤ Cw * d * H)
    (hy : ξy ^ 2 = xiy) (hb : ξb ^ 2 = xib) (htf : 0 ≤ tf) (hξb0 : 0 ≤ ξb)
    (hRq : tf * ξb ≤ R) : (tf * ξy) ^ 2 ≤ 2 * R ^ 2 * Real.sqrt d := by
  have hsd : Real.sqrt d ≤ 1 / (2 * Cw) := by
    calc Real.sqrt d ≤ Real.sqrt ((1 / (2 * Cw)) ^ 2) := Real.sqrt_le_sqrt hdw
      _ = 1 / (2 * Cw) := Real.sqrt_sq (by positivity)
  have hε : Cw * d * H ≤ 1 := by
    have h1 := mul_log_le hd
    have : Cw * d * H = Cw * (d * Real.log (1 / d)) := by rw [hHdef]; ring
    rw [this]
    have h2 : Cw * (d * Real.log (1 / d)) ≤ Cw * (2 * Real.sqrt d) :=
      mul_le_mul_of_nonneg_left h1 hCw.le
    have h3 : Cw * (2 * Real.sqrt d) ≤ Cw * (2 * (1 / (2 * Cw))) := by gcongr
    have h4 : Cw * (2 * (1 / (2 * Cw))) = 1 := by field_simp
    linarith
  have hexp : Real.exp (-(H / 2)) = Real.sqrt d := by
    have e1 : -(H / 2) = Real.log (Real.sqrt d) := by
      rw [Real.log_sqrt hd.le, hHdef, one_div, Real.log_inv]; ring
    rw [e1, Real.exp_log (Real.sqrt_pos.2 hd)]
  have hxiy : xiy ≤ 2 * xib * Real.sqrt d := by
    have hr := (abs_le.1 hxi').2
    have hepos : 0 < Real.exp (-h) := Real.exp_pos _
    have hr2 : xiy / (xib * Real.exp (-h)) ≤ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at hr2
    have : Real.exp (-h) ≤ Real.sqrt d := by
      rw [← hexp]; exact Real.exp_le_exp.2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hxib.le]
  have e : (tf * ξb) ^ 2 = tf ^ 2 * xib := by rw [mul_pow, hb]
  have h1 : (tf * ξy) ^ 2 ≤ tf ^ 2 * (2 * xib * Real.sqrt d) := by
    rw [mul_pow, hy]
    exact mul_le_mul_of_nonneg_left hxiy (by positivity)
  have h2 : (tf * ξb) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (mul_nonneg htf hξb0) hRq 2
  have h3 := Real.sqrt_nonneg d
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

/-- The final assembly. -/
theorem final_core {q R d cT p w u : ℝ} (hcT : 0 < cT) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdρ : d ≤ (min (1 / 4) (1 / (4 * cT)) / 3) ^ 4) (hR0 : 0 ≤ R)
    (hR : R ≤ 4 * d ^ (-(1 / 128 : ℝ))) (hqR : q ^ 2 ≤ 2 * R ^ 2 * Real.sqrt d)
    (hp : |p - 1 + q ^ 2 / 12| ≤ cT * (q ^ 2 / 12) ^ 2)
    (hw : |w - 1 + (2 + u) * (q ^ 2 / 12)| ≤ cT * (q ^ 2 / 12) ^ 2) (hu2 : |u| ≤ 2 * d) :
    |p⁻¹ - 1 - q ^ 2 / 12| ≤ max (12 * cT + 8) 2 * (q ^ 2 / 12) ^ 2 ∧
    |w / p ^ 2 - 1| ≤ max (12 * cT + 8) 2 * (d * (q ^ 2 / 12) + (q ^ 2 / 12) ^ 2) ∧
    |p - 1 + q ^ 2 / 12| ≤ max (12 * cT + 8) 2 * (q ^ 2 / 12) ^ 2 ∧
    |w - 1 + (2 + u) * (q ^ 2 / 12)| ≤ max (12 * cT + 8) 2 * (q ^ 2 / 12) ^ 2 ∧
    q ≤ max (12 * cT + 8) 2 * R * d ^ (1 / 4 : ℝ) := by
  set ρ₀ := min (1 / 4) (1 / (4 * cT)) with hρ₀def
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (by positivity)
  have hρle := rho_le hd hd1 hR0 hR hqR
  have hd14 : d ^ (1 / 4 : ℝ) ≤ ρ₀ / 3 := by
    have := Real.rpow_le_rpow hd.le hdρ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine this.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hρρ : q ^ 2 / 12 ≤ ρ₀ := by linarith
  have hρ0 : 0 ≤ q ^ 2 / 12 := by positivity
  have hρ14 : q ^ 2 / 12 ≤ 1 / 4 := hρρ.trans (min_le_left _ _)
  have hcρ : cT * (q ^ 2 / 12) ≤ 1 / 4 := by
    have : q ^ 2 / 12 ≤ 1 / (4 * cT) := hρρ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨k1, k2⟩ := arith_core hcT.le hρ0 hρ14 hcρ hd.le hp hw hu2
  have hCge : 12 * cT + 8 ≤ max (12 * cT + 8) 2 := le_max_left _ _
  have hc2 : cT ≤ max (12 * cT + 8) 2 := le_trans (by linarith) hCge
  have hsq : 0 ≤ (q ^ 2 / 12) ^ 2 := by positivity
  refine ⟨k1.trans (mul_le_mul_of_nonneg_right hCge hsq),
    k2.trans (mul_le_mul_of_nonneg_right hCge (by positivity)),
    hp.trans (mul_le_mul_of_nonneg_right hc2 hsq),
    hw.trans (mul_le_mul_of_nonneg_right hc2 hsq), ?_⟩
  have h := q_le hR0 hd hqR
  have h5 : 0 ≤ R * d ^ (1 / 4 : ℝ) := mul_nonneg hR0 (Real.rpow_nonneg hd.le _)
  calc q ≤ 2 * R * d ^ (1 / 4 : ℝ) := h
    _ ≤ max (12 * cT + 8) 2 * R * d ^ (1 / 4 : ℝ) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) h5

end Auxiliary383
end Z6

end
