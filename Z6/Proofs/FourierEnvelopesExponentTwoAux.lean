module

public import Mathlib

/-!
# Fourier envelopes at exponent two: real-analysis helpers

Pure inequalities between real powers used to pass from the envelopes with a free loss to the
displayed ones.
-/

public section

namespace Z6
namespace Auxiliary2977
namespace FourierEnvelopesExponentTwo

theorem aux25_one_le_rpow_neg {d x : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hx : 0 ≤ x) :
    1 ≤ d ^ (-x) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)

theorem aux25_conv_q {d R w e : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hR : 0 ≤ R) (hw0 : 0 ≤ w)
    (he0 : 0 < e) (he : e ≤ 1 / 100) (hw : w ≤ R * d ^ (-(9 / 40 : ℝ))) :
    d ^ (1 - e) ≤ (1 + R) ^ 4 * (1 + w) ^ (-4 + e) := by
  have hu0 : 0 < 1 + w := by linarith
  have h1 : 1 ≤ d ^ (-(9 / 40 : ℝ)) := aux25_one_le_rpow_neg hd hd1 (by norm_num)
  have hdp : 0 < d ^ (-(9 / 40 : ℝ)) := Real.rpow_pos_of_pos hd _
  have hu : 1 + w ≤ (1 + R) * d ^ (-(9 / 40 : ℝ)) := by nlinarith
  have hp : 0 < 4 - e := by linarith
  have hup : (1 + w) ^ (4 - e) ≤ (1 + R) ^ (4 - e) * d ^ (-(9 / 40 * (4 - e))) := by
    calc (1 + w) ^ (4 - e) ≤ ((1 + R) * d ^ (-(9 / 40 : ℝ))) ^ (4 - e) :=
          Real.rpow_le_rpow hu0.le hu hp.le
      _ = (1 + R) ^ (4 - e) * (d ^ (-(9 / 40 : ℝ))) ^ (4 - e) :=
          Real.mul_rpow (by linarith) hdp.le
      _ = _ := by rw [← Real.rpow_mul hd.le]; ring_nf
  have hdd : d ^ (1 - e) * d ^ (-(9 / 40 * (4 - e))) ≤ 1 := by
    rw [← Real.rpow_add hd]
    exact Real.rpow_le_one hd.le hd1 (by nlinarith)
  have hR4 : (1 + R) ^ (4 - e) ≤ (1 + R) ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hR4' : (1 + R) ^ (4 : ℝ) = (1 + R) ^ 4 := by norm_cast
  have hneg : (1 + w) ^ (-4 + e) = ((1 + w) ^ (4 - e))⁻¹ := by
    rw [← Real.rpow_neg hu0.le]; ring_nf
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
  calc d ^ (1 - e) * (1 + w) ^ (4 - e)
      ≤ d ^ (1 - e) * ((1 + R) ^ (4 - e) * d ^ (-(9 / 40 * (4 - e)))) := by gcongr
    _ = (1 + R) ^ (4 - e) * (d ^ (1 - e) * d ^ (-(9 / 40 * (4 - e)))) := by ring
    _ ≤ (1 + R) ^ (4 - e) * 1 := by gcongr
    _ ≤ (1 + R) ^ 4 := by rw [mul_one, ← hR4']; exact hR4

theorem aux25_conv_phi_small {d R w e : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hR : 0 ≤ R) (hw0 : 0 ≤ w)
    (he0 : 0 < e) (he : e ≤ 1 / 100) (hw : w ≤ R * d ^ (-(9 / 40 : ℝ))) :
    d ^ 2 ≤ (1 + R) ^ 2 * (1 + w) ^ (-2 + e) := by
  have hu0 : 0 < 1 + w := by linarith
  have h1 : 1 ≤ d ^ (-(9 / 40 : ℝ)) := aux25_one_le_rpow_neg hd hd1 (by norm_num)
  have hdp : 0 < d ^ (-(9 / 40 : ℝ)) := Real.rpow_pos_of_pos hd _
  have hu : 1 + w ≤ (1 + R) * d ^ (-(9 / 40 : ℝ)) := by nlinarith
  have hp : 0 < 2 - e := by linarith
  have hup : (1 + w) ^ (2 - e) ≤ (1 + R) ^ (2 - e) * d ^ (-(9 / 40 * (2 - e))) := by
    calc (1 + w) ^ (2 - e) ≤ ((1 + R) * d ^ (-(9 / 40 : ℝ))) ^ (2 - e) :=
          Real.rpow_le_rpow hu0.le hu hp.le
      _ = (1 + R) ^ (2 - e) * (d ^ (-(9 / 40 : ℝ))) ^ (2 - e) :=
          Real.mul_rpow (by linarith) hdp.le
      _ = _ := by rw [← Real.rpow_mul hd.le]; ring_nf
  have hd2 : d ^ 2 = d ^ (2 : ℝ) := by norm_cast
  have hdd : d ^ (2 : ℝ) * d ^ (-(9 / 40 * (2 - e))) ≤ 1 := by
    rw [← Real.rpow_add hd]
    exact Real.rpow_le_one hd.le hd1 (by nlinarith)
  have hR4 : (1 + R) ^ (2 - e) ≤ (1 + R) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hR4' : (1 + R) ^ (2 : ℝ) = (1 + R) ^ 2 := by norm_cast
  have hneg : (1 + w) ^ (-2 + e) = ((1 + w) ^ (2 - e))⁻¹ := by
    rw [← Real.rpow_neg hu0.le]; ring_nf
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _), hd2]
  calc d ^ (2 : ℝ) * (1 + w) ^ (2 - e)
      ≤ d ^ (2 : ℝ) * ((1 + R) ^ (2 - e) * d ^ (-(9 / 40 * (2 - e)))) := by gcongr
    _ = (1 + R) ^ (2 - e) * (d ^ (2 : ℝ) * d ^ (-(9 / 40 * (2 - e)))) := by ring
    _ ≤ (1 + R) ^ (2 - e) * 1 := by gcongr
    _ ≤ (1 + R) ^ 2 := by rw [mul_one, ← hR4']; exact hR4

theorem aux25_conv_phi_min {d R w e : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hR : 0 ≤ R) (hw0 : 0 ≤ w)
    (he0 : 0 < e) (he : e ≤ 1 / 100) (hw : w ≤ R * d ^ (-(9 / 40 : ℝ))) :
    (1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + e) ≤ (1 + R) ^ 2 * (1 + w) ^ (-2 + e) := by
  have hu0 : 0 < 1 + w := by linarith
  have hm0 : 0 ≤ d ^ (-(1 / 4) : ℝ) := (Real.rpow_pos_of_pos hd _).le
  have hone : 1 ≤ (1 + R) ^ 2 := by nlinarith
  have hpos : 0 ≤ (1 + w) ^ (-2 + e) := (Real.rpow_pos_of_pos hu0 _).le
  rcases le_total w (d ^ (-(1 / 4) : ℝ)) with h | h
  · rw [min_eq_left h]
    exact le_mul_of_one_le_left hpos hone
  · rw [min_eq_right h]
    have h9 : d ^ (-(9 / 40) : ℝ) ≤ d ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
    have hwm : w ≤ R * d ^ (-(1 / 4) : ℝ) := hw.trans (by gcongr)
    have hlow : (1 + w) / (1 + R) ≤ 1 + d ^ (-(1 / 4) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hq : -2 + e ≤ 0 := by linarith
    have h1 : (1 + d ^ (-(1 / 4) : ℝ)) ^ (-2 + e) ≤ ((1 + w) / (1 + R)) ^ (-2 + e) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow hq
    have h2 : ((1 + w) / (1 + R)) ^ (-2 + e) = (1 + w) ^ (-2 + e) * (1 + R) ^ (2 - e) := by
      rw [Real.div_rpow hu0.le (by linarith), div_eq_mul_inv, ← Real.rpow_neg (by linarith)]
      ring_nf
    have hR4 : (1 + R) ^ (2 - e) ≤ (1 + R) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hR4' : (1 + R) ^ (2 : ℝ) = (1 + R) ^ 2 := by norm_cast
    calc _ ≤ _ := h1
      _ = (1 + w) ^ (-2 + e) * (1 + R) ^ (2 - e) := h2
      _ ≤ (1 + w) ^ (-2 + e) * (1 + R) ^ 2 := by rw [← hR4']; gcongr
      _ = _ := by ring

theorem aux25_small_pow {C a d p : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p) (hd0 : 0 ≤ d)
    (hd : d ≤ (a / (C + 1)) ^ (1 / p)) : C * d ^ p ≤ a := by
  have hx : 0 ≤ a / (C + 1) := by positivity
  have h1 : d ^ p ≤ ((a / (C + 1)) ^ (1 / p)) ^ p := Real.rpow_le_rpow hd0 hd hp.le
  rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one] at h1
  calc C * d ^ p ≤ C * (a / (C + 1)) := by gcongr
    _ = (C / (C + 1)) * a := by ring
    _ ≤ 1 * a := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = a := one_mul a

theorem aux25_envelopes_real {C₁ C R d w ς e q φ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hR : 0 ≤ R)
    (hw0 : 0 ≤ w) (he0 : 0 < e) (heς : e ≤ ς) (he1 : e ≤ 1 / 100) (hC₁ : 0 ≤ C₁)
    (hC : C₁ * (2 + (1 + R) ^ 4 + 2 * (1 + R) ^ 2) ≤ C)
    (hq : q ≤ C₁ * ((1 + w) ^ (-4 + e) + d ^ (1 - e)))
    (hφ : φ ≤ C₁ * ((1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + e) + d ^ 2)) :
    (q ≤ C * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς))) ∧
    (φ ≤ C * ((1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + d ^ 2)) ∧
    (w ≤ R * d ^ (-(9 / 40 : ℝ)) → q ≤ C * (1 + w) ^ (-4 + ς) ∧ φ ≤ C * (1 + w) ^ (-2 + ς)) := by
  have hu1 : (1 : ℝ) ≤ 1 + w := by linarith
  have hm0 : 0 ≤ min w (d ^ (-(1 / 4) : ℝ)) := le_min hw0 (Real.rpow_nonneg hd.le _)
  have hv1 : (1 : ℝ) ≤ 1 + min w (d ^ (-(1 / 4) : ℝ)) := by linarith
  have hR1 : (1 : ℝ) ≤ (1 + R) ^ 4 := one_le_pow₀ (by linarith)
  have hR2 : (1 : ℝ) ≤ (1 + R) ^ 2 := one_le_pow₀ (by linarith)
  have hCC : C₁ ≤ C := by nlinarith
  have hC0 : 0 ≤ C := hC₁.trans hCC
  have a1 : (1 + w) ^ (-4 + e) ≤ (1 + w) ^ (-4 + ς) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have a2 : d ^ (1 - e) ≤ d ^ (1 - ς) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have a3 : (1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + e) ≤
      (1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
  have p1 : 0 ≤ (1 + w) ^ (-4 + ς) := (Real.rpow_pos_of_pos (by linarith) _).le
  have p2 : 0 ≤ d ^ (1 - ς) := (Real.rpow_pos_of_pos hd _).le
  have p3 : 0 ≤ (1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) :=
    (Real.rpow_pos_of_pos (by linarith) _).le
  have p4 : 0 ≤ d ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc q ≤ C₁ * ((1 + w) ^ (-4 + e) + d ^ (1 - e)) := hq
      _ ≤ C₁ * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς)) := by gcongr
      _ ≤ C * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς)) := by gcongr
  · calc φ ≤ C₁ * ((1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + e) + d ^ 2) := hφ
      _ ≤ C₁ * ((1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + d ^ 2) := by gcongr
      _ ≤ C * ((1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + d ^ 2) := by gcongr
  · intro hw
    have c1 := aux25_conv_q hd hd1 hR hw0 he0 he1 hw
    have c2 := aux25_conv_phi_small hd hd1 hR hw0 he0 he1 hw
    have c3 := aux25_conv_phi_min hd hd1 hR hw0 he0 he1 hw
    have q1 : 0 ≤ (1 + w) ^ (-4 + e) := (Real.rpow_pos_of_pos (by linarith) _).le
    have f1 : (1 + w) ^ (-4 + e) ≤ (1 + w) ^ (-4 + ς) := a1
    have f2 : (1 + w) ^ (-2 + e) ≤ (1 + w) ^ (-2 + ς) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have q2 : 0 ≤ (1 + w) ^ (-2 + ς) := (Real.rpow_pos_of_pos (by linarith) _).le
    constructor
    · calc q ≤ C₁ * ((1 + w) ^ (-4 + e) + d ^ (1 - e)) := hq
        _ ≤ C₁ * ((1 + w) ^ (-4 + ς) + (1 + R) ^ 4 * (1 + w) ^ (-4 + ς)) :=
            mul_le_mul_of_nonneg_left (add_le_add f1
              (c1.trans (mul_le_mul_of_nonneg_left f1 (by positivity)))) hC₁
        _ = (C₁ * (1 + (1 + R) ^ 4)) * (1 + w) ^ (-4 + ς) := by ring
        _ ≤ C * (1 + w) ^ (-4 + ς) := by
            gcongr
            nlinarith
    · calc φ ≤ C₁ * ((1 + min w (d ^ (-(1 / 4) : ℝ))) ^ (-2 + e) + d ^ 2) := hφ
        _ ≤ C₁ * ((1 + R) ^ 2 * (1 + w) ^ (-2 + e) + (1 + R) ^ 2 * (1 + w) ^ (-2 + e)) := by
            gcongr
        _ ≤ C₁ * ((1 + R) ^ 2 * (1 + w) ^ (-2 + ς) + (1 + R) ^ 2 * (1 + w) ^ (-2 + ς)) := by
            gcongr
        _ = (C₁ * (2 * (1 + R) ^ 2)) * (1 + w) ^ (-2 + ς) := by ring
        _ ≤ C * (1 + w) ^ (-2 + ς) := by
            gcongr
            nlinarith

end FourierEnvelopesExponentTwo
end Auxiliary2977
end Z6

end
