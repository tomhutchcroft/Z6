module

public import Mathlib
public import Z6.Foundations.FlowVariables

/-!
# The scale step of the separated-path proof with the history parameter

The plain proof closes the trace term by `scale`, which measures everything in `λ` and uses the
lower bound `G ≥ c λ^0.287`. On the history window the weight is `j^(-γ)`, `λ ≤ C₀ j` and the
block gives `V ≥ c₀` directly, so the last steps are redone in `j`.
-/

public section

namespace Z6
namespace Auxiliary2702

theorem scale_h {x j γ Z X Y c D R C₀ : ℝ} (hx : 0 < x) (hj : 0 < j) (hj1 : j ≤ 1)
    (hxj : x ≤ C₀ * j) (hC₀ : 0 < C₀) (hg : 0 < γ)
    (hz : 0 < Z) (hy : 0 < Y) (hX : 0 < X) (hc : 0 < c) (hd : 0 < D) (hr : 0 < R)
    (he : x = continuumC4 * (Z^2 / (X * Y^6)))
    (hl : c ≤ Z / X^2) :
    let H := j ^ (-γ)
    4 * H^6 * ((H*Z*X * (D / Y^6)^2 * (R+200)^2 * R) / (X*x*Z^(-(2:ℤ)))) ≤
      4 * D^2 * (R+200)^2 * R / continuumC4^2 * C₀ / c * j ^ (2/5-22*γ) := by
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  intro H
  have hu : X*x*Z^(-(2:ℤ)) = continuumC4 / Y^6 := by rw [he,zpow_neg,zpow_ofNat]; field_simp
  rw [hu]
  have hp : 0 < H := Real.rpow_pos_of_pos hj _
  have hK : 0 < 4 * D^2 * (R+200)^2 * R / continuumC4^2 := by positivity
  have h7 : H^7 * j = j ^ (-γ * 7 + 1) := by
    rw [Real.rpow_add_one hj.ne', ← Real.rpow_mul_natCast hj.le]
    norm_num
  calc
    _ = 4 * D^2 * (R+200)^2 * R / continuumC4^2 * H^7 * x / (Z / X^2) := by rw [he]; field_simp
    _ ≤ 4 * D^2 * (R+200)^2 * R / continuumC4^2 * H^7 * x / c :=
      div_le_div_of_nonneg_left (by positivity) hc hl
    _ ≤ 4 * D^2 * (R+200)^2 * R / continuumC4^2 * H^7 * (C₀ * j) / c := by gcongr
    _ = 4 * D^2 * (R+200)^2 * R / continuumC4^2 * C₀ / c * (H^7 * j) := by ring
    _ = 4 * D^2 * (R+200)^2 * R / continuumC4^2 * C₀ / c * j ^ (-γ * 7 + 1) := by rw [h7]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by linarith)) (by positivity)

theorem unit_eq {X x Z Y : ℝ} (he : x = continuumC4 * (Z^2 / (X * Y^6)))
    (hX : 0 < X) (hZ : 0 < Z) (hY : 0 < Y) :
    X * x * Z ^ (-(2 : ℤ)) = continuumC4 / Y ^ 6 := by
  rw [he, zpow_neg, zpow_ofNat]; field_simp

theorem ratio_eq {D Y R : ℝ} (hY : 0 < Y) :
    D / Y ^ 6 * R / (continuumC4 / Y ^ 6) = D * R / continuumC4 := by
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  field_simp

end Auxiliary2702
end Z6
