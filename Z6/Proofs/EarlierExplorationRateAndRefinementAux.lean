module

public import Mathlib

/-!
# Real-variable lemmas for the earlier exploration rate assembly

Elementary estimates on powers of the stopped scale `λ ∈ (0, 1]` used to absorb the logarithmic
and polynomial losses of the test-class route.
-/

public section

namespace Z6
namespace Auxiliary1930

theorem log_pow_le (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 0 < x → x ≤ 1 → (Real.log (1 / x)) ^ c ≤ K * x ^ (-ρ) := by
  have hε : 0 < ρ / c := by positivity
  refine ⟨((ρ / c) ^ c)⁻¹, by positivity, fun x hx hx1 => ?_⟩
  have h1 : Real.log (1 / x) ≤ (1 / x) ^ (ρ / c) / (ρ / c) :=
    Real.log_le_rpow_div (by positivity) hε
  have h0 : 0 ≤ Real.log (1 / x) :=
    Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
  calc Real.log (1 / x) ^ c ≤ ((1 / x) ^ (ρ / c) / (ρ / c)) ^ c :=
        Real.rpow_le_rpow h0 h1 hc.le
    _ = ((ρ / c) ^ c)⁻¹ * x ^ (-ρ) := by
      rw [Real.div_rpow (by positivity) hε.le, ← Real.rpow_mul (by positivity),
        div_mul_cancel₀ _ hc.ne', Real.rpow_neg hx.le, one_div, Real.inv_rpow hx.le]
      ring

theorem core_real (Cm ρ η D W e θ c Cg Cρ : ℝ) (hCm : 0 < Cm) (hρ : 0 < ρ) (hρη : 3 * ρ ≤ η)
    (hc : 0 < c) (hCg : 0 ≤ Cg) (hCρ : 0 ≤ Cρ) (he : 2 * D + θ + W + ρ ≤ e) :
    ∃ C' > (0 : ℝ), ∀ a ξ χ χy G Q S S₀ Mg : ℝ, 0 < a → a ≤ 1 → 0 < ξ → 0 < χ →
      c * a ^ θ ≤ G → a ^ W * χ ≤ χy → 0 ≤ Q → 0 ≤ S₀ → S₀ ≤ S →
      Mg = Cm * Real.log (1 / a) ^ Cm * Q * χ ^ 2 / ξ ^ 6 * S₀ →
      ξ ^ 6 / χ ^ 3 * (Cg * G * χy * Mg * a ^ (-2 * ρ) + Cρ * (a ^ (-D)) ^ 2 * χ * Mg * a ^ e) ≤
        C' * a ^ (-η) * G * (χy / χ) * Q * S := by
  obtain ⟨K, hK, hKb⟩ := log_pow_le Cm ρ hCm hρ
  refine ⟨Cm * K * (Cg + Cρ / c) + 1, by positivity, ?_⟩
  intro a ξ χ χy G Q S S₀ Mg ha ha1 hξ hχ hG hχy hQ hS₀ hS hMg
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hratio : a ^ W ≤ χy / χ := by
    rw [le_div_iff₀ hχ]; exact hχy
  set Y := G * (χy / χ) with hY
  have hYpos : 0 < Y := by
    have : 0 < χy / χ := lt_of_lt_of_le (by positivity) hratio
    positivity
  have hYlow : c * a ^ (θ + W) ≤ Y := by
    rw [Real.rpow_add ha, ← mul_assoc, hY]
    exact mul_le_mul hG hratio (by positivity) hGpos.le
  have hDsq : (a ^ (-D)) ^ 2 = a ^ (-2 * D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
  have hlhs : ξ ^ 6 / χ ^ 3 * (Cg * G * χy * Mg * a ^ (-2 * ρ) +
      Cρ * (a ^ (-D)) ^ 2 * χ * Mg * a ^ e) =
      Cm * Real.log (1 / a) ^ Cm * Q * S₀ * (Cg * Y * a ^ (-2 * ρ) + Cρ * a ^ (-2 * D + e)) := by
    rw [hMg, hDsq, Real.rpow_add ha, hY]
    field_simp
  rw [hlhs]
  have hℓ := hKb a ha ha1
  have hpos1 : 0 ≤ Real.log (1 / a) ^ Cm := Real.rpow_nonneg
    (Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)) _
  have hS0 : 0 ≤ S := hS₀.trans hS
  have e1 : a ^ (-ρ) * a ^ (-2 * ρ) ≤ a ^ (-η) := by
    rw [← Real.rpow_add ha]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
  have e2 : a ^ (-ρ) * a ^ (-2 * D + e) ≤ a ^ (-η) * a ^ (θ + W) := by
    rw [← Real.rpow_add ha, ← Real.rpow_add ha]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
  have hη1 : 1 ≤ a ^ (-η) := by
    have : 0 ≤ η := by linarith
    rw [Real.rpow_neg ha.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos ha _)).2 (Real.rpow_le_one ha.le ha1 this)
  have hinner : a ^ (-ρ) * (Cg * Y * a ^ (-2 * ρ) + Cρ * a ^ (-2 * D + e)) ≤
      (Cg + Cρ / c) * a ^ (-η) * Y := by
    have h1 : a ^ (-ρ) * (Cg * Y * a ^ (-2 * ρ)) ≤ Cg * Y * a ^ (-η) := by
      calc a ^ (-ρ) * (Cg * Y * a ^ (-2 * ρ)) = Cg * Y * (a ^ (-ρ) * a ^ (-2 * ρ)) := by ring
        _ ≤ Cg * Y * a ^ (-η) := mul_le_mul_of_nonneg_left e1 (by positivity)
    have h2 : a ^ (-ρ) * (Cρ * a ^ (-2 * D + e)) ≤ Cρ / c * a ^ (-η) * Y := by
      calc a ^ (-ρ) * (Cρ * a ^ (-2 * D + e)) = Cρ * (a ^ (-ρ) * a ^ (-2 * D + e)) := by ring
        _ ≤ Cρ * (a ^ (-η) * a ^ (θ + W)) := mul_le_mul_of_nonneg_left e2 hCρ
        _ = Cρ / c * a ^ (-η) * (c * a ^ (θ + W)) := by field_simp
        _ ≤ Cρ / c * a ^ (-η) * Y := mul_le_mul_of_nonneg_left hYlow (by positivity)
    calc a ^ (-ρ) * (Cg * Y * a ^ (-2 * ρ) + Cρ * a ^ (-2 * D + e))
        = a ^ (-ρ) * (Cg * Y * a ^ (-2 * ρ)) + a ^ (-ρ) * (Cρ * a ^ (-2 * D + e)) := by ring
      _ ≤ Cg * Y * a ^ (-η) + Cρ / c * a ^ (-η) * Y := add_le_add h1 h2
      _ = (Cg + Cρ / c) * a ^ (-η) * Y := by ring
  have hbase : 0 ≤ Cg * Y * a ^ (-2 * ρ) + Cρ * a ^ (-2 * D + e) := by positivity
  calc Cm * Real.log (1 / a) ^ Cm * Q * S₀ * (Cg * Y * a ^ (-2 * ρ) + Cρ * a ^ (-2 * D + e))
      ≤ Cm * (K * a ^ (-ρ)) * Q * S * (Cg * Y * a ^ (-2 * ρ) + Cρ * a ^ (-2 * D + e)) := by
        gcongr
    _ = Cm * K * Q * S * (a ^ (-ρ) * (Cg * Y * a ^ (-2 * ρ) + Cρ * a ^ (-2 * D + e))) := by ring
    _ ≤ Cm * K * Q * S * ((Cg + Cρ / c) * a ^ (-η) * Y) := by
        gcongr
    _ = Cm * K * (Cg + Cρ / c) * a ^ (-η) * Y * Q * S := by ring
    _ ≤ (Cm * K * (Cg + Cρ / c) + 1) * a ^ (-η) * Y * Q * S := by
        have : 0 ≤ a ^ (-η) * Y * Q * S := by positivity
        nlinarith
    _ = (Cm * K * (Cg + Cρ / c) + 1) * a ^ (-η) * G * (χy / χ) * Q * S := by rw [hY]; ring

end Auxiliary1930
end Z6
