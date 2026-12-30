module

public import Mathlib

/-!
# Real-variable estimates for the mixed return baselines

Interpolation of two row bounds and the closing exponent arithmetic of the baseline inequalities.
-/

public section

open scoped ENNReal NNReal

namespace Z6

namespace Auxiliary2478

/-- The smaller of two positive numbers is at most their weighted geometric mean. -/
theorem min_le_geo {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    min A B ≤ A ^ θ * B ^ (1 - θ) := by
  have h1 : 0 < 1 - θ := by linarith
  rcases le_total A B with h | h
  · rw [min_eq_left h]
    calc A = A ^ θ * A ^ (1 - θ) := by
          rw [← Real.rpow_add hA]; simp
      _ ≤ A ^ θ * B ^ (1 - θ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA.le h h1.le) (by positivity)
  · rw [min_eq_right h]
    calc B = B ^ θ * B ^ (1 - θ) := by
          rw [← Real.rpow_add hB]; simp
      _ ≤ A ^ θ * B ^ (1 - θ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB.le h hθ0.le) (by positivity)

/-- Interpolation of the first and third row bounds. -/
theorem interp_mid {ℓ h V G u a : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h) (hV : 0 < V) (hG : 0 < G)
    (hu : 0 < u) (ha : 0 < a) {X : ℝ≥0∞}
    (h1 : X ≤ ENNReal.ofReal (ℓ * h * V ^ ((1 + a) / 2) * u ^ (-a)))
    (h3 : X ≤ ENNReal.ofReal (ℓ * G * u)) :
    X ≤ ENNReal.ofReal (ℓ * (h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * Real.sqrt V)) := by
  have h1a : 0 < 1 + a := by linarith
  set θ : ℝ := 1 / (1 + a) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one h1a]; linarith
  have hθ' : 1 - θ = a / (1 + a) := by
    rw [hθ]; field_simp; ring
  set A : ℝ := ℓ * h * V ^ ((1 + a) / 2) * u ^ (-a) with hA
  set B : ℝ := ℓ * G * u with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hX : X ≤ ENNReal.ofReal (A ^ θ * B ^ (1 - θ)) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (min_le_geo hA0 hB0 hθ0 hθ1))
    rcases le_total A B with h | h
    · rw [min_eq_left h]; exact h1
    · rw [min_eq_right h]; exact h3
  refine hX.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have e1 : A ^ θ = ℓ ^ θ * h ^ θ * V ^ (1 / 2 : ℝ) * u ^ (-(a * θ)) := by
    rw [hA, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hV.le, ← Real.rpow_mul hu.le]
    congr 3
    · rw [hθ]; field_simp
    · ring
  have e2 : B ^ (1 - θ) = ℓ ^ (1 - θ) * G ^ (1 - θ) * u ^ (1 - θ) := by
    rw [hB, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have e3 : u ^ (-(a * θ)) * u ^ (1 - θ) = 1 := by
    rw [← Real.rpow_add hu]
    have : -(a * θ) + (1 - θ) = 0 := by
      rw [hθ]; field_simp; ring
    rw [this]; simp
  have e4 : ℓ ^ θ * ℓ ^ (1 - θ) = ℓ := by
    rw [← Real.rpow_add hℓ]; simp
  rw [e1, e2, Real.sqrt_eq_rpow, hθ', ← hθ']
  calc ℓ ^ θ * h ^ θ * V ^ (1 / 2 : ℝ) * u ^ (-(a * θ)) *
        (ℓ ^ (1 - θ) * G ^ (1 - θ) * u ^ (1 - θ))
      = (ℓ ^ θ * ℓ ^ (1 - θ)) * (h ^ θ * G ^ (1 - θ) * V ^ (1 / 2 : ℝ)) *
        (u ^ (-(a * θ)) * u ^ (1 - θ)) := by ring
    _ = ℓ * (h ^ θ * G ^ (1 - θ) * V ^ (1 / 2 : ℝ)) := by rw [e3, e4]; ring

/-- The first row bound suffices for `u > 1/2`. -/
theorem interp_high {ℓ h V u a : ℝ} (hℓ : 0 < ℓ) (hu : 1 / 2 < u) (ha : 0 < a) (ha1 : a ≤ 1)
    {X : ℝ≥0∞}
    (h1 : X ≤ ENNReal.ofReal (ℓ * h * V ^ ((1 + a) / 2) * u ^ (-a))) (hh : 0 < h) (hV : 0 < V) :
    X ≤ ENNReal.ofReal (2 * ℓ * (h * V ^ ((1 + a) / 2))) := by
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hu0 : 0 < u := by linarith
  have hua : u ^ (-a) ≤ 2 := by
    have h2 : u ^ (-a) ≤ (1 / 2 : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hu.le (by linarith)
    refine h2.trans ?_
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
      _ = 2 := by simp
  have hpos : 0 < ℓ * (h * V ^ ((1 + a) / 2)) := by positivity
  calc ℓ * h * V ^ ((1 + a) / 2) * u ^ (-a) = ℓ * (h * V ^ ((1 + a) / 2)) * u ^ (-a) := by ring
    _ ≤ ℓ * (h * V ^ ((1 + a) / 2)) * 2 := mul_le_mul_of_nonneg_left hua hpos.le
    _ = 2 * ℓ * (h * V ^ ((1 + a) / 2)) := by ring

/-- Common power bound: `G ≥ d^(11/40)` turns a negative power of `G` into a power of `d`. -/
theorem G_neg_pow_le {d G q : ℝ} (hd : 0 < d) (hG : d ^ (11 / 40 : ℝ) ≤ G) (hq : 0 ≤ q) :
    G ^ (-q) ≤ d ^ (-(11 / 40 * q)) := by
  have h0 : 0 < d ^ (11 / 40 : ℝ) := Real.rpow_pos_of_pos hd _
  calc G ^ (-q) ≤ (d ^ (11 / 40 : ℝ)) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos h0 hG (by linarith)
    _ = d ^ (-(11 / 40 * q)) := by
        rw [← Real.rpow_mul hd.le]; congr 1; ring

/-- Closing arithmetic for the interpolated baseline. -/
theorem third_base {d G V h a s : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hG : d ^ (11 / 40 : ℝ) ≤ G)
    (hV : G ^ 2 ≤ 4 * V) (ha : 0 < a) (hh : 0 < h) (hhs : h ≤ d ^ s)
    (hexp : (207 / 200 : ℝ) ≤ 2 + s / (1 + a) - 11 / 40 * (4 - a / (1 + a))) :
    d ^ 2 / (G * V ^ 2) * (h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * Real.sqrt V) ≤
      8 * d ^ (207 / 200 : ℝ) := by
  have hG0 : 0 < G := lt_of_lt_of_le (Real.rpow_pos_of_pos hd _) hG
  have hV0 : 0 < V := by nlinarith [sq_pos_of_pos hG0]
  have hw0 : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV0
  have hwV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0.le
  set w := Real.sqrt V with hw
  have hGw : G ≤ 2 * w := by nlinarith
  have h1a : 0 < 1 + a := by linarith
  set θ : ℝ := 1 / (1 + a) with hθ
  have hθ0 : 0 < θ := by positivity
  set t : ℝ := a / (1 + a) with ht
  have ht1 : t < 1 := by rw [ht, div_lt_one h1a]; linarith
  have ht0 : 0 < t := by positivity
  have hq : 0 ≤ 4 - t := by linarith
  have h3 : G ^ 3 ≤ 8 * w ^ 3 := by
    have := pow_le_pow_left₀ hG0.le hGw 3
    nlinarith [this]
  have hPpos : 0 < d ^ 2 * h ^ θ * G ^ (-(4 - t)) := by positivity
  have step1 : d ^ 2 / (G * V ^ 2) * (h ^ θ * G ^ t * w) ≤
      8 * (d ^ 2 * h ^ θ * G ^ (-(4 - t))) := by
    have e : d ^ 2 / (G * V ^ 2) * (h ^ θ * G ^ t * w) =
        d ^ 2 * h ^ θ * G ^ t / (G * w ^ 3) := by
      rw [← hwV]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have hGt : G ^ t = G ^ (-(4 - t)) * G ^ 4 := by
      rw [show (G ^ 4 : ℝ) = G ^ (4 : ℝ) by norm_cast, ← Real.rpow_add hG0]; congr 1; ring
    rw [hGt]
    have : G ^ 4 ≤ G * (8 * w ^ 3) := by nlinarith [h3, hG0]
    calc d ^ 2 * h ^ θ * (G ^ (-(4 - t)) * G ^ 4)
        = (d ^ 2 * h ^ θ * G ^ (-(4 - t))) * G ^ 4 := by ring
      _ ≤ (d ^ 2 * h ^ θ * G ^ (-(4 - t))) * (G * (8 * w ^ 3)) :=
          mul_le_mul_of_nonneg_left this hPpos.le
      _ = 8 * (d ^ 2 * h ^ θ * G ^ (-(4 - t))) * (G * w ^ 3) := by ring
  refine step1.trans ?_
  have hhθ : h ^ θ ≤ d ^ (s * θ) := by
    calc h ^ θ ≤ (d ^ s) ^ θ := Real.rpow_le_rpow hh.le hhs hθ0.le
      _ = d ^ (s * θ) := by rw [← Real.rpow_mul hd.le]
  have hGd := G_neg_pow_le hd hG hq
  have hd2 : d ^ 2 = d ^ (2 : ℝ) := by norm_cast
  have hfin : d ^ 2 * h ^ θ * G ^ (-(4 - t)) ≤ d ^ (207 / 200 : ℝ) := by
    calc d ^ 2 * h ^ θ * G ^ (-(4 - t))
        ≤ d ^ (2 : ℝ) * d ^ (s * θ) * d ^ (-(11 / 40 * (4 - t))) := by
          rw [hd2]; gcongr
      _ = d ^ (2 + s * θ + -(11 / 40 * (4 - t))) := by
          rw [← Real.rpow_add hd, ← Real.rpow_add hd]
      _ ≤ d ^ (207 / 200 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_ge hd hd1 ?_
          have : s * θ = s / (1 + a) := by rw [hθ]; ring
          rw [this]; linarith
  linarith

/-- Closing arithmetic for the terminal bound. -/
theorem third_terminal {d G V h a s : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hG : d ^ (11 / 40 : ℝ) ≤ G)
    (hV : G ^ 2 ≤ 4 * V) (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (hhs : h ≤ d ^ s)
    (hexp : (207 / 200 : ℝ) ≤ 2 + s - 11 / 40 * (4 - a)) :
    d ^ 2 / (G * V ^ 2) * (h * V ^ ((1 + a) / 2)) ≤ 8 * d ^ (207 / 200 : ℝ) := by
  have hG0 : 0 < G := lt_of_lt_of_le (Real.rpow_pos_of_pos hd _) hG
  have hV0 : 0 < V := by nlinarith [sq_pos_of_pos hG0]
  have hw0 : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV0
  have hwV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0.le
  set w := Real.sqrt V with hw
  have hGw : G ≤ 2 * w := by nlinarith
  have hq : 0 ≤ 4 - a := by linarith
  have hVp : V ^ ((1 + a) / 2) = w ^ (1 + a) := by
    rw [← hwV, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; congr 1; push_cast; ring
  have hwa : w ^ (1 + a) / w ^ 4 = w ^ (-(3 - a)) := by
    rw [show (w ^ 4 : ℝ) = w ^ (4 : ℝ) by norm_cast, ← Real.rpow_sub hw0]; congr 1; ring
  have hw3 : w ^ (-(3 - a)) ≤ (G / 2) ^ (-(3 - a)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hG2 : (G / 2) ^ (-(3 - a)) = G ^ (-(3 - a)) * 2 ^ (3 - a) := by
    rw [Real.div_rpow hG0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, inv_inv]
  have h2a : (2 : ℝ) ^ (3 - a) ≤ 8 := by
    calc (2 : ℝ) ^ (3 - a) ≤ 2 ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := by norm_num
  have e : d ^ 2 / (G * V ^ 2) * (h * V ^ ((1 + a) / 2)) =
      d ^ 2 * h * G⁻¹ * w ^ (-(3 - a)) := by
    rw [hVp, ← hwV, ← hwa]
    field_simp
  rw [e]
  have hGi : G⁻¹ = G ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  have hGG : G ^ (-1 : ℝ) * G ^ (-(3 - a)) = G ^ (-(4 - a)) := by
    rw [← Real.rpow_add hG0]; congr 1; ring
  have hGd := G_neg_pow_le hd hG hq
  have hhs' : h ≤ d ^ s := hhs
  have hd2 : d ^ 2 = d ^ (2 : ℝ) := by norm_cast
  have hpos : 0 < d ^ 2 * h * G⁻¹ := by positivity
  calc d ^ 2 * h * G⁻¹ * w ^ (-(3 - a))
      ≤ d ^ 2 * h * G⁻¹ * ((G / 2) ^ (-(3 - a))) := mul_le_mul_of_nonneg_left hw3 hpos.le
    _ = d ^ 2 * h * (G ^ (-1 : ℝ) * G ^ (-(3 - a))) * 2 ^ (3 - a) := by
        rw [hG2, hGi]; ring
    _ ≤ d ^ 2 * h * (d ^ (-(11 / 40 * (4 - a)))) * 8 := by
        rw [hGG]
        gcongr
    _ ≤ d ^ (2 : ℝ) * d ^ s * d ^ (-(11 / 40 * (4 - a))) * 8 := by
        rw [hd2]; gcongr
    _ = 8 * d ^ (2 + s + -(11 / 40 * (4 - a))) := by
        rw [← Real.rpow_add hd, ← Real.rpow_add hd]; ring
    _ ≤ 8 * d ^ (207 / 200 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (by norm_num)

end Auxiliary2478

end Z6
