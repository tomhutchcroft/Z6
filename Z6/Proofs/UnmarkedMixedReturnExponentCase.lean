module

public import Mathlib
import Z6.Proofs.MixedReturnSmallScaleGain
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux

/-!
# Exponent case analysis of the unmarked mixed return

Pure real and extended-nonnegative arithmetic.
-/

public section

open scoped NNReal ENNReal

namespace Z6
namespace Aux4Split

private lemma exc_G_lower {d G cG θ m : ℝ} (hd : 0 < d) (hcG : 0 < cG)
    (hGc : cG * d ^ θ ≤ G) (hm : 0 ≤ m) :
    G ^ (-m) ≤ cG ^ (-m) * d ^ (-(θ * m)) := by
  have h1 : 0 < cG * d ^ θ := by positivity
  calc G ^ (-m) ≤ (cG * d ^ θ) ^ (-m) := Real.rpow_le_rpow_of_nonpos h1 hGc (by linarith)
    _ = cG ^ (-m) * (d ^ θ) ^ (-m) := Real.mul_rpow hcG.le (by positivity)
    _ = cG ^ (-m) * d ^ (-(θ * m)) := by
      rw [← Real.rpow_mul hd.le]; congr 2; ring

private lemma exc_V_pow {G V e : ℝ} (hG : 0 < G) (hV : 0 < V) (he : e ≤ 2)
    (h : G ^ 2 ≤ 4 * V) : V ^ e ≤ 4 ^ (2 - e) * G ^ (2 * e - 4) * V ^ 2 := by
  have hV' : G ^ 2 / 4 ≤ V := by linarith
  have hq : 0 < G ^ 2 / 4 := by positivity
  have h1 : V ^ (e - 2) ≤ (G ^ 2 / 4) ^ (e - 2) :=
    Real.rpow_le_rpow_of_nonpos hq hV' (by linarith)
  have h4 : (4 : ℝ) ^ (2 - e) = ((4 : ℝ) ^ (e - 2))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
  have h2 : (G ^ 2 / 4) ^ (e - 2) = 4 ^ (2 - e) * G ^ (2 * e - 4) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_two, ← Real.rpow_mul hG.le, h4,
      div_eq_mul_inv, mul_comm]
    congr 3; ring
  have h3 : V ^ e = V ^ (e - 2) * V ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hV]; congr 1; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h2 ▸ h1) (by positivity)

private lemma exc_shape {d G V cG θ κ C t g e : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hG : 0 < G)
    (hV : 0 < V) (hcG : 0 < cG) (hGc : cG * d ^ θ ≤ G) (hGV : G ^ 2 ≤ 4 * V)
    (hC : 0 ≤ C) (he : e ≤ 2) (hm : g + 2 * e ≤ 5) (ht : κ ≤ t - θ * (5 - g - 2 * e)) :
    C * d ^ t * G ^ g * V ^ e ≤
      (C * 4 ^ (2 - e) * cG ^ (-(5 - g - 2 * e))) * G * V ^ 2 * d ^ κ := by
  have h1 := exc_V_pow hG hV he hGV
  have hm0 : 0 ≤ 5 - g - 2 * e := by linarith
  have h2 := exc_G_lower hd hcG hGc hm0
  have h3 : G ^ g * G ^ (2 * e - 4) = G * G ^ (-(5 - g - 2 * e)) := by
    have h5 : G * G ^ (-(5 - g - 2 * e)) = G ^ (1 + -(5 - g - 2 * e)) := by
      rw [Real.rpow_add hG, Real.rpow_one]
    rw [← Real.rpow_add hG, h5]; congr 1; ring
  have h6 : d ^ (t - θ * (5 - g - 2 * e)) ≤ d ^ κ :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 ht
  calc C * d ^ t * G ^ g * V ^ e
      ≤ C * d ^ t * G ^ g * (4 ^ (2 - e) * G ^ (2 * e - 4) * V ^ 2) := by gcongr
    _ = C * 4 ^ (2 - e) * d ^ t * (G ^ g * G ^ (2 * e - 4)) * V ^ 2 := by ring
    _ = C * 4 ^ (2 - e) * d ^ t * (G * G ^ (-(5 - g - 2 * e))) * V ^ 2 := by rw [h3]
    _ ≤ C * 4 ^ (2 - e) * d ^ t * (G * (cG ^ (-(5 - g - 2 * e)) *
          d ^ (-(θ * (5 - g - 2 * e))))) * V ^ 2 := by gcongr
    _ = (C * 4 ^ (2 - e) * cG ^ (-(5 - g - 2 * e))) * G * V ^ 2 *
          d ^ (t - θ * (5 - g - 2 * e)) := by
      rw [show t - θ * (5 - g - 2 * e) = t + -(θ * (5 - g - 2 * e)) by ring, Real.rpow_add hd]
      ring
    _ ≤ (C * 4 ^ (2 - e) * cG ^ (-(5 - g - 2 * e))) * G * V ^ 2 * d ^ κ := by gcongr

private lemma exc_upow {a u : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hu : 1 / 2 < u) :
    u ^ (-a) ≤ 2 := by
  have hu0 : 0 < u := by linarith
  have h1 : u⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hu0 (by norm_num)]; linarith
  calc u ^ (-a) = u⁻¹ ^ a := by rw [Real.inv_rpow hu0.le, Real.rpow_neg hu0.le]
    _ ≤ 2 ^ a := Real.rpow_le_rpow (by positivity) h1 ha0.le
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
    _ = 2 := Real.rpow_one 2

private lemma exc_caseA {d G V η Cb M mx : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hG : 0 < G)
    (hV : 0 < V) (hCb : 0 ≤ Cb) (hη : 0 < η) (hM : M ≤ mx)
    (hmx : d ^ 2 / (G * V ^ 2) * mx ≤ Cb * d ^ (1.03 + η)) :
    Cb * d ^ (-(1 / 100000 : ℝ)) * M ≤
      Cb * Cb * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ) := by
  have h1 : mx ≤ Cb * d ^ (1.03 + η) * (G * V ^ 2) / d ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmx
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : d ^ (-(1 / 100000 : ℝ)) * d ^ (1.03 + η) / d ^ 2 =
      d ^ (-(1 / 100000 : ℝ) + (1.03 + η) - 2) := by
    rw [Real.rpow_sub hd (-(1 / 100000 : ℝ) + (1.03 + η)) 2,
      Real.rpow_add hd (-(1 / 100000 : ℝ)) (1.03 + η), Real.rpow_two]
  have h3 : d ^ (-(1 / 100000 : ℝ) + (1.03 + η) - 2) ≤ d ^ (-(247 / 250) + 1 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num; linarith)
  calc Cb * d ^ (-(1 / 100000 : ℝ)) * M ≤ Cb * d ^ (-(1 / 100000 : ℝ)) * mx := by gcongr
    _ ≤ Cb * d ^ (-(1 / 100000 : ℝ)) * (Cb * d ^ (1.03 + η) * (G * V ^ 2) / d ^ 2) := by gcongr
    _ = Cb * Cb * G * V ^ 2 * (d ^ (-(1 / 100000 : ℝ)) * d ^ (1.03 + η) / d ^ 2) := by ring
    _ ≤ Cb * Cb * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ) := by rw [h2]; gcongr

private lemma exc_caseB {a s : ℝ} (hcase : (a = 1 ∧ s = 0) ∨ (a = 1 / 2 ∧ s = 7 / 100))
    (Ct cG : ℝ) (hCt : 0 ≤ Ct) (hcG : 0 < cG) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d G V u h : ℝ) (X : ℝ≥0∞), 0 < d → d ≤ 1 → 0 < G → 0 < V →
      cG * d ^ (2 / 7 + 8 / 100000000 : ℝ) ≤ G → G ^ 2 ≤ 4 * V → 1 / 2 < u → h = d ^ s →
      X ≤ ENNReal.ofReal (Ct * d ^ (-(1 / 100000 : ℝ)) * h * V ^ ((1 + a) / 2) * u ^ (-a)) →
      X ≤ ENNReal.ofReal (K * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ)) := by
  obtain ⟨ha0, ha1, hs0, hexp⟩ : 0 < a ∧ a ≤ 1 ∧ 0 ≤ s ∧
      (-(247 / 250) + 1 / 1000 : ℝ) ≤ (-(1 / 100000) + s) -
        (2 / 7 + 8 / 100000000) * (5 - 0 - 2 * ((1 + a) / 2)) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  refine ⟨(2 * Ct) * 4 ^ (2 - (1 + a) / 2) * cG ^ (-(5 - 0 - 2 * ((1 + a) / 2))),
    by positivity, ?_⟩
  intro d G V u h X hd hd1 hG hV hGc hGV hu hh hX
  have hu0 : 0 < u := by linarith
  have hu2 := exc_upow ha0 ha1 hu
  calc X ≤ ENNReal.ofReal (Ct * d ^ (-(1 / 100000 : ℝ)) * h * V ^ ((1 + a) / 2) * u ^ (-a)) := hX
    _ ≤ ENNReal.ofReal (Ct * d ^ (-(1 / 100000 : ℝ)) * d ^ s * V ^ ((1 + a) / 2) * 2) := by
      rw [hh]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu2 (by positivity))
    _ = ENNReal.ofReal ((2 * Ct) * d ^ (-(1 / 100000 : ℝ) + s) * G ^ (0 : ℝ) *
          V ^ ((1 + a) / 2)) := by
      rw [Real.rpow_zero, Real.rpow_add hd]; congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (exc_shape hd hd1 hG hV hcG hGc hGV (by positivity) (by linarith) (by linarith) hexp)

private lemma exc_caseC {a s : ℝ} (hcase : (a = 1 ∧ s = 0) ∨ (a = 1 / 2 ∧ s = 7 / 100))
    (Ct Cs cG : ℝ) (hCt : 0 ≤ Ct) (hCs : 0 ≤ Cs) (hcG : 0 < cG) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d G V u v h : ℝ) (X : ℝ≥0∞), 0 < d → d ≤ 1 → 0 < G → 0 < V →
      cG * d ^ (2 / 7 + 8 / 100000000 : ℝ) ≤ G → G ^ 2 ≤ 4 * V → 0 < u → 0 < v →
      h = d ^ s →
      X ≤ ENNReal.ofReal (Ct * d ^ (-(1 / 100000 : ℝ)) * h * V ^ (a / 2) * u ^ (-a) * v) →
      X ≤ ENNReal.ofReal (Ct * d ^ (-(1 / 100000 : ℝ)) * G * u) →
      (v / Real.sqrt V) ^ (1 / (1 + a)) ≤
        Cs * d ^ ((8 / 25 - (2 / 7 + 8 / 100000000)) / (1 + a)) →
      X ≤ ENNReal.ofReal (K * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ)) := by
  obtain ⟨ha0, ha1, hs0, hexp⟩ : 0 < a ∧ a ≤ 1 ∧ 0 ≤ s ∧
      (-(247 / 250) + 1 / 1000 : ℝ) ≤ (-(1 / 100000) + s * (1 / (1 + a)) +
        (8 / 25 - (2 / 7 + 8 / 100000000)) / (1 + a)) -
        (2 / 7 + 8 / 100000000) * (5 - a / (1 + a) - 2 * (1 / 2)) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hpq : 1 / (1 + a) + a / (1 + a) = 1 := by field_simp
  have hp0 : 0 < 1 / (1 + a) := by positivity
  have hq0 : 0 ≤ a / (1 + a) := by positivity
  have hq1 : a / (1 + a) ≤ 1 := by linarith
  refine ⟨(Ct * Cs) * 4 ^ (2 - 1 / 2 : ℝ) * cG ^ (-(5 - a / (1 + a) - 2 * (1 / 2))),
    by positivity, ?_⟩
  intro d G V u v h X hd hd1 hG hV hGc hGV hu hv hh h5 h6 h7
  have hh0 : 0 < h := by rw [hh]; positivity
  have hc : 0 ≤ Ct * d ^ (-(1 / 100000 : ℝ)) := by positivity
  have hA0 : 0 ≤ h * V ^ (a / 2) * v := by positivity
  have hbal := Auxiliary2110.balanceRows (A := Ct * d ^ (-(1 / 100000 : ℝ)) * (h * V ^ (a / 2) * v))
    (B := Ct * d ^ (-(1 / 100000 : ℝ)) * G) (a := a) (u := u) (Y := X) (E := 0)
    (by positivity) (by positivity) ha0.le hu
    (by rw [show Ct * d ^ (-(1 / 100000 : ℝ)) * (h * V ^ (a / 2) * v) * u ^ (-a) =
        Ct * d ^ (-(1 / 100000 : ℝ)) * h * V ^ (a / 2) * u ^ (-a) * v by ring]; exact h5)
    (by rw [add_zero]; exact h6)
  have hid := Auxiliary1022.rpow_identity h a V G 1 v hh0 hV hG one_pos hv ha0
  rw [Real.one_rpow, mul_one, mul_one] at hid
  have key : (Ct * d ^ (-(1 / 100000 : ℝ)) * (h * V ^ (a / 2) * v)) ^ (1 / (1 + a)) *
      (Ct * d ^ (-(1 / 100000 : ℝ)) * G) ^ (a / (1 + a)) =
      Ct * d ^ (-(1 / 100000 : ℝ)) * ((h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * Real.sqrt V) *
        (v / Real.sqrt V) ^ (1 / (1 + a))) := by
    rw [← hid, Real.mul_rpow hc hA0, Real.mul_rpow hc hG.le]
    have k : (Ct * d ^ (-(1 / 100000 : ℝ))) ^ (1 / (1 + a)) *
        (Ct * d ^ (-(1 / 100000 : ℝ))) ^ (a / (1 + a)) = Ct * d ^ (-(1 / 100000 : ℝ)) := by
      rw [← Real.rpow_add' hc (by rw [hpq]; exact one_ne_zero), hpq, Real.rpow_one]
    calc _ = ((Ct * d ^ (-(1 / 100000 : ℝ))) ^ (1 / (1 + a)) *
        (Ct * d ^ (-(1 / 100000 : ℝ))) ^ (a / (1 + a))) *
        ((h * V ^ (a / 2) * v) ^ (1 / (1 + a)) * G ^ (a / (1 + a))) := by ring
      _ = _ := by rw [k]
  have hsq : Real.sqrt V = V ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow V
  have hhp : h ^ (1 / (1 + a)) = d ^ (s * (1 / (1 + a))) := by
    rw [hh, ← Real.rpow_mul hd.le]
  have hfin : Ct * d ^ (-(1 / 100000 : ℝ)) * ((h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) *
      Real.sqrt V) * (v / Real.sqrt V) ^ (1 / (1 + a))) ≤
      (Ct * Cs) * d ^ ((-(1 / 100000) + s * (1 / (1 + a))) +
        (8 / 25 - (2 / 7 + 8 / 100000000)) / (1 + a)) * G ^ (a / (1 + a)) *
        V ^ (1 / 2 : ℝ) := by
    calc _ ≤ Ct * d ^ (-(1 / 100000 : ℝ)) * ((h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) *
          Real.sqrt V) * (Cs * d ^ ((8 / 25 - (2 / 7 + 8 / 100000000)) / (1 + a)))) := by
          gcongr
      _ = _ := by
        rw [hsq, hhp]
        simp only [Real.rpow_add hd]
        ring
  calc X ≤ ENNReal.ofReal ((Ct * d ^ (-(1 / 100000 : ℝ)) * (h * V ^ (a / 2) * v)) ^
        (1 / (1 + a)) * (Ct * d ^ (-(1 / 100000 : ℝ)) * G) ^ (a / (1 + a))) + 0 := hbal
    _ = _ := add_zero _
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [key]
        refine hfin.trans ?_
        exact exc_shape hd hd1 hG hV hcG hGc hGV (by positivity) (by norm_num) (by linarith) hexp)

private lemma exc_caseD {a s : ℝ} (hcase : (a = 1 ∧ s = 0) ∨ (a = 1 / 2 ∧ s = 7 / 100))
    (Ct Csm Ce Ch cG : ℝ) (hCt : 0 ≤ Ct) (hCsm : 0 ≤ Csm) (hCe : 0 ≤ Ce) (hCh : 0 ≤ Ch)
    (hcG : 0 < cG) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d G V u h : ℝ) (X : ℝ≥0∞), 0 < d → d ≤ 1 → 0 < G → 0 < V →
      cG * d ^ (2 / 7 + 8 / 100000000 : ℝ) ≤ G → G ^ 2 ≤ 4 * V → 0 < u → h = d ^ s →
      X ≤ ENNReal.ofReal (Ct * d ^ (-(1 / 100000 : ℝ)) * h * V ^ ((1 + a) / 2) * u ^ (-a)) →
      X ≤ ENNReal.ofReal (Csm * d ^ (-(1 / 100000 : ℝ)) * G * u * d ^ (1 / 20 : ℝ)) +
          (ENNReal.ofReal (Ce * d ^ (-(1 / 100000 : ℝ)) * G * u) *
            ENNReal.ofReal (Ch * d ^ (13 / 300 - 1 / 100000 : ℝ)) +
            ENNReal.ofReal (Ce * d ^ (2 : ℝ))) →
      X ≤ ENNReal.ofReal (K * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ)) := by
  obtain ⟨ha0, ha1, hs0, hexp⟩ : 0 < a ∧ a ≤ 1 ∧ 0 ≤ s ∧
      (-(247 / 250) + 1 / 1000 : ℝ) ≤ ((-(1 / 100000) * (1 / (1 + a)) + s * (1 / (1 + a))) +
        (13 / 300 - 2 * (1 / 100000)) * (a / (1 + a))) -
        (2 / 7 + 8 / 100000000) * (5 - a / (1 + a) - 2 * (1 / 2)) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hpq : 1 / (1 + a) + a / (1 + a) = 1 := by field_simp
  have hp0 : 0 < 1 / (1 + a) := by positivity
  have hq0 : 0 ≤ a / (1 + a) := by positivity
  have hq1 : a / (1 + a) ≤ 1 := by linarith
  have hep : (1 + a) / 2 * (1 / (1 + a)) = 1 / 2 := by field_simp
  refine ⟨(Ct ^ (1 / (1 + a)) * (Csm + Ce * Ch) ^ (a / (1 + a))) * 4 ^ (2 - 1 / 2 : ℝ) *
      cG ^ (-(5 - a / (1 + a) - 2 * (1 / 2))) +
      Ce * 4 ^ (2 - 0 : ℝ) * cG ^ (-(5 - 0 - 2 * 0 : ℝ)), by positivity, ?_⟩
  intro d G V u h X hd hd1 hG hV hGc hGV hu hh h4 h8
  subst hh
  have hd2 : d ^ (-(1 / 100000 : ℝ)) * d ^ (1 / 20 : ℝ) ≤ d ^ (13 / 300 - 2 * (1 / 100000) : ℝ) := by
    rw [← Real.rpow_add hd]; exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hd3 : d ^ (-(1 / 100000 : ℝ)) * d ^ (13 / 300 - 1 / 100000 : ℝ) =
      d ^ (13 / 300 - 2 * (1 / 100000) : ℝ) := by
    rw [← Real.rpow_add hd]; congr 1; ring
  have hpos : 0 ≤ Ce * d ^ (-(1 / 100000 : ℝ)) * G * u := by positivity
  have hpos2 : 0 ≤ Csm * d ^ (-(1 / 100000 : ℝ)) * G * u * d ^ (1 / 20 : ℝ) := by positivity
  have hpos3 : 0 ≤ Ce * d ^ (-(1 / 100000 : ℝ)) * G * u *
      (Ch * d ^ (13 / 300 - 1 / 100000 : ℝ)) := by positivity
  have h9 : X ≤ ENNReal.ofReal (((Csm + Ce * Ch) * d ^ (13 / 300 - 2 * (1 / 100000) : ℝ) * G) * u) +
      ENNReal.ofReal (Ce * d ^ (2 : ℝ)) := by
    refine h8.trans ?_
    rw [← ENNReal.ofReal_mul hpos, ← add_assoc, ← ENNReal.ofReal_add hpos2 hpos3]
    refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
    calc _ = G * u * (Csm * (d ^ (-(1 / 100000 : ℝ)) * d ^ (1 / 20 : ℝ)) +
          Ce * Ch * (d ^ (-(1 / 100000 : ℝ)) * d ^ (13 / 300 - 1 / 100000 : ℝ))) := by ring
      _ ≤ G * u * (Csm * d ^ (13 / 300 - 2 * (1 / 100000) : ℝ) +
          Ce * Ch * d ^ (13 / 300 - 2 * (1 / 100000) : ℝ)) := by
        rw [hd3]; gcongr
      _ = _ := by ring
  have hbal := Auxiliary2110.balanceRows
    (A := Ct * d ^ (-(1 / 100000 : ℝ)) * (d ^ s * V ^ ((1 + a) / 2)))
    (B := (Csm + Ce * Ch) * d ^ (13 / 300 - 2 * (1 / 100000) : ℝ) * G) (a := a) (u := u)
    (Y := X) (E := ENNReal.ofReal (Ce * d ^ (2 : ℝ)))
    (by positivity) (by positivity) ha0.le hu
    (by rw [show Ct * d ^ (-(1 / 100000 : ℝ)) * (d ^ s * V ^ ((1 + a) / 2)) * u ^ (-a) =
        Ct * d ^ (-(1 / 100000 : ℝ)) * d ^ s * V ^ ((1 + a) / 2) * u ^ (-a) by ring]; exact h4)
    h9
  have hA : (Ct * d ^ (-(1 / 100000 : ℝ)) * (d ^ s * V ^ ((1 + a) / 2))) ^ (1 / (1 + a)) =
      Ct ^ (1 / (1 + a)) * d ^ (-(1 / 100000 : ℝ) * (1 / (1 + a))) *
        (d ^ (s * (1 / (1 + a))) * V ^ (1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCt (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd.le,
      ← Real.rpow_mul hd.le, ← Real.rpow_mul hV.le, hep]
  have hB : ((Csm + Ce * Ch) * d ^ (13 / 300 - 2 * (1 / 100000) : ℝ) * G) ^ (a / (1 + a)) =
      (Csm + Ce * Ch) ^ (a / (1 + a)) *
        d ^ ((13 / 300 - 2 * (1 / 100000)) * (a / (1 + a))) * G ^ (a / (1 + a)) := by
    rw [Real.mul_rpow (by positivity) hG.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hd.le]
  have hmain : (Ct * d ^ (-(1 / 100000 : ℝ)) * (d ^ s * V ^ ((1 + a) / 2))) ^ (1 / (1 + a)) *
      ((Csm + Ce * Ch) * d ^ (13 / 300 - 2 * (1 / 100000) : ℝ) * G) ^ (a / (1 + a)) ≤
      ((Ct ^ (1 / (1 + a)) * (Csm + Ce * Ch) ^ (a / (1 + a))) * 4 ^ (2 - 1 / 2 : ℝ) *
        cG ^ (-(5 - a / (1 + a) - 2 * (1 / 2)))) * G * V ^ 2 *
        d ^ (-(247 / 250) + 1 / 1000 : ℝ) := by
    rw [hA, hB]
    refine le_trans (le_of_eq ?_) (exc_shape hd hd1 hG hV hcG hGc hGV (by positivity)
      (by norm_num : (1 / 2 : ℝ) ≤ 2) (by linarith) hexp)
    simp only [Real.rpow_add hd]
    ring
  have hE : Ce * d ^ (2 : ℝ) ≤ (Ce * 4 ^ (2 - 0 : ℝ) * cG ^ (-(5 - 0 - 2 * 0 : ℝ))) * G * V ^ 2 *
      d ^ (-(247 / 250) + 1 / 1000 : ℝ) := by
    have := exc_shape (d := d) (G := G) (V := V) (cG := cG) (θ := 2 / 7 + 8 / 100000000)
      (κ := -(247 / 250) + 1 / 1000) (C := Ce) (t := 2) (g := 0) (e := 0) hd hd1 hG hV hcG hGc
      hGV hCe (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  calc X ≤ _ := hbal
    _ ≤ ENNReal.ofReal (((Ct ^ (1 / (1 + a)) * (Csm + Ce * Ch) ^ (a / (1 + a))) *
          4 ^ (2 - 1 / 2 : ℝ) * cG ^ (-(5 - a / (1 + a) - 2 * (1 / 2)))) * G * V ^ 2 *
          d ^ (-(247 / 250) + 1 / 1000 : ℝ)) +
        ENNReal.ofReal ((Ce * 4 ^ (2 - 0 : ℝ) * cG ^ (-(5 - 0 - 2 * 0 : ℝ))) * G * V ^ 2 *
          d ^ (-(247 / 250) + 1 / 1000 : ℝ)) :=
      add_le_add (ENNReal.ofReal_le_ofReal hmain) (ENNReal.ofReal_le_ofReal hE)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem exponent_case :
    ∀ (δ : ℝ), δ ≤ 1e-8 → ∀ (η : ℝ), 0 < η → ∀ (Cb Ct Cs Csm Ce Ch cG : ℝ), 0 < cG →
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ (d G V u v a h : ℝ) (X : ℝ≥0∞), 0 < d → d ≤ d₀ → 0 < G → G ≤ 1 → 0 < V → V ≤ 1 →
      cG * d ^ (2/7 + 8*δ) ≤ G →
      d ^ (48 : ℝ) ≤ u → u ≤ 1 → d ^ (48 : ℝ) ≤ v → v ≤ 1 →
      ((a = 1 ∧ h = 1) ∨ (a = 1/2 ∧ h = d ^ (7/100 : ℝ))) →
      let ε : ℝ := 1/100000
      let base := h ^ (1/(1+a)) * G ^ (a/(1+a)) * Real.sqrt V
      let terminal := h * V ^ ((1+a)/2)
      (u ≤ 1/2 → X ≤ ENNReal.ofReal (Cb * d ^ (-ε) * base)) →
      (1/2 < u → X ≤ ENNReal.ofReal (Cb * d ^ (-ε) * terminal)) →
      (d ^ (11/40 : ℝ) ≤ G → d ^ 2 / (G * V ^ 2) * max base terminal ≤ Cb * d ^ (1.03 + η)) →
      X ≤ ENNReal.ofReal (Ct * d ^ (-ε) * h * V ^ ((1+a)/2) * u ^ (-a)) →
      X ≤ ENNReal.ofReal (Ct * d ^ (-ε) * h * V ^ (a/2) * u ^ (-a) * v) →
      (u ≤ 1/2 → X ≤ ENNReal.ofReal (Ct * d ^ (-ε) * G * u)) →
      (G < d ^ (11/40 : ℝ) → ∀ v' : ℝ, 0 < v' → v' < d ^ (8/25 : ℝ) →
        v' / Real.sqrt V ≤ 2*v'/G ∧
        (v' / Real.sqrt V) ^ (1/(1+a)) ≤ Cs * d ^ ((8/25 - (2/7 + 8*δ))/(1+a))) →
      (G < d ^ (11/40 : ℝ) → d ^ (8/25 : ℝ) ≤ v → u ≤ 1/2 →
        X ≤ ENNReal.ofReal (Csm * d ^ (-ε) * G * u * d ^ (1/20 : ℝ)) +
          (ENNReal.ofReal (Ce * d ^ (-ε) * G * u) * ENNReal.ofReal (Ch * d ^ (13/300 - ε)) +
            ENNReal.ofReal (Ce * d ^ (2 : ℝ)))) →
      X ≤ ENNReal.ofReal (R₁ * G * V ^ 2 * d ^ (-(247/250) + 1/1000 : ℝ)) := by
  intro δ hδ η hη Cb Ct Cs Csm Ce Ch cG hcG
  have hδ' : δ ≤ 1 / 100000000 := by norm_num at hδ ⊢; linarith
  obtain ⟨KB1, hKB1, HB1⟩ := exc_caseB (a := 1) (s := 0) (Or.inl ⟨rfl, rfl⟩) (max Ct 0) cG
    (le_max_right _ _) hcG
  obtain ⟨KB2, hKB2, HB2⟩ := exc_caseB (a := 1 / 2) (s := 7 / 100) (Or.inr ⟨rfl, rfl⟩)
    (max Ct 0) cG (le_max_right _ _) hcG
  obtain ⟨KC1, hKC1, HC1⟩ := exc_caseC (a := 1) (s := 0) (Or.inl ⟨rfl, rfl⟩) (max Ct 0)
    (max Cs 0) cG (le_max_right _ _) (le_max_right _ _) hcG
  obtain ⟨KC2, hKC2, HC2⟩ := exc_caseC (a := 1 / 2) (s := 7 / 100) (Or.inr ⟨rfl, rfl⟩)
    (max Ct 0) (max Cs 0) cG (le_max_right _ _) (le_max_right _ _) hcG
  obtain ⟨KD1, hKD1, HD1⟩ := exc_caseD (a := 1) (s := 0) (Or.inl ⟨rfl, rfl⟩) (max Ct 0)
    (max Csm 0) (max Ce 0) (max Ch 0) cG (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) hcG
  obtain ⟨KD2, hKD2, HD2⟩ := exc_caseD (a := 1 / 2) (s := 7 / 100) (Or.inr ⟨rfl, rfl⟩)
    (max Ct 0) (max Csm 0) (max Ce 0) (max Ch 0) cG (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) hcG
  have hCb : 0 ≤ max Cb 0 * max Cb 0 := by positivity
  refine ⟨1 + max Cb 0 * max Cb 0 + KB1 + KB2 + KC1 + KC2 + KD1 + KD2, by positivity, 1,
    one_pos, ?_⟩
  intro d G V u v a h X hd hd1 hG hG1 hV hV1 hGc hu0 hu1 hv0 hv1 hah ε base terminal H1 H2 H3 H4 H5 H6 H7 H8
  simp only [ε, base, terminal] at H1 H2 H3 H4 H5 H6 H8
  have hh0 : 0 < h := by rcases hah with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> positivity
  have hd48 : 0 < d ^ (48 : ℝ) := by positivity
  have hu : 0 < u := lt_of_lt_of_le hd48 hu0
  have hv : 0 < v := lt_of_lt_of_le hd48 hv0
  have hθ : cG * d ^ (2 / 7 + 8 / 100000000 : ℝ) ≤ G :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by linarith)) hcG.le) hGc
  have mono : ∀ K : ℝ, K ≤ 1 + max Cb 0 * max Cb 0 + KB1 + KB2 + KC1 + KC2 + KD1 + KD2 →
      X ≤ ENNReal.ofReal (K * G * V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ)) →
      X ≤ ENNReal.ofReal ((1 + max Cb 0 * max Cb 0 + KB1 + KB2 + KC1 + KC2 + KD1 + KD2) * G *
        V ^ 2 * d ^ (-(247 / 250) + 1 / 1000 : ℝ)) := fun K hK hX =>
    hX.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  by_cases hGlt : G < d ^ (11 / 40 : ℝ)
  · -- small G
    have hs1 := (H7 hGlt (d ^ (8 / 25 : ℝ) / 2) (by positivity)
      (by have := Real.rpow_pos_of_pos hd (8 / 25 : ℝ); linarith)).1
    have hsV : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
    rw [div_le_div_iff₀ hsV hG] at hs1
    have hw : 0 < d ^ (8 / 25 : ℝ) / 2 := by positivity
    have hG2 : G ≤ 2 * Real.sqrt V := by nlinarith
    have hGV : G ^ 2 ≤ 4 * V := by
      have := pow_le_pow_left₀ hG.le hG2 2
      rw [mul_pow, Real.sq_sqrt hV.le] at this; linarith
    by_cases hu2 : u ≤ 1 / 2
    · by_cases hvl : v < d ^ (8 / 25 : ℝ)
      · -- case C
        have h7 := (H7 hGlt v hv hvl).2
        have hexpo : d ^ ((8 / 25 - (2 / 7 + 8 * δ)) / (1 + a)) ≤
            d ^ ((8 / 25 - (2 / 7 + 8 / 100000000)) / (1 + a)) := by
          refine Real.rpow_le_rpow_of_exponent_ge hd hd1 ?_
          have : 0 < 1 + a := by rcases hah with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
          exact div_le_div_of_nonneg_right (by linarith) this.le
        have h7' : (v / Real.sqrt V) ^ (1 / (1 + a)) ≤
            max Cs 0 * d ^ ((8 / 25 - (2 / 7 + 8 / 100000000)) / (1 + a)) :=
          h7.trans (mul_le_mul (le_max_left _ _) hexpo (by positivity) (by positivity))
        have h5' : X ≤ ENNReal.ofReal (max Ct 0 * d ^ (-(1 / 100000 : ℝ)) * h * V ^ (a / 2) *
            u ^ (-a) * v) :=
          H5.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
        have h6' : X ≤ ENNReal.ofReal (max Ct 0 * d ^ (-(1 / 100000 : ℝ)) * G * u) :=
          (H6 hu2).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
        rcases hah with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mono KC1 (by linarith)
            (HC1 d G V u v 1 X hd hd1 hG hV hθ hGV hu hv (Real.rpow_zero d).symm h5' h6' h7')
        · exact mono KC2 (by linarith)
            (HC2 d G V u v _ X hd hd1 hG hV hθ hGV hu hv rfl h5' h6' h7')
      · -- case D
        have h8 := H8 hGlt (not_lt.1 hvl) hu2
        have h8' : X ≤ ENNReal.ofReal (max Csm 0 * d ^ (-(1 / 100000 : ℝ)) * G * u *
              d ^ (1 / 20 : ℝ)) +
            (ENNReal.ofReal (max Ce 0 * d ^ (-(1 / 100000 : ℝ)) * G * u) *
              ENNReal.ofReal (max Ch 0 * d ^ (13 / 300 - 1 / 100000 : ℝ)) +
              ENNReal.ofReal (max Ce 0 * d ^ (2 : ℝ))) :=
          h8.trans (add_le_add (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
            (add_le_add (mul_le_mul'
              (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
              (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)))
              (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))))
        have h4' : X ≤ ENNReal.ofReal (max Ct 0 * d ^ (-(1 / 100000 : ℝ)) * h *
            V ^ ((1 + a) / 2) * u ^ (-a)) :=
          H4.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
        rcases hah with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mono KD1 (by linarith)
            (HD1 d G V u 1 X hd hd1 hG hV hθ hGV hu (Real.rpow_zero d).symm h4' h8')
        · exact mono KD2 (by linarith)
            (HD2 d G V u _ X hd hd1 hG hV hθ hGV hu rfl h4' h8')
    · -- case B
      have hu2' := not_le.1 hu2
      have h4' : X ≤ ENNReal.ofReal (max Ct 0 * d ^ (-(1 / 100000 : ℝ)) * h *
          V ^ ((1 + a) / 2) * u ^ (-a)) :=
        H4.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      rcases hah with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mono KB1 (by linarith)
          (HB1 d G V u 1 X hd hd1 hG hV hθ hGV hu2' (Real.rpow_zero d).symm h4')
      · exact mono KB2 (by linarith)
          (HB2 d G V u _ X hd hd1 hG hV hθ hGV hu2' rfl h4')
  · -- case A
    have hmax : d ^ 2 / (G * V ^ 2) * max (h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * Real.sqrt V)
        (h * V ^ ((1 + a) / 2)) ≤ max Cb 0 * d ^ (1.03 + η) :=
      (H3 (not_lt.1 hGlt)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    by_cases hu2 : u ≤ 1 / 2
    · have h1' : X ≤ ENNReal.ofReal (max Cb 0 * d ^ (-(1 / 100000 : ℝ)) *
          (h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * Real.sqrt V)) :=
        (H1 hu2).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      exact mono _ (by linarith) (h1'.trans (ENNReal.ofReal_le_ofReal
        (exc_caseA hd hd1 hG hV (le_max_right _ _) hη (le_max_left _ _) hmax)))
    · have h2' : X ≤ ENNReal.ofReal (max Cb 0 * d ^ (-(1 / 100000 : ℝ)) *
          (h * V ^ ((1 + a) / 2))) :=
        (H2 (not_le.1 hu2)).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      exact mono _ (by linarith) (h2'.trans (ENNReal.ofReal_le_ofReal
        (exc_caseA hd hd1 hG hV (le_max_right _ _) hη (le_max_right _ _) hmax)))

end Aux4Split
end Z6
