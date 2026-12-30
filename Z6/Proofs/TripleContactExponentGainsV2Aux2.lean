module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.Proofs.TripleContactExponentGainsV2Aux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! The bound of the pair source `𝔼_pair[Y Z_(A')]` on the transport window, and the final collection
of the powers of the coupling. -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Aux3V2

/-- The pair source `𝔼_pair[Y Z_(A')]` at an intensity of the transport window, from the pair
interpolation (late part) or from the split bound with the entry moments (early part). -/
theorem pairYZ_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L b) {lam Cp CY CK : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hCp : 0 ≤ Cp) (hCY : 0 ≤ CY)
    (hCK : 0 ≤ CK)
    (hcase :
      rootBracket L b (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
              (mergeRate L A C / ENNReal.ofReal (flowG L b * chiReal L b) *
                ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ 1)) /
          ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal (Cp * lam ^ (1 - 1/500 : ℝ)) ∨
      (rootBracket L b (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
              (mergeRate L A C / ENNReal.ofReal (flowG L b * chiReal L b))) /
          ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal (6 * lam) ∧
       rootBracket L b (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
              (mergeRate L A C / ENNReal.ofReal (flowG L b * chiReal L b)) ^ 2) /
          ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal CY ∧
       eta1 L b ≤ ENNReal.ofReal lam ∧
       volumeBiasedReal L b (finLift (attachRate L b 1)) = 1 ∧
       (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          rootBracket L b (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f A) =
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2) *
              volumeBiased L b (fun K => ENNReal.ofReal (finLift (attachRate L b 1) K) * f K)) ∧
       volumeBiased L b (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ 2004) ≤
          ENNReal.ofReal CK)) :
    rootBracket L b (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
            (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b) *
              (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)))) /
        ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal ((Cp + 6 + CY + CK + 4) * lam ^ (1 - 1/500 : ℝ)) := by
  set g := ENNReal.ofReal (flowG L b * chiReal L b) with hg
  set ζ' := ENNReal.ofReal (zetaReal L b) with hζ'
  set D := ENNReal.ofReal (flowG L b * chiReal L b ^ 2) with hD
  have hsw := pair_swap hb (fun A C => mergeRate L A C / g * ((C.encard : ℝ≥0∞) / ζ'))
    (fun z A C => by
      simp only [Auxiliary45.mergeRate_shift, (add_left_injective z).encard_image])
  have hsym : ∀ A C : Set (Fin 6 → ℤ), mergeRate L C A / g * ((A.encard : ℝ≥0∞) / ζ') =
      mergeRate L A C / g * ((A.encard : ℝ≥0∞) / ζ') := fun A C => by
    rw [Auxiliary45.mergeRate_symm L C A]
  simp only [hsym] at hsw
  rw [hsw]
  have hpow : 0 ≤ lam ^ (1 - 1/500 : ℝ) := (Real.rpow_pos_of_pos hlam _).le
  rcases hcase with hlate | ⟨hY, hY2, hη, hD1, hmarg, hZ⟩
  · simp only [pow_one] at hlate
    refine hlate.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  · have hχ : 0 < chiReal L b := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
    have hD0 : D ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hDt : D ≠ ⊤ := ENNReal.ofReal_ne_top
    have hZ' : rootBracket L b (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
              ((A.encard : ℝ≥0∞) / ζ') ^ 1002) / D ≤ ENNReal.ofReal (CK + 2 + 2 * lam) := by
      rw [hmarg (fun A => ((A.encard : ℝ≥0∞) / ζ') ^ 1002),
        ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul]
      exact vb_D1Z_le hb hlam.le hCK hD1 hη hZ
    have hsb := split_bound (fun F => rootBracket L b (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
              F A C) / D)
      (fun F G h => pair_mono h) (fun F G => pair_add hb F G)
      (fun c F hc => pair_const_mul c hc F)
      (fun A C => mergeRate L A C / g) (fun A => (A.encard : ℝ≥0∞) / ζ') hlam hlam1 hCY
      (by positivity) hY hY2 hZ'
    refine hsb.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

/-- Collecting the powers: the three contributions are each at most a constant times
`λ^(1+1/250)`. -/
theorem final_real {d Cns Ccap K1 K2 e1 e2 : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hCns : 0 ≤ Cns)
    (hCcap : 0 ≤ Ccap) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (he1 : 1 + 1/250 + 1/2000 + (2*(3/2000) + 2*(4*(11/5000) + 3*(1/100000))) ≤ e1)
    (he2 : 1 + 1/250 + 1/2000 + (2*(3/2000) + 2*(4*(11/5000) + 3*(1/100000))) ≤ e2) :
    Cns * d ^ (1 + 2*(11/5000 : ℝ) - 1/100000) +
        4 * d ^ (-2*(3/2000 : ℝ) - 2*(4*(11/5000 : ℝ) + 3*(1/100000))) *
          ((K1 * d ^ e1 + K2 * d ^ e2 + d ^ (2 : ℝ)) * (2*(11/5000 : ℝ) * Real.log (1 / d))) +
        Ccap * d ^ (1.005 : ℝ) ≤
      (Cns + 4 * (2*(11/5000)) * 2000 * (K1 + K2 + 1) + Ccap) * d ^ (1 + 1/250 : ℝ) := by
  set A : ℝ := 2*(3/2000) + 2*(4*(11/5000) + 3*(1/100000)) with hA
  have hAe : -2*(3/2000 : ℝ) - 2*(4*(11/5000 : ℝ) + 3*(1/100000)) = -A := by rw [hA]; ring
  rw [hAe]
  have hlg : Real.log (1 / d) ≤ 2000 * d ^ (-(1/2000 : ℝ)) := by
    have h := Real.log_le_rpow_div (x := 1 / d) (by positivity) (by norm_num : (0 : ℝ) < 1/2000)
    rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at h
    rw [one_div]
    linarith
  have hlg0 : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hd |>.mpr hd1)
  have pw : ∀ e : ℝ, 1 + 1/250 + 1/2000 + A ≤ e →
      d ^ (-A) * d ^ e * d ^ (-(1/2000 : ℝ)) ≤ d ^ (1 + 1/250 : ℝ) := by
    intro e he
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have p1 := pw e1 he1
  have p2 := pw e2 he2
  have p3 := pw 2 (by rw [hA]; norm_num)
  have q1 : d ^ (1 + 2*(11/5000 : ℝ) - 1/100000) ≤ d ^ (1 + 1/250 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have q3 : d ^ (1.005 : ℝ) ≤ d ^ (1 + 1/250 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hdA : 0 ≤ d ^ (-A) := by positivity
  have hS : 0 ≤ K1 * d ^ e1 + K2 * d ^ e2 + d ^ (2 : ℝ) := by positivity
  have hmid : 4 * d ^ (-A) * ((K1 * d ^ e1 + K2 * d ^ e2 + d ^ (2 : ℝ)) *
      (2*(11/5000 : ℝ) * Real.log (1 / d))) ≤
      4 * (2*(11/5000)) * 2000 * (K1 + K2 + 1) * d ^ (1 + 1/250 : ℝ) := by
    calc 4 * d ^ (-A) * ((K1 * d ^ e1 + K2 * d ^ e2 + d ^ (2 : ℝ)) *
          (2*(11/5000 : ℝ) * Real.log (1 / d)))
        ≤ 4 * d ^ (-A) * ((K1 * d ^ e1 + K2 * d ^ e2 + d ^ (2 : ℝ)) *
          (2*(11/5000 : ℝ) * (2000 * d ^ (-(1/2000 : ℝ))))) := by gcongr
      _ = 4 * (2*(11/5000)) * 2000 * (K1 * (d ^ (-A) * d ^ e1 * d ^ (-(1/2000 : ℝ))) +
            K2 * (d ^ (-A) * d ^ e2 * d ^ (-(1/2000 : ℝ))) +
            d ^ (-A) * d ^ (2 : ℝ) * d ^ (-(1/2000 : ℝ))) := by ring
      _ ≤ 4 * (2*(11/5000)) * 2000 * (K1 * d ^ (1 + 1/250 : ℝ) + K2 * d ^ (1 + 1/250 : ℝ) +
            d ^ (1 + 1/250 : ℝ)) := by gcongr
      _ = _ := by ring
  have h1 : Cns * d ^ (1 + 2*(11/5000 : ℝ) - 1/100000) ≤ Cns * d ^ (1 + 1/250 : ℝ) := by gcongr
  have h3 : Ccap * d ^ (1.005 : ℝ) ≤ Ccap * d ^ (1 + 1/250 : ℝ) := by gcongr
  linarith

/-- The non-separated weight is nonnegative. -/
theorem m_nonneg {y z d : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hd : 0 < d) :
    0 ≤ (if z = y then 1 else min 1 (d ^ (-(1/100000 : ℝ)) * y / (z - y))) := by
  split_ifs with h
  · norm_num
  · have : 0 < z - y := sub_pos.mpr (lt_of_le_of_ne hyz (Ne.symm h))
    exact le_min zero_le_one (by positivity)

/-- A power of a comparable coupling: `λ_b^a ≤ 2 λ^a` when `λ_b ≤ 2 λ` and `0 ≤ a ≤ 1`. -/
theorem rpow_two_le {lb d a : ℝ} (hlb0 : 0 ≤ lb) (hlb : lb ≤ 2 * d) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    lb ^ a ≤ 2 * d ^ a := by
  have hd : 0 ≤ d := by linarith
  calc lb ^ a ≤ (2 * d) ^ a := Real.rpow_le_rpow hlb0 hlb ha0
    _ = 2 ^ a * d ^ a := Real.mul_rpow (by norm_num) hd
    _ ≤ 2 * d ^ a := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1

/-- The ceiling ratio `6 m_S/n ≤ 6 (1 + 2 C_a) λ^(κ_S)`. -/
theorem r_le {n d lb Ca : ℝ} (hn : 0 < n) (hd : 0 < d) (hlb0 : 0 ≤ lb) (hlb : lb ≤ 2 * d)
    (hCa : 0 ≤ Ca) (hinv : n⁻¹ ≤ Ca * lb ^ (23/1000 : ℝ)) :
    6 * (⌈n * d ^ (23/1000 : ℝ)⌉₊ : ℝ) / n ≤ 6 * (1 + 2 * Ca) * d ^ (23/1000 : ℝ) := by
  have hc : (⌈n * d ^ (23/1000 : ℝ)⌉₊ : ℝ) ≤ n * d ^ (23/1000 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hl : lb ^ (23/1000 : ℝ) ≤ 2 * d ^ (23/1000 : ℝ) := rpow_two_le hlb0 hlb (by norm_num) (by norm_num)
  rw [div_le_iff₀ hn]
  have h1 : 1 ≤ n * (Ca * lb ^ (23/1000 : ℝ)) := by
    rw [← mul_inv_cancel₀ hn.ne']
    gcongr
  have h2 : n * (Ca * lb ^ (23/1000 : ℝ)) ≤ n * (Ca * (2 * d ^ (23/1000 : ℝ))) := by gcongr
  nlinarith

/-- From the relative window error: `ζ ≤ 2 ζ_b λ^(-4κ)`. -/
theorem zeta_le {ζ ζb ε h d : ℝ} (hζ : 0 < ζ) (hd : 0 < d) (hε : ε ≤ 1/2)
    (habs : |ζb / (ζ * Real.exp (-2 * h)) - 1| ≤ ε)
    (hh : h ≤ 2 * (11/5000) * Real.log (1 / d)) :
    ζ ≤ 2 * ζb * d ^ (-(4 * (11/5000 : ℝ))) := by
  have hE : 0 < ζ * Real.exp (-2 * h) := by positivity
  have h1 : 1/2 ≤ ζb / (ζ * Real.exp (-2 * h)) := by
    have := (abs_le.mp habs).1
    linarith
  rw [le_div_iff₀ hE] at h1
  have he : Real.exp (2 * h) ≤ d ^ (-(4 * (11/5000 : ℝ))) := by
    rw [Real.rpow_def_of_pos hd, Real.exp_le_exp]
    rw [one_div, Real.log_inv] at hh
    nlinarith
  have hexp : Real.exp (-2 * h) * Real.exp (2 * h) = 1 := by
    rw [← Real.exp_add]; simp
  calc ζ = ζ * Real.exp (-2 * h) * Real.exp (2 * h) := by rw [mul_assoc, hexp, mul_one]
    _ ≤ 2 * ζb * Real.exp (2 * h) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ 2 * ζb * d ^ (-(4 * (11/5000 : ℝ))) := by
        have : 0 ≤ ζb := by nlinarith [Real.exp_pos (-2 * h)]
        gcongr

/-- From the relative window error: `G_b ≥ (c/2) λ^θ`. -/
theorem G_le {G Gb ε c P : ℝ} (hG : 0 < G) (hcG : c * P ≤ G) (hε : ε ≤ 1/2)
    (habs : |Gb / G - 1| ≤ ε) : c / 2 * P ≤ Gb := by
  have h1 : 1/2 ≤ Gb / G := by
    have := (abs_le.mp habs).1
    linarith
  rw [le_div_iff₀ hG] at h1
  linarith

/-- The window error is small: `C_w λ log(1/λ) ≤ 1/2` for `λ ≤ 1/(16 C_w²)`. -/
theorem eps_le {Cw d : ℝ} (hCw : 0 < Cw) (hd : 0 < d) (hd1 : d ≤ 1 / (16 * Cw ^ 2)) :
    Cw * d * Real.log (1 / d) ≤ 1/2 := by
  have hlg : Real.log (1 / d) ≤ 2 * d ^ (-(1/2 : ℝ)) := by
    have h := Real.log_le_rpow_div (x := 1 / d) (by positivity) (by norm_num : (0 : ℝ) < 1/2)
    rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at h
    rw [one_div]
    linarith
  have hsq : d ^ (1/2 : ℝ) ≤ 1 / (4 * Cw) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    calc d ≤ 1 / (16 * Cw ^ 2) := hd1
      _ = (1 / (4 * Cw)) ^ 2 := by field_simp; ring
  have hdd : d * d ^ (-(1/2 : ℝ)) = d ^ (1/2 : ℝ) := by
    have h := Real.rpow_add hd 1 (-(1/2))
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  calc Cw * d * Real.log (1 / d) ≤ Cw * d * (2 * d ^ (-(1/2 : ℝ))) := by gcongr
    _ = 2 * Cw * (d * d ^ (-(1/2 : ℝ))) := by ring
    _ = 2 * Cw * d ^ (1/2 : ℝ) := by rw [hdd]
    _ ≤ 2 * Cw * (1 / (4 * Cw)) := by gcongr
    _ = 1/2 := by field_simp; ring

/-- The main source term: `U ≤ K₂ λ^(e₂)`, `e₂ = (1 - 5κ_S - ι₀) + (1 - ι₁) - 3θ`. -/
theorem U_total_le {Rb c4 c d θ Cpz CI : ℝ} {pYZ IJ : ℝ≥0∞} (hc4 : 0 < c4) (hc : 0 < c)
    (hd : 0 < d) (hCpz : 0 ≤ Cpz)
    (hR : Rb ≤ 96 / (c4 * (c / 2 * d ^ θ) ^ 3) * d ^ (1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ)))
    (hp : pYZ ≤ ENNReal.ofReal (Cpz * d ^ (1 - 1/500 : ℝ))) (hI : IJ ≤ ENNReal.ofReal CI) :
    ENNReal.ofReal Rb * pYZ * IJ ≤
      ENNReal.ofReal (96 / (c4 * (c / 2) ^ 3) * Cpz * CI *
        d ^ ((1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ)) + (1 - 1/500) - 3 * θ)) := by
  have hpow : (c / 2 * d ^ θ) ^ 3 = (c / 2) ^ 3 * d ^ (3 * θ) := by
    rw [mul_pow, ← Real.rpow_natCast (d ^ θ), ← Real.rpow_mul hd.le]
    congr 2
    push_cast
    ring
  have hexp : d ^ (1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ)) * d ^ (1 - 1/500 : ℝ) / d ^ (3 * θ) =
      d ^ ((1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ)) + (1 - 1/500) - 3 * θ) := by
    rw [← Real.rpow_add hd, ← Real.rpow_sub hd]
  calc ENNReal.ofReal Rb * pYZ * IJ
      ≤ ENNReal.ofReal (96 / (c4 * (c / 2 * d ^ θ) ^ 3) *
          d ^ (1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ))) *
        ENNReal.ofReal (Cpz * d ^ (1 - 1/500 : ℝ)) * ENNReal.ofReal CI := by
        gcongr
    _ = ENNReal.ofReal (96 / (c4 * (c / 2 * d ^ θ) ^ 3) *
          d ^ (1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ)) * (Cpz * d ^ (1 - 1/500 : ℝ)) * CI) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        congr 1
        rw [← hexp, hpow]
        have : 0 < d ^ (3 * θ) := by positivity
        field_simp

/-- The non-separated contribution: `R₆ C_n Q = K₁ λ^(e₁)`. -/
theorem RCQ_le {Ca Cns d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    6 * (1 + 2 * Ca) * d ^ (23/1000 : ℝ) * (Cns * d ^ (1 - 1/500 : ℝ)) *
        (2 * d ^ (-(1/100000 : ℝ)) * (x * d ^ (2 * (11/5000 : ℝ))) / x) ≤
      6 * (1 + 2 * Ca) * Cns * 2 * d ^ (23/1000 + (1 - 1/500) + -(1/100000) + 2 * (11/5000) : ℝ) := by
  apply le_of_eq
  rw [Real.rpow_add hd, Real.rpow_add hd, Real.rpow_add hd]
  field_simp

/-- Collecting the three contributions after the cap removal. -/
theorem collect {d Cns Ccap K1 K2 e1 e2 : ℝ} {X ns hb : ℝ≥0∞} (hd : 0 < d) (hd1 : d ≤ 1)
    (hCns : 0 ≤ Cns) (hCcap : 0 ≤ Ccap) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (he1 : 1 + 1/250 + 1/2000 + (2*(3/2000) + 2*(4*(11/5000) + 3*(1/100000))) ≤ e1)
    (he2 : 1 + 1/250 + 1/2000 + (2*(3/2000) + 2*(4*(11/5000) + 3*(1/100000))) ≤ e2)
    (hX : X ≤ ns + ENNReal.ofReal (4 * d ^ (-2*(3/2000 : ℝ) - 2*(4*(11/5000 : ℝ) + 3*(1/100000)))) *
      hb + ENNReal.ofReal (Ccap * d ^ (1.005 : ℝ)))
    (hns : ns ≤ ENNReal.ofReal (Cns * d ^ (1 + 2*(11/5000 : ℝ) - 1/100000)))
    (hh : hb ≤ ENNReal.ofReal ((K1 * d ^ e1 + K2 * d ^ e2 + d ^ (2 : ℝ)) *
      (2*(11/5000) * Real.log (1 / d)))) :
    X ≤ ENNReal.ofReal ((Cns + 4 * (2*(11/5000)) * 2000 * (K1 + K2 + 1) + Ccap) *
      d ^ (1 + 1/250 : ℝ)) := by
  have hlg0 : 0 ≤ Real.log (1 / d) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hd).mpr hd1)
  refine hX.trans ?_
  calc _ ≤ ENNReal.ofReal (Cns * d ^ (1 + 2*(11/5000 : ℝ) - 1/100000)) +
        ENNReal.ofReal (4 * d ^ (-2*(3/2000 : ℝ) - 2*(4*(11/5000 : ℝ) + 3*(1/100000)))) *
          ENNReal.ofReal ((K1 * d ^ e1 + K2 * d ^ e2 + d ^ (2 : ℝ)) *
            (2*(11/5000) * Real.log (1 / d))) + ENNReal.ofReal (Ccap * d ^ (1.005 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal (Cns * d ^ (1 + 2*(11/5000 : ℝ) - 1/100000) +
        4 * d ^ (-2*(3/2000 : ℝ) - 2*(4*(11/5000 : ℝ) + 3*(1/100000))) *
          ((K1 * d ^ e1 + K2 * d ^ e2 + d ^ (2 : ℝ)) * (2*(11/5000) * Real.log (1 / d))) +
        Ccap * d ^ (1.005 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (final_real hd hd1 hCns hCcap hK1 hK2 he1 he2)

/-- The pair bracket of `Y²` is the joint count of `mergeRate³`. -/
theorem pair_le_total {L : ℕ} {βy β : ℝ≥0} (hyb : βy ≤ β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) :
    rootBracket L β (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      (∫⁻ p, (∑' B : {B : Set (Fin 6 → ℤ) //
          B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
        (cluster (fun e => p.1 e || p.2 e) 0).encard * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          mergeRate L (cluster (fun e => p.1 e || p.2 e) 0) B ^ 3) /
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)
      ∂(percolationMeasure L βy).prod (percolationMeasure L (β - βy))) /
      ENNReal.ofReal (flowG L β ^ 3 * chiReal L β ^ 4) := by
  refine le_of_eq ((tail_eq hyb hβ hG hχ (fun A B =>
    (mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2)).symm.trans ?_)
  congr 1
  refine lintegral_congr fun p => ?_
  congr 1
  refine tsum_congr fun B' => ?_
  have hw0 : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have k2 : ∀ A B : Set (Fin 6 → ℤ),
      (mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2 *
        ENNReal.ofReal (flowG L β * chiReal L β) ^ 2 = mergeRate L A B ^ 2 := fun A B => by
    rw [← mul_pow, ENNReal.div_mul_cancel hw0 ENNReal.ofReal_ne_top]
  rw [mul_assoc _ ((mergeRate L _ _ / _) ^ 2), k2]
  ring

/-- The cluster number `n_b` is positive, and its inverse is bounded by the window input. -/
theorem n_bound {G χ j b Ca lb R : ℝ} (hG : 0 < G) (hχ : 0 < χ) (hj : 0 < j) (hb : 0 < b)
    (hR : 0 ≤ R) (hnb : (G * χ / (j / (Real.exp (b * j) - 1)))⁻¹ + (R * G * χ)⁻¹ ≤
      Ca * lb ^ (23/1000 : ℝ)) :
    0 < G * χ / (j / (Real.exp (b * j) - 1)) ∧
      (G * χ / (j / (Real.exp (b * j) - 1)))⁻¹ ≤ Ca * lb ^ (23/1000 : ℝ) := by
  have h1 := Real.add_one_le_exp (b * j)
  have h2 : 0 < b * j := by positivity
  have : 0 < Real.exp (b * j) - 1 := by linarith only [h1, h2]
  refine ⟨by positivity, le_trans (le_add_of_nonneg_right (by positivity)) hnb⟩

/-- Smallness of the coupling from the entry scale. -/
theorem small_lam {c₀ j Cw : ℝ} (hc₀ : 0 < c₀) (hj : j < min (c₀ / (16 * Cw ^ 2)) c₀) :
    c₀⁻¹ * j ≤ 1 / (16 * Cw ^ 2) ∧ c₀⁻¹ * j ≤ 1 := by
  have h := lt_min_iff.mp hj
  constructor
  · rw [inv_mul_le_iff₀ hc₀, mul_one_div]; exact h.1.le
  · rw [inv_mul_le_iff₀ hc₀, mul_one]; exact h.2.le

end Aux3V2

end Z6
