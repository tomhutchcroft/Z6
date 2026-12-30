module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux2
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.DyadicSpatialRowRateOfInputsAux

/-!
# Gains of the entry kernel and scalar bounds

Also the `L^q` norm of the transform from its `q`-th moment and the absorption of logarithms into
small powers.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2568

theorem rpow_le_one_add {z a : ℝ} (hz : 0 ≤ z) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    z ^ a ≤ 1 + z := by
  by_cases h : z ≤ 1
  · linarith [Real.rpow_le_one hz h ha0]
  · have h' : 1 ≤ z := (not_le.1 h).le
    calc z ^ a ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h' ha1
      _ = z := Real.rpow_one z
      _ ≤ 1 + z := by linarith

/-- Logarithms are absorbed by small negative powers. -/
theorem logpow_le {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    Real.log (1 / d) ^ n ≤ ((n + 1) / η) ^ n * d ^ (-η) := by
  have hl0 : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  set η' := η / (n + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  have h := Real.log_le_rpow_div (x := 1 / d) (by positivity) hη'0
  have h' : Real.log (1 / d) ≤ (n + 1) / η * d ^ (-η') := by
    rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at h
    calc Real.log (1 / d) ≤ d ^ (-η') / η' := by simpa [one_div] using h
      _ = (n + 1) / η * d ^ (-η') := by rw [hη']; field_simp
  have hdη : d ^ (-η' * n) ≤ d ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by
      rw [hη']
      have : η / (n + 1) * n ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      linarith)
  calc Real.log (1 / d) ^ n ≤ ((n + 1) / η * d ^ (-η')) ^ n := pow_le_pow_left₀ hl0 h' n
    _ = ((n + 1) / η) ^ n * d ^ (-η' * n) := by
        rw [mul_pow, ← Real.rpow_natCast (d ^ (-η')), ← Real.rpow_mul hd.le]
    _ ≤ ((n + 1) / η) ^ n * d ^ (-η) := mul_le_mul_of_nonneg_left hdη (by positivity)

/-- The `L^q` norm of the transform from its `q`-th moment. -/
theorem eLpNorm_phi_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {q X : ℝ} (hq : 0 < q) (hi : Integrable (fun θ => phi L β θ ^ q) (nuMeasure L β))
    (hle : ∫ θ, phi L β θ ^ q ∂nuMeasure L β ≤ X) :
    eLpNorm (phi L β) (ENNReal.ofReal q) (nuMeasure L β) ≤ ENNReal.ofReal (X ^ (1 / q)) := by
  have hm := (Auxiliary214.continuous_phi hβ).aestronglyMeasurable (μ := nuMeasure L β)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) (by simp) hm,
    ENNReal.toReal_ofReal hq.le]
  have h0 : ∀ θ, 0 ≤ phi L β θ ^ q := fun θ => Real.rpow_nonneg (Auxiliary2102.phi_nonneg' hβ θ) _
  have heq : ∫⁻ θ, ‖phi L β θ‖ₑ ^ q ∂nuMeasure L β =
      ENNReal.ofReal (∫ θ, phi L β θ ^ q ∂nuMeasure L β) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0)]
    refine lintegral_congr fun θ => ?_
    rw [Real.eNorm_of_nonneg (Auxiliary2102.phi_nonneg' hβ θ),
      ENNReal.ofReal_rpow_of_nonneg (Auxiliary2102.phi_nonneg' hβ θ) hq.le]
  rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg h0) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg h0) hle (by positivity))

theorem atom_real {ξ χ d Cx x : ℝ} (hξ : 0 < ξ) (hχ : 0 < χ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hCx : 1 ≤ Cx) (hξχ : ξ ^ 2 / χ ≤ Cx / d) (hχd : d ^ (-60 : ℝ) ≤ χ)
    (hx2 : x < 1) (hκ : 25 ≤ 60 * (3 * x - 2)) :
    ξ ^ (6 * (1 - x)) * χ⁻¹ ≤ Cx * d ^ (24 : ℝ) := by
  set a := 3 * (1 - x) with ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hq0 : 0 ≤ ξ ^ 2 / χ := by positivity
  have e1 : ξ ^ (6 * (1 - x)) = (ξ ^ 2 / χ) ^ a * χ ^ a := by
    rw [← Real.mul_rpow hq0 hχ.le, div_mul_cancel₀ _ hχ.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul hξ.le]
    congr 1; rw [ha]; push_cast; ring
  have e2 : χ ^ a * χ⁻¹ = χ ^ (a - 1) := by
    rw [Real.rpow_sub hχ, Real.rpow_one, div_eq_mul_inv]
  have h1 : (ξ ^ 2 / χ) ^ a ≤ Cx / d := by
    have hCd : 1 ≤ Cx / d := by rw [le_div_iff₀ hd]; linarith
    calc (ξ ^ 2 / χ) ^ a ≤ (Cx / d) ^ a := Real.rpow_le_rpow hq0 hξχ ha0
      _ ≤ (Cx / d) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCd ha1
      _ = Cx / d := Real.rpow_one _
  have h2 : χ ^ (a - 1) ≤ d ^ (60 * (1 - a)) := by
    calc χ ^ (a - 1) ≤ (d ^ (-60 : ℝ)) ^ (a - 1) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd _) hχd (by linarith)
      _ = d ^ (60 * (1 - a)) := by rw [← Real.rpow_mul hd.le]; congr 1; ring
  calc ξ ^ (6 * (1 - x)) * χ⁻¹ = (ξ ^ 2 / χ) ^ a * χ ^ (a - 1) := by
        rw [e1, mul_assoc, e2]
    _ ≤ Cx / d * d ^ (60 * (1 - a)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hχ.le _) (by positivity)
    _ = Cx * d ^ (60 * (1 - a) - 1) := by rw [Real.rpow_sub hd, Real.rpow_one]; ring
    _ ≤ Cx * d ^ (24 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 ?_)
          (by linarith)
        rw [ha]; linarith

/-- The scaled norm of the entry kernel at an exponent `1/x ∈ (1, 3/2)`. -/
theorem e0_gain {L : ℕ} (hL : 1 ≤ L) {β b : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hbβ : b ≤ β) (hb2 : (b : ℝ) ≤ 2) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hχb : chiReal L b = d ^ (48 : ℝ) * chiReal L β)
    (hξ : 0 < corrLength L β) {Cx Y : ℝ} (hCx : 1 ≤ Cx) (hY : 0 ≤ Y)
    (hξχ : corrLength L β ^ 2 / chiReal L β ≤ Cx / d) (hχd : d ^ (-60 : ℝ) ≤ chiReal L β)
    (hW : latticeWeakNorm L β (3 / 2) (smoothF L β) ^ 3 ≤ ENNReal.ofReal Y) {x : ℝ}
    (hx2 : x < 1) (hκ : 25 ≤ 60 * (3 * x - 2)) :
    scaledNorm L β (ENNReal.ofReal x⁻¹) (fun z => 2 * d ^ (48 : ℝ) * normalizedTwoPoint L b z) ≤
      ENNReal.ofReal (2 * (Cx * d ^ (24 : ℝ)) +
        weakConst x⁻¹ * 4 * d ^ (48 * (3 * x - 2)) * (1 + 4 * Y ^ (1 / 3 : ℝ))) := by
  have hx0 : 0 < x := by linarith
  have hp1 : 1 < x⁻¹ := (one_lt_inv₀ hx0).2 hx2
  have hp2 : x⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ hx0 (by norm_num)]; norm_num; linarith
  have hc : 0 < d ^ (48 : ℝ) := Real.rpow_pos_of_pos hd _
  have hχ : 0 < chiReal L β := Auxiliary2525.chiReal_pos' hβ
  have h := entry_norm hL hβ hb hbβ hb2 hc hχb hξ hp1 hp2
  simp only [div_inv_eq_mul, one_mul] at h
  refine h.trans ?_
  have hwc := weakConst_nonneg hp1 hp2
  have hκ0 : 0 ≤ 3 * x - 2 := by linarith
  have hκ1 : 3 * x - 2 ≤ 1 := by linarith
  have hwN : latticeWeakNorm L β (3 / 2) (smoothF L β) ≤ ENNReal.ofReal (Y ^ (1 / 3 : ℝ)) :=
    Auxiliary2525.le_of_pow_three_le hY hW
  have hY3 : 0 ≤ Y ^ (1 / 3 : ℝ) := Real.rpow_nonneg hY _
  have t1 : ENNReal.ofReal (2 * (corrLength L β ^ (6 * (1 - x)) * (chiReal L β)⁻¹)) ≤
      ENNReal.ofReal (2 * (Cx * d ^ (24 : ℝ))) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact atom_real hξ hχ hd hd1 hCx hξχ hχd hx2 hκ
  have t2a : (4 * d ^ (48 : ℝ)) ^ (3 * x - 2) ≤ 4 * d ^ (48 * (3 * x - 2)) := by
    rw [Real.mul_rpow (by norm_num) hc.le, ← Real.rpow_mul hd.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (4 : ℝ) ^ (3 * x - 2) ≤ 4 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
      _ = 4 := Real.rpow_one 4
  have t2b : (ENNReal.ofReal 4 * latticeWeakNorm L β (3 / 2) (smoothF L β)) ^ (3 - 3 * x) ≤
      ENNReal.ofReal (1 + 4 * Y ^ (1 / 3 : ℝ)) := by
    calc (ENNReal.ofReal 4 * latticeWeakNorm L β (3 / 2) (smoothF L β)) ^ (3 - 3 * x)
        ≤ (ENNReal.ofReal 4 * ENNReal.ofReal (Y ^ (1 / 3 : ℝ))) ^ (3 - 3 * x) :=
          ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hwN) (by linarith)
      _ = ENNReal.ofReal ((4 * Y ^ (1 / 3 : ℝ)) ^ (3 - 3 * x)) := by
          rw [← ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
      _ ≤ ENNReal.ofReal (1 + 4 * Y ^ (1 / 3 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (rpow_le_one_add (by positivity) (by linarith) (by linarith))
  calc ENNReal.ofReal (2 * (corrLength L β ^ (6 * (1 - x)) * (chiReal L β)⁻¹)) +
        ENNReal.ofReal (weakConst x⁻¹ * (4 * d ^ (48 : ℝ)) ^ (3 * x - 2)) *
          (ENNReal.ofReal 4 * latticeWeakNorm L β (3 / 2) (smoothF L β)) ^ (3 - 3 * x)
      ≤ ENNReal.ofReal (2 * (Cx * d ^ (24 : ℝ))) +
        ENNReal.ofReal (weakConst x⁻¹ * (4 * d ^ (48 * (3 * x - 2)))) *
          ENNReal.ofReal (1 + 4 * Y ^ (1 / 3 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal (2 * (Cx * d ^ (24 : ℝ)) +
        weakConst x⁻¹ * 4 * d ^ (48 * (3 * x - 2)) * (1 + 4 * Y ^ (1 / 3 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; ring

end Auxiliary2568

end Z6

/-!
# Collection of the powers of `λ` for the entry and exceptional rows

Real inequalities only: the gain `G` of the special kernel is at most a constant times `log(1/λ)⁴
λ^(24 - ε/2)`, and the size bound `C_T ‖φ‖² U² F G` of the rows is at most a constant times `λ^(22
- 13ε/16)`.
-/

public section

namespace Z6

namespace Auxiliary2568

/-- The gain of the special kernel. -/
theorem G_le {d ε' ρ P' Cx Wc CLF Cps AU : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hℓ : 1 ≤ Real.log (1 / d)) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hρ : ρ = ε' / 288)
    (hP' : ρ * P' = 30) (hCx : 0 ≤ Cx) (hWc : 0 ≤ Wc) (hCLF : 0 ≤ CLF) (hCps : 0 ≤ Cps)
    (hAU : 0 ≤ AU) :
    2 * (Cx * d ^ (24 : ℝ)) + Wc * 4 * d ^ (24 - 144 * ρ) *
        (1 + 4 * (CLF * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 3 : ℝ)) +
      (1 + 2 * Cps) * d ^ (4 * ρ * P') + (2 * Cps * d ^ P') ^ ρ * (AU / d) ≤
    (2 * Cx + 4 * Wc * (5 + 8 * CLF) + (1 + 2 * Cps) + (1 + 2 * Cps) * AU) *
      Real.log (1 / d) ^ 4 * d ^ (24 - ε' / 2) := by
  set ℓ := Real.log (1 / d) with hℓdef
  set D := d ^ (24 - ε' / 2) with hD
  have hD0 : 0 ≤ D := Real.rpow_nonneg hd.le _
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hℓ4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
  have hP'0 : 0 ≤ P' := by
    by_contra h; push Not at h
    have : ρ * P' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0 h.le
    linarith
  have e24 : d ^ (24 : ℝ) ≤ D := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have e144 : d ^ (24 - 144 * ρ) = D := by rw [hD, hρ]; congr 1; ring
  have e120 : d ^ (4 * ρ * P') ≤ D :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by nlinarith)
  have e29 : (2 * Cps * d ^ P') ^ ρ * (AU / d) ≤ (1 + 2 * Cps) * AU * D := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le,
      mul_comm P' ρ, hP']
    have h1 : (2 * Cps) ^ ρ ≤ 1 + 2 * Cps := rpow_le_one_add (by positivity) hρ0 (by
      rw [hρ]; linarith)
    have h2 : d ^ (30 : ℝ) / d ≤ D := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hd]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
    calc (2 * Cps) ^ ρ * d ^ (30 : ℝ) * (AU / d) = (2 * Cps) ^ ρ * AU * (d ^ (30 : ℝ) / d) := by
          ring
      _ ≤ (1 + 2 * Cps) * AU * D := by gcongr
  have hY : (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ) ≤ (1 + 2 * CLF) * ℓ ^ 4 := by
    refine (rpow_le_one_add (by positivity) (by norm_num) (by norm_num)).trans ?_
    nlinarith
  have t2 : Wc * 4 * D * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ)) ≤
      4 * Wc * (5 + 8 * CLF) * ℓ ^ 4 * D := by
    have : 1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ) ≤ (5 + 8 * CLF) * ℓ ^ 4 := by nlinarith
    calc Wc * 4 * D * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ))
        ≤ Wc * 4 * D * ((5 + 8 * CLF) * ℓ ^ 4) := by gcongr
      _ = 4 * Wc * (5 + 8 * CLF) * ℓ ^ 4 * D := by ring
  rw [e144]
  have hsum : 2 * (Cx * d ^ (24 : ℝ)) ≤ 2 * Cx * ℓ ^ 4 * D := by
    calc 2 * (Cx * d ^ (24 : ℝ)) ≤ 2 * (Cx * D) := by gcongr
      _ ≤ 2 * Cx * ℓ ^ 4 * D := by nlinarith [mul_nonneg hCx hD0]
  have h3 : (1 + 2 * Cps) * d ^ (4 * ρ * P') ≤ (1 + 2 * Cps) * ℓ ^ 4 * D := by
    calc (1 + 2 * Cps) * d ^ (4 * ρ * P') ≤ (1 + 2 * Cps) * D := by gcongr
      _ ≤ (1 + 2 * Cps) * ℓ ^ 4 * D := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 1 + 2 * Cps) hD0]
  have h4 : (1 + 2 * Cps) * AU * D ≤ (1 + 2 * Cps) * AU * ℓ ^ 4 * D := by
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1 + 2 * Cps) hAU) hD0]
  nlinarith [t2, hsum, h3, h4, e29]

/-- The final collection of the powers of `λ`. -/
theorem final_real {d ε' CT Φb U F G AΦ AU AF AG : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hε'0 : 0 < ε') (hCT : 0 ≤ CT) (hΦ0 : 0 ≤ Φb) (hΦ : Φb ≤ AΦ * Real.log (1 / d) ^ 4)
    (hU : U = AU / d) (hAU : 0 ≤ AU) (hF0 : 0 ≤ F) (hF : F ≤ AF * d ^ (-(ε' / 16)))
    (hG0 : 0 ≤ G) (hG : G ≤ AG * Real.log (1 / d) ^ 4 * d ^ (24 - ε' / 2)) (hAΦ' : 0 ≤ AΦ)
    (hAF' : 0 ≤ AF) (hAG' : 0 ≤ AG) :
    CT * Φb * (U * U * F * G) ≤
      CT * AΦ * AU ^ 2 * AF * AG * (36 / ε') ^ 8 * d ^ (22 - 13 * ε' / 16) := by
  set ℓ := Real.log (1 / d) with hℓdef
  have hl0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hl8 := logpow_le hd hd1 (η := ε' / 4) (by positivity) 8
  rw [← hℓdef] at hl8
  have e36 : (((8 : ℕ) : ℝ) + 1) / (ε' / 4) = 36 / ε' := by field_simp; norm_num
  rw [e36] at hl8
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hAΦ : 0 ≤ AΦ * ℓ ^ 4 := hΦ0.trans hΦ
  have hAF : 0 ≤ AF * d ^ (-(ε' / 16)) := hF0.trans hF
  have hAG : 0 ≤ AG * ℓ ^ 4 * d ^ (24 - ε' / 2) := hG0.trans hG
  have hpow : d ^ (-(ε' / 4)) * (d ^ (-(ε' / 16)) * d ^ (24 - ε' / 2) / d ^ 2) =
      d ^ (22 - 13 * ε' / 16) := by
    rw [← Real.rpow_add hd, ← Real.rpow_natCast, ← Real.rpow_sub hd, ← Real.rpow_add hd]
    congr 1; push_cast; ring
  calc CT * Φb * (U * U * F * G)
      ≤ CT * (AΦ * ℓ ^ 4) * (U * U * (AF * d ^ (-(ε' / 16))) *
          (AG * ℓ ^ 4 * d ^ (24 - ε' / 2))) := by gcongr
    _ = CT * AΦ * (U * d) ^ 2 * AF * AG * ℓ ^ 8 *
          (d ^ (-(ε' / 16)) * d ^ (24 - ε' / 2) / d ^ 2) := by
        field_simp
    _ ≤ CT * AΦ * (U * d) ^ 2 * AF * AG * ((36 / ε') ^ 8 * d ^ (-(ε' / 4))) *
          (d ^ (-(ε' / 16)) * d ^ (24 - ε' / 2) / d ^ 2) := by
        gcongr
    _ = CT * AΦ * AU ^ 2 * AF * AG * (36 / ε') ^ 8 * d ^ (22 - 13 * ε' / 16) := by
        rw [← hpow, hU, div_mul_cancel₀ _ hd.ne']
        ring

end Auxiliary2568

end Z6
