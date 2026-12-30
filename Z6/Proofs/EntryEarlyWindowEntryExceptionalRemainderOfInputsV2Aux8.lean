module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux7
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux9
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux2
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux4
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux6
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux5
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Concentration.FirstEdge
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Model.CriticalFinite

/-! The scale bound `ξ²/χ ≤ ‖μ‖_(3/2)`, the integrated exceptional error, the integrating factor and
the measurability of the error, the gain of the exceptional kernel by interpolation between
exponents one and two, and the final collection of the powers of `λ`.

Real inequalities only: the gain `G` of the special kernel is at most a constant times `log(1/λ)⁴
λ^(24 - ε/2)`, and the size bound `C_T ‖φ‖² U² F G` of the rows is at most a constant times `λ^(22
- 13ε/16)`. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2630

/-- The integrated exceptional error is at most twice the error kernel of the input. -/
theorem lint_err_le {x₀ χ : ℝ} (hχ : 0 < χ) (hx : x₀ ≤ χ) {E e : ℝ → ℝ}
    (hE : ∀ s ∈ Set.Icc x₀ χ, 1 ≤ E s) (he : ∀ s ∈ Set.Icc x₀ χ, 0 ≤ e s)
    (hint : IntervalIntegrable (fun s => E s * e s) volume x₀ χ) :
    ∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (2 * e s / χ) ≤
      ENNReal.ofReal (2 * (χ⁻¹ * ∫ s in x₀..χ, E s * e s)) := by
  have h := Auxiliary2525.arm_lintegral_le hχ hx (fun s => 2 * (E s * e s)) (fun s => 2 * e s / χ)
    (hint.const_mul 2) (fun s hs => by have := he s hs; have := hE s hs; positivity)
    (fun s hs => div_le_div_of_nonneg_right (by nlinarith [hE s hs, he s hs]) hχ.le)
    (le_of_eq (intervalIntegral.integral_const_mul 2 _))
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

/-- The gain of the exceptional kernel by interpolation between exponents one and two. -/
theorem gain_err (L : ℕ) (β : ℝ≥0) (μ eT : (Fin 6 → ℤ) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμs : Summable μ) (hμm : ∑' x, μ x ≤ 1) (heT : ∀ x, 0 ≤ eT x) {X : ℝ} (hX : 0 ≤ X)
    (h2 : scaledNorm L β 2 (fun w => 2 * eT w) ≤ ENNReal.ofReal X) {x : ℝ} (hx1 : 1 / 2 < x)
    (hx2 : x < 1) :
    scaledNorm L β (ENNReal.ofReal x⁻¹) (fun w => min (μ w) (2 * eT w)) ≤
      ENNReal.ofReal (X ^ (2 * (1 - x))) := by
  have hx0 : 0 < x := by linarith
  set f : (Fin 6 → ℤ) → ℝ := fun w => min (μ w) (2 * eT w) with hf
  have hf0 : ∀ w, 0 ≤ f w := fun w => le_min (hμ0 w) (by linarith [heT w])
  have hfμ : ∀ w, f w ≤ μ w := fun w => min_le_left _ _
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hfμ hμs
  have h1 : scaledNorm L β 1 f ≤ ENNReal.ofReal 1 :=
    sn_one_le L β hf0 hfs ((Summable.tsum_le_tsum hfμ hfs hμs).trans hμm)
  have h2' : scaledNorm L β 2 f ^ 2 ≤ ENNReal.ofReal (X ^ 2) := by
    rw [ENNReal.ofReal_pow hX]
    exact pow_le_pow_left₀ bot_le
      ((sn_mono' L β 2 hf0 (fun w => min_le_right _ _)).trans h2) 2
  have hp1 : 1 < x⁻¹ := (one_lt_inv₀ hx0).2 hx2
  have hp2 : x⁻¹ < 2 := by rw [inv_lt_comm₀ hx0 (by norm_num)]; linarith
  refine (Auxiliary2479.scaledNorm_interp L β f zero_le_one (sq_nonneg X) hp1 hp2 h1 h2').trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Real.one_rpow, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hX, ← Real.rpow_mul hX]
  congr 1
  field_simp
  ring

/-- The scalar real bound of the gain of the exceptional kernel. -/
theorem gain_err_real {C d P y ρ : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) (hP : 0 ≤ P)
    (hy0 : 4 * ρ ≤ y) (hy1 : y ≤ 1) (hρ : 0 ≤ ρ) :
    (C * d ^ P) ^ y ≤ (1 + C) * d ^ (4 * ρ * P) := by
  have hy : 0 ≤ y := by linarith
  rw [Real.mul_rpow hC (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le]
  exact mul_le_mul (rpow_le_one_add hC hy hy1)
    (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by nlinarith)) (Real.rpow_nonneg hd.le _)
    (by linarith)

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

/-! ### The crude bound of `μ` in the scaled `3/2` norm -/

/-- The constant of the crude bound of `μ` in the scaled `3/2` norm. -/
noncomputable def muConst (CX k : ℝ) : ℝ :=
  CX + 18 * (3 + 3 / 2 * k ^ (3 / 2 : ℝ) * (3 * Real.log CX + 15))

theorem muConst_ge {CX k : ℝ} (hCX : 1 ≤ CX) (hk : 0 ≤ k) : 1 ≤ muConst CX k := by
  have h1 := Real.log_nonneg hCX
  have h2 : 0 ≤ 3 / 2 * k ^ (3 / 2 : ℝ) * (3 * Real.log CX + 15) :=
    mul_nonneg (by positivity) (by linarith)
  unfold muConst
  linarith

/-- The crude bound `‖μ‖_(3/2) ≲ 1/j` at an intensity with `ξ²/χ ≲ 1/j`, `β ≤ 2`, a bounded
weak `3/2` norm of `J * μ` and `log χ ≤ (1 + log(1/j))²`: first-edge Minkowski and the
layer cake of `J * μ`. -/
theorem mu_threeHalves_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hβ2 : (β : ℝ) ≤ 2) (hd1 : entryJ L ≤ 1)
    (hH : 1 ≤ Real.log (1 / entryJ L)) {CX k : ℝ} (hCX : 1 ≤ CX) (hk : 0 ≤ k)
    (hξχ : corrLength L β ^ 2 / chiReal L β ≤ CX / entryJ L)
    (hK : latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ≤ ENNReal.ofReal k)
    (hχs : Real.log (chiReal L β) ≤ (1 + Real.log (1 / entryJ L)) ^ 2) :
    scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ≤
      ENNReal.ofReal (2 * muConst CX k / entryJ L / 2) := by
  have hd : 0 < entryJ L := entryJ_pos hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ1 : 1 ≤ chiReal L β := one_le_chiReal hβ'
  set d := entryJ L with hdd
  set H := Real.log (1 / d) with hHd
  set ξ := corrLength L β with hξd
  set χ := chiReal L β with hχd
  set F : (Fin 6 → ℤ) → ℝ := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
    with hFd
  have hχ : 0 < χ := by linarith
  have hJ0 := Bridge.interaction_nonneg L
  have hJs := Bridge.summable_interaction L
  have hJ1 := Auxiliary269.tsum_interaction_eq_one hL
  have hJle : ∀ y, interaction L y ≤ d := fun y => by
    rw [interaction_eq_ite]; split_ifs <;> linarith
  have hμ0 := normalizedTwoPoint_nonneg L β
  have hμs := summable_normalizedTwoPoint hβ
  have hμ1 := tsum_normalizedTwoPoint hβ
  obtain ⟨hF0, hFs, hFsum, hFsup⟩ := conv_facts hJ0 hμ0 hJs hμs
  have hF1 : ∑' x, F x ≤ 1 := by
    show ∑' x, ∑' y, interaction L y * normalizedTwoPoint L β (x - y) ≤ 1
    rw [hFsum, hJ1, hμ1, one_mul]
  have hFj : ∀ x, F x ≤ d := fun x => by
    have := hFsup hJle x
    rwa [hμ1, mul_one] at this
  have hξ6 : 0 < ξ ^ 6 := by positivity
  set j' := max d (ξ ^ 6)⁻¹ with hj'
  have hFj' : ∀ x, F x ≤ j' := fun x => (hFj x).trans (le_max_left _ _)
  have hj1 : 1 ≤ ξ ^ 6 * j' := by
    calc (1 : ℝ) = ξ ^ 6 * (ξ ^ 6)⁻¹ := (mul_inv_cancel₀ hξ6.ne').symm
      _ ≤ ξ ^ 6 * j' := mul_le_mul_of_nonneg_left (le_max_right _ _) hξ6.le
  have hcube := scaled_cube_le hξ hF0 hFs hF1 hFj' hj1 hk hK
  -- the logarithm of the sup bound
  have hξ2 : ξ ^ 2 ≤ CX * χ / d := by
    have := (div_le_iff₀ hχ).1 hξχ
    calc ξ ^ 2 ≤ CX / d * χ := this
      _ = CX * χ / d := by ring
  set M := CX * χ / d with hM
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ hd]; nlinarith
  have hξ6M : ξ ^ 6 * j' ≤ M ^ 3 := by
    have h6 : ξ ^ 6 ≤ M ^ 3 := by
      calc ξ ^ 6 = (ξ ^ 2) ^ 3 := by ring
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hξ2 3
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
    rcases le_total d (ξ ^ 6)⁻¹ with h | h
    · rw [hj', max_eq_right h, mul_inv_cancel₀ hξ6.ne']; exact hM3
    · rw [hj', max_eq_left h]
      calc ξ ^ 6 * d ≤ M ^ 3 * 1 := mul_le_mul h6 hd1 hd.le (by positivity)
        _ = M ^ 3 := mul_one _
  have hlogd : Real.log d = -H := by rw [hHd, one_div, Real.log_inv, neg_neg]
  have hlogM : Real.log M = Real.log CX + Real.log χ + H := by
    rw [hM, Real.log_div (by positivity) hd.ne', Real.log_mul (by linarith) hχ.ne', hlogd]
    ring
  have hlogCX := Real.log_nonneg hCX
  have hH0 : 0 ≤ H := by linarith
  set T := (3 * Real.log CX + 15) * H ^ 2 with hT
  have hlogT : Real.log (ξ ^ 6 * j') ≤ T := by
    have h1 : Real.log (ξ ^ 6 * j') ≤ Real.log (M ^ 3) :=
      Real.log_le_log (by linarith) hξ6M
    rw [Real.log_pow, hlogM] at h1
    push_cast at h1
    rw [hT]
    nlinarith [mul_nonneg hlogCX (by nlinarith : (0 : ℝ) ≤ H ^ 2 - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ H - 1) (by linarith : (0 : ℝ) ≤ 12 * H + 3)]
  have hk32 : 0 ≤ k ^ (3 / 2 : ℝ) := Real.rpow_nonneg hk _
  have hT0 : 0 ≤ T := mul_nonneg (by linarith) (sq_nonneg _)
  set X := 3 + 3 / 2 * (k ^ (3 / 2 : ℝ) * T) with hX
  have hX1 : 1 ≤ X := by have := mul_nonneg hk32 hT0; linarith
  have hlog0 : 0 ≤ Real.log (ξ ^ 6 * j') := Real.log_nonneg hj1
  have hcube' : scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 ≤ ENNReal.ofReal (X ^ 3) := by
    refine hcube.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 3 + 3 / 2 * (k ^ (3 / 2 : ℝ) * Real.log (ξ ^ 6 * j')) ≤ X := by
      have := mul_le_mul_of_nonneg_left hlogT hk32
      rw [hX]; linarith
    have h0 : 0 ≤ 3 + 3 / 2 * (k ^ (3 / 2 : ℝ) * Real.log (ξ ^ 6 * j')) := by
      have := mul_nonneg hk32 hlog0; linarith
    calc _ ≤ X ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hFn : scaledNorm L β (ENNReal.ofReal (3 / 2)) F ≤ ENNReal.ofReal X := by
    have h := Auxiliary2525.le_of_pow_three_le (by positivity) hcube'
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
  -- first-edge Minkowski
  have hfe := scaled_first_edge_le L β (inv_nonneg.2 hχ.le) β.coe_nonneg hμ0
    (fun x => first_edge_bound L β x) (F := F)
  have hH2 : H ^ 2 ≤ 9 * d⁻¹ := by
    have h : H ^ 2 ≤ ((((2 : ℕ) : ℝ) + 1) / 1) ^ 2 * d ^ (-(1 : ℝ)) :=
      logpow_le hd hd1 one_pos 2
    rw [Real.rpow_neg_one] at h
    norm_num at h
    linarith
  calc scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β)
      ≤ ENNReal.ofReal (ξ ^ 2 * χ⁻¹) +
          ENNReal.ofReal β * scaledNorm L β (ENNReal.ofReal (3 / 2)) F := hfe
    _ ≤ ENNReal.ofReal (CX / d) + ENNReal.ofReal 2 * ENNReal.ofReal X := by
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul'
          (ENNReal.ofReal_le_ofReal hβ2) hFn)
        rw [← div_eq_mul_inv]; exact hξχ
    _ = ENNReal.ofReal (CX / d + 2 * X) := by
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (div_nonneg (by linarith) hd.le) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hK'0 : 0 ≤ 3 / 2 * k ^ (3 / 2 : ℝ) * (3 * Real.log CX + 15) :=
          mul_nonneg (by positivity) (by linarith)
        have hH1 : 1 ≤ H ^ 2 := one_le_pow₀ hH
        have hXle : X ≤ (3 + 3 / 2 * k ^ (3 / 2 : ℝ) * (3 * Real.log CX + 15)) * H ^ 2 := by
          rw [hX, hT]; nlinarith
        have hXd : X ≤ (3 + 3 / 2 * k ^ (3 / 2 : ℝ) * (3 * Real.log CX + 15)) * (9 * d⁻¹) :=
          hXle.trans (mul_le_mul_of_nonneg_left hH2 (by linarith))
        rw [show 2 * muConst CX k / d / 2 = muConst CX k / d by ring]
        unfold muConst
        rw [add_div]
        have e : 18 * (3 + 3 / 2 * k ^ (3 / 2 : ℝ) * (3 * Real.log CX + 15)) / d =
            2 * ((3 + 3 / 2 * k ^ (3 / 2 : ℝ) * (3 * Real.log CX + 15)) * (9 * d⁻¹)) := by
          field_simp; ring
        linarith

end Auxiliary2630

end Z6
