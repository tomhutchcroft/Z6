module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux8
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux6
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux2
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux5
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux7
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux5
import Z6.Proofs.CommonBoundaryBulkArmNormsAux
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Evolution.MarkResidualAndKernelIdentities

/-! The scale bound `ξ²/χ ≤ ‖μ‖_(3/2)`, the integrated exceptional error, the integrating factor and
the measurability of the error, the gain of the exceptional kernel by interpolation between
exponents one and two, and the final collection of the powers of `λ`. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2568

/-- The value of `μ` at the origin bounds the scale: `ξ²/χ ≤ ‖μ‖_(3/2)`. -/
theorem xi_chi {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (corrLength L β ^ 2 / chiReal L β) ≤
      scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) := by
  rw [Auxiliary2525.scaledNorm_threeHalves_eq _ (normalizedTwoPoint_nonneg L β)]
  have hχ := Auxiliary2525.chiReal_pos' hβ
  have h0 : normalizedTwoPoint L β 0 = 1 / chiReal L β := by
    unfold normalizedTwoPoint
    rw [show twoPoint L β 0 = 1 by simp [twoPoint, mem_cluster_self]]
    simp
  have hle : ENNReal.ofReal (normalizedTwoPoint L β 0) ^ (3 / 2 : ℝ) ≤
      ∑' y, ENNReal.ofReal (normalizedTwoPoint L β y) ^ (3 / 2 : ℝ) :=
    le_tsum (fun y => ENNReal.ofReal (normalizedTwoPoint L β y) ^ (3 / 2 : ℝ)) 0
  have h2 : ENNReal.ofReal (1 / chiReal L β) ≤
      (∑' y, ENNReal.ofReal (normalizedTwoPoint L β y) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) := by
    calc ENNReal.ofReal (1 / chiReal L β)
        = (ENNReal.ofReal (normalizedTwoPoint L β 0) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) := by
          rw [← ENNReal.rpow_mul, h0]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow hle (by norm_num)
  calc ENNReal.ofReal (corrLength L β ^ 2 / chiReal L β)
      = ENNReal.ofReal (corrLength L β ^ (2 : ℝ)) * ENNReal.ofReal (1 / chiReal L β) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (corrLength_nonneg L β) _), Real.rpow_two]
        congr 1; ring
    _ ≤ _ := mul_le_mul' le_rfl h2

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

theorem continuousOn_factor' {x₀ x : ℝ} (hx : x₀ ≤ x) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume x₀ x) :
    ContinuousOn (fun s => Real.exp (∫ r in s..x, f r)) (Set.Icc x₀ x) := by
  have h := intervalIntegral.continuousOn_primitive_interval_left
    (μ := volume) (a := x₀) (b := x) (f := f)
    (by rw [Set.uIcc_of_le hx]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx).1 hf)
  rw [Set.uIcc_of_le hx] at h
  exact Real.continuous_exp.comp_continuousOn h

/-- An error whose product with a continuous positive factor is interval integrable is almost
everywhere measurable on the window. -/
theorem aemeasurable_of_factor' {x₀ x : ℝ} (hx : x₀ ≤ x) {E e : ℝ → ℝ}
    (hE : ContinuousOn E (Set.Icc x₀ x)) (hE0 : ∀ s ∈ Set.Icc x₀ x, 0 < E s)
    (hint : IntervalIntegrable (fun s => E s * e s) volume x₀ x) :
    AEMeasurable e (volume.restrict (Set.Icc x₀ x)) := by
  have h1 : AEMeasurable (fun s => E s * e s) (volume.restrict (Set.Icc x₀ x)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).1 hint).aemeasurable
  have h2 : AEMeasurable (fun s => (E s)⁻¹) (volume.restrict (Set.Icc x₀ x)) :=
    ((hE.inv₀ fun s hs => (hE0 s hs).ne').aestronglyMeasurable measurableSet_Icc).aemeasurable
  refine (h1.mul h2).congr ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs => ?_)
  have := (hE0 s hs).ne'
  simp only [Pi.mul_apply]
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
    exact pow_le_pow_left₀ zero_le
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

end Auxiliary2568

end Z6

/-!
# Constants, the entry mass and the rows of the entry and exceptional remainder

The constants of the target, the scaled mass of the entry kernel, the real inequalities of the
`6/5` norm, of the gain `G` and of the row sizes, and the bound on every entry or exceptional row
from the bounds on the three arms, the q-split, the late Fourier bounds and the rooted tree norm
at one stopped scale.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2568

/-- The kernel norm constant `U λ` of the rows. -/
noncomputable def cU (CX : ℝ) : ℝ := 2 * (1 + CX ^ (1 / 3 : ℝ))

/-- The weak-norm interpolation constants at the two gained exponents. -/
noncomputable def cW (ρ : ℝ) : ℝ := weakConst (1 - 2 * ρ)⁻¹ + weakConst (5 / 6 - ρ)⁻¹

/-- The constant of the gain. -/
noncomputable def cG (ρ CX CLF cSrc : ℝ) : ℝ :=
  2 * (1 + CX ^ (1 / 3 : ℝ)) + 4 * cW ρ * (5 + 8 * CLF) + (1 + 2 * cSrc) + (1 + 2 * cSrc) * cU CX

/-- The constant of the rows. -/
noncomputable def cRow (ε' ρ CX CLF Cp CT C₀ C₁ cSrc : ℝ) : ℝ :=
  CT * (1 + 2 * Cp) * cU CX ^ 2 * (C₀ + C₁) * cG ρ CX CLF cSrc * (36 / ε') ^ 8

/-- The constant of the `6/5` norm of the entry kernel. -/
noncomputable def cE (CX CLF : ℝ) : ℝ :=
  2 * (1 + CX ^ (1 / 3 : ℝ)) + 4 * weakConst (5 / 6 : ℝ)⁻¹ * (5 + 8 * CLF)

/-- The constant of the target. -/
noncomputable def cFin (ε' ρ CX CLF Cp CT C₀ C₁ cSrc : ℝ) : ℝ :=
  6 + cE CX CLF + cSrc + 27 * cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc

theorem cFin_eq (ε' ρ CX CLF Cp CT C₀ C₁ cSrc : ℝ) :
    cFin ε' ρ CX CLF Cp CT C₀ C₁ cSrc =
      6 + cE CX CLF + cSrc + 27 * cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc := by
  rw [cFin]

theorem cE_eq (CX CLF : ℝ) :
    cE CX CLF = 2 * (1 + CX ^ (1 / 3 : ℝ)) + 4 * weakConst (5 / 6 : ℝ)⁻¹ * (5 + 8 * CLF) := by
  rw [cE]

theorem cW_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) : 0 ≤ cW ρ :=
  add_nonneg (weakConst_nonneg ((one_lt_inv₀ (by linarith)).2 (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith))
    (weakConst_nonneg ((one_lt_inv₀ (by linarith)).2 (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith))

theorem cE_nonneg {CX CLF : ℝ} (hCX : 0 ≤ CX) (hCLF : 0 ≤ CLF) : 0 ≤ cE CX CLF := by
  have : 0 ≤ weakConst (5 / 6 : ℝ)⁻¹ := weakConst_nonneg (by norm_num) (by norm_num)
  unfold cE; positivity

theorem cU_two_le {CX : ℝ} (hCX : 0 ≤ CX) : 2 ≤ cU CX := by
  have := Real.rpow_nonneg hCX (1 / 3 : ℝ)
  unfold cU; linarith

theorem cG_nonneg {ρ CX CLF cSrc : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) (hCX : 0 ≤ CX)
    (hCLF : 0 ≤ CLF) (hcSrc : 0 ≤ cSrc) : 0 ≤ cG ρ CX CLF cSrc := by
  have := cW_nonneg hρ0 hρ1
  have : 0 ≤ cU CX := by linarith [cU_two_le hCX]
  unfold cG; positivity

theorem cRow_nonneg {ε' ρ CX CLF Cp CT C₀ C₁ cSrc : ℝ} (hε' : 0 < ε') (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 100) (hCX : 0 ≤ CX) (hCLF : 0 ≤ CLF) (hCp : 0 ≤ Cp) (hCT : 0 ≤ CT)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hcSrc : 0 ≤ cSrc) :
    0 ≤ cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc := by
  have := cG_nonneg hρ0 hρ1 hCX hCLF hcSrc
  unfold cRow; positivity

/-- First conjunct of the target: the entry kernel has scaled mass at most `C d^k`, for `C ≥ 2`. -/
theorem entry_kernel_mass {L : ℕ} (β : ℝ≥0) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {d C : ℝ} (hd : 0 ≤ d) (hC : 2 ≤ C) (k : ℝ) :
    scaledNorm L β 1 (fun z => 2 * d ^ k * normalizedTwoPoint L b z) ≤
      ENNReal.ofReal (C * d ^ k) := by
  have hc : 0 ≤ d ^ k := Real.rpow_nonneg hd k
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hμ0 : ∀ z, 0 ≤ normalizedTwoPoint L b z := fun z =>
    div_nonneg ENNReal.toReal_nonneg (chiReal_pos hb').le
  have hsum := summable_normalizedTwoPoint hb
  have hnn : ∀ z, 0 ≤ 2 * d ^ k * normalizedTwoPoint L b z := fun z =>
    mul_nonneg (by positivity) (hμ0 z)
  have h1 : scaledNorm L β 1 (fun z => 2 * d ^ k * normalizedTwoPoint L b z) ≤
      ENNReal.ofReal (2 * d ^ k) := by
    unfold scaledNorm
    rw [eLpNorm_one_eq_lintegral_eNorm, lintegral_count]
    simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    have he : ∀ z, ‖2 * d ^ k * normalizedTwoPoint L b z‖ₑ =
        ENNReal.ofReal (2 * d ^ k * normalizedTwoPoint L b z) := fun z =>
      (Real.eNorm_of_nonneg (hnn z))
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left (2 * d ^ k)), tsum_mul_left,
      tsum_normalizedTwoPoint hb, mul_one]
    exact (measurable_of_countable _).aestronglyMeasurable
  exact h1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

/-- The real inequality of the `6/5` norm of the entry kernel. -/
theorem conj2_real {C CX CLF ℓ D w : ℝ} (hCX : 0 ≤ CX) (hCLF : 0 ≤ CLF) (hw : 0 ≤ w)
    (hD : 0 ≤ D) (hℓ : 1 ≤ ℓ) (hC4 : 4 ≤ C)
    (hCE : 2 * (1 + CX ^ (1 / 3 : ℝ)) + 4 * w * (5 + 8 * CLF) ≤ C) :
    2 * ((1 + CX ^ (1 / 3 : ℝ)) * D) + w * 4 * D * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ)) ≤
      C * ℓ ^ C * D := by
  have hl4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
  have hY0 : 0 ≤ CLF * (1 + ℓ ^ 4) := by positivity
  have hY3 : (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ) ≤ (1 + 2 * CLF) * ℓ ^ 4 := by
    refine (rpow_le_one_add hY0 (by norm_num) (by norm_num)).trans ?_
    nlinarith
  have hCX3 : 0 ≤ CX ^ (1 / 3 : ℝ) := Real.rpow_nonneg hCX _
  have hlC : ℓ ^ 4 ≤ ℓ ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hℓ (by push_cast; linarith)
  have h1 : 1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ) ≤ (5 + 8 * CLF) * ℓ ^ 4 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ w * 4 * D)
  have h3 : (1 + CX ^ (1 / 3 : ℝ)) * D ≤ (1 + CX ^ (1 / 3 : ℝ)) * D * ℓ ^ 4 :=
    le_mul_of_one_le_right (by positivity) hl4
  have h4 : (2 * (1 + CX ^ (1 / 3 : ℝ)) + 4 * w * (5 + 8 * CLF)) * ℓ ^ 4 * D ≤ C * ℓ ^ C * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul hCE hlC (by positivity) (by linarith)) hD
  nlinarith

/-- The gain of the entry kernel is at most the gain `G`. -/
theorem e0_le_G {Cx D24 w Wc dx dρ Y3 T3 T4 : ℝ} (hw : w ≤ Wc) (hw0 : 0 ≤ w) (hdx : dx ≤ dρ)
    (hdx0 : 0 ≤ dx) (hY : 0 ≤ Y3) (hT3 : 0 ≤ T3) (hT4 : 0 ≤ T4) :
    2 * (Cx * D24) + w * 4 * dx * (1 + 4 * Y3) ≤
      2 * (Cx * D24) + Wc * 4 * dρ * (1 + 4 * Y3) + T3 + T4 := by
  have h1 : w * 4 * dx ≤ Wc * 4 * dρ := mul_le_mul (by linarith) hdx hdx0 (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + 4 * Y3)
  linarith

theorem le_sum_three {a T1 T2 T3 T4 : ℝ} (h : a ≤ T3) (h1 : 0 ≤ T1) (h2 : 0 ≤ T2)
    (h4 : 0 ≤ T4) : a ≤ T1 + T2 + T3 + T4 := by linarith

theorem le_sum_four {a T1 T2 T3 T4 : ℝ} (h : a ≤ T4) (h1 : 0 ≤ T1) (h2 : 0 ≤ T2)
    (h3 : 0 ≤ T3) : a ≤ T1 + T2 + T3 + T4 := by linarith

/-- The tree factor `‖φ‖_q²` in real form. -/
theorem phi_bound {ℓ Cp ρ : ℝ} (hCp : 0 ≤ Cp) (hℓ : 1 ≤ ℓ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) :
    ((Cp * (1 + ℓ ^ 4)) ^ (1 / (2 * (2 / 3 - ρ)⁻¹))) ^ 2 ≤ (1 + 2 * Cp) * ℓ ^ 4 := by
  have hl4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
  have hX0 : 0 ≤ Cp * (1 + ℓ ^ 4) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
  have he : 1 / (2 * (2 / 3 - ρ)⁻¹) * ((2 : ℕ) : ℝ) = 2 / 3 - ρ := by
    rw [one_div, mul_inv, inv_inv]; push_cast; ring
  rw [he]
  refine (rpow_le_one_add hX0 (by linarith) (by linarith)).trans ?_
  nlinarith

/-- The size of the rows in real form. -/
theorem rows_real {d ℓ ε' ρ P' CX CLF Cp CT C₀ C₁ cSrc Φb G : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hℓd : ℓ = Real.log (1 / d)) (hℓ : 1 ≤ ℓ) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hρ : ρ = ε' / 288) (hP' : ρ * P' = 30) (hCX : 0 ≤ CX) (hCLF : 0 ≤ CLF) (hCp : 0 ≤ Cp)
    (hCT : 0 ≤ CT) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hcSrc : 0 ≤ cSrc) (hΦ0 : 0 ≤ Φb)
    (hΦb : Φb ≤ (1 + 2 * Cp) * ℓ ^ 4)
    (hGd : G = 2 * ((1 + CX ^ (1 / 3 : ℝ)) * d ^ (24 : ℝ)) +
      cW ρ * 4 * d ^ (24 - 144 * ρ) * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ)) +
      (1 + 2 * cSrc) * d ^ (4 * ρ * P') + (2 * cSrc * d ^ P') ^ ρ * (cU CX / d)) :
    CT * Φb * (cU CX / d * (cU CX / d) *
      (C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ)) * G) ≤
      cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc * d ^ (22 - 13 * ε' / 16) := by
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 / 100 := by rw [hρ]; linarith
  have hcW0 := cW_nonneg hρ0 hρ1
  have hcU0 : 0 ≤ cU CX := by linarith [cU_two_le hCX]
  have hcG0 := cG_nonneg hρ0 hρ1 hCX hCLF hcSrc
  have hP'0 : 0 ≤ P' := by
    by_contra h
    have : ρ * P' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0.le (not_le.1 h).le
    linarith
  have hF0 : 0 ≤ C₀ * d ^ (-(ε' / 2) / 8) := mul_nonneg hC₀ (Real.rpow_nonneg hd.le _)
  have hF1 : 0 ≤ C₁ * d ^ (7 / 100 : ℝ) := mul_nonneg hC₁ (Real.rpow_nonneg hd.le _)
  have hF : C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ) ≤
      (C₀ + C₁) * d ^ (-(ε' / 16)) := by
    have e1 : d ^ (-(ε' / 2) / 8) = d ^ (-(ε' / 16)) := by congr 1; ring
    have e2 : d ^ (7 / 100 : ℝ) ≤ d ^ (-(ε' / 16)) :=
      Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
    rw [e1]
    nlinarith
  have hG0 : 0 ≤ G := by rw [hGd]; positivity
  have hGle : G ≤ cG ρ CX CLF cSrc * Real.log (1 / d) ^ 4 * d ^ (24 - ε' / 2) := by
    have h := G_le hd hd1 (hℓd ▸ hℓ) hε'0 hε'1 hρ hP'
      (by positivity : 0 ≤ 1 + CX ^ (1 / 3 : ℝ)) hcW0 hCLF hcSrc hcU0
    rw [← hℓd, ← hGd] at h
    rw [← hℓd]
    exact h
  have hΦb' : Φb ≤ (1 + 2 * Cp) * Real.log (1 / d) ^ 4 := by rw [← hℓd]; exact hΦb
  have := final_real hd hd1 hε'0 hCT hΦ0 hΦb' rfl hcU0 (add_nonneg hF0 hF1) hF hG0 hGle
    (by linarith) (add_nonneg hC₀ hC₁) hcG0
  unfold cRow
  exact this

/-- The two size statements of the target from the bound on each row. -/
theorem final_sums {size : Fin 3 → Fin 3 → Fin 3 → ℝ≥0∞} {X C d ε ε' : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) (hε'0 : 0 < ε') (hε'ε : ε' ≤ ε) (hε'1 : ε' ≤ 1) (hX0 : 0 ≤ X)
    (hXC : 27 * X ≤ C)
    (hS : ∀ t i j : Fin 3, ¬(t = 1 ∧ i = 1 ∧ j = 1) →
      size t i j ≤ ENNReal.ofReal (X * d ^ (22 - 13 * ε' / 16))) :
    (∀ t i j, t = 0 ∨ i = 0 ∨ j = 0 →
      size t i j ≤ ENNReal.ofReal (C * d ^ ((48 : ℝ) / 2 - 2 - ε))) ∧
    (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3) := by
  refine ⟨fun t i j h => ?_, ?_⟩
  · have htij : ¬(t = 1 ∧ i = 1 ∧ j = 1) := by
      rintro ⟨rfl, rfl, rfl⟩
      revert h; decide
    refine (hS t i j htij).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : d ^ (22 - 13 * ε' / 16) ≤ d ^ ((48 : ℝ) / 2 - 2 - ε) :=
      Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
    exact mul_le_mul (by linarith) hpow (Real.rpow_nonneg hd.le _) (by linarith)
  · have hsum : (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤
        ∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          ENNReal.ofReal (X * d ^ (22 - 13 * ε' / 16)) := by
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · exact zero_le
      · exact hS t i j h
    refine hsum.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    have h3 : ∀ Y : ℝ, (3 : ℝ≥0∞) * (3 * (3 * ENNReal.ofReal Y)) = ENNReal.ofReal (27 * Y) := by
      intro Y
      rw [show (27 : ℝ) * Y = 3 * (3 * (3 * Y)) by ring, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [h3]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : d ^ (22 - 13 * ε' / 16) ≤ d ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
    rw [← mul_assoc, ← Real.rpow_natCast d 3, Nat.cast_ofNat]
    exact mul_le_mul hXC hpow (Real.rpow_nonneg hd.le _) (by linarith)

/-- The entry and exceptional rows, from the bounds on the three arms. -/
theorem rows_part {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ' : 0 < corrLength L β)
    {ε ε' ρ P' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hε'ε : ε' ≤ ε) (hρ : ρ = ε' / 288)
    (hP' : ρ * P' = 30)
    {d ℓ : ℝ} (hd' : 0 < d) (hd1' : d ≤ 1) (hℓd : ℓ = Real.log (1 / d)) (hℓ' : 1 ≤ ℓ)
    {CX CLF Cp CT C₀ C₁ cSrc C : ℝ} (hCX : 0 ≤ CX) (hCLF : 0 ≤ CLF) (hCp : 0 ≤ Cp)
    (hCT : 0 ≤ CT) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hcSrc : 0 < cSrc)
    (hCR : 27 * cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc ≤ C)
    (arm : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (e₀ : (Fin 6 → ℤ) → ℝ) (eT : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ)
    (he0 : ∀ x, 0 ≤ e₀ x) (he2 : ∀ x, e₀ x ≤ 2 * normalizedTwoPoint L β x)
    (heev : ∀ x, e₀ (-x) = e₀ x) (heT : ∀ A x y, 0 ≤ eT A x y)
    (harm0 : ∀ A x y, arm 0 A x y ≤ ENNReal.ofReal (e₀ (y - x)))
    (harm1 : ∀ A x y, arm 1 A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)))
    (harm2 : ∀ A x y, arm 2 A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)))
    (harm2' : ∀ A x y, arm 2 A x y ≤ ENNReal.ofReal (2 * eT A x y))
    (hμb : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ≤
      ENNReal.ofReal ((1 + CX ^ (1 / 3 : ℝ)) / d))
    (hgainE : ∀ x : ℝ, x < 1 → 25 ≤ 60 * (3 * x - 2) →
      scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤
        ENNReal.ofReal (2 * ((1 + CX ^ (1 / 3 : ℝ)) * d ^ (24 : ℝ)) +
          weakConst x⁻¹ * 4 * d ^ (48 * (3 * x - 2)) *
            (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ))))
    (h2eT : ∀ A a, scaledNorm L β 2 (fun w => 2 * eT A a w) ≤
      ENNReal.ofReal (2 * cSrc * d ^ P'))
    (hφi : Integrable (fun θ => phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β))
    (hφ' : (∫ θ, phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹) ∂nuMeasure L β) ≤ Cp * (1 + ℓ ^ 4))
    (htr : ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β)) ^ 2 *
            scaledNorm L β (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹ / 2)) (fun x => (g x).toReal))
    (q₀ q₁ : (Fin 6 → ℤ) → ℝ)
    (hqx : ∀ x, 0 ≤ q₀ x ∧ 0 ≤ q₁ x ∧ markedKernel L β x = q₀ x + q₁ x)
    (hq3 : scaledNorm L β 3 q₀ ≤ ENNReal.ofReal (C₀ * d ^ (-(ε' / 2) / 8)))
    (hq2 : scaledNorm L β 2 q₁ ≤ ENNReal.ofReal (C₁ * d ^ (7 / 100 : ℝ))) :
    let smoothed (i : Fin 3) (x : Fin 6 → ℤ) :=
      ∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x-z)
    let Φ (i j : Fin 3) (x : Fin 6 → ℤ) := ENNReal.ofReal (corrLength L β ^ 6) * smoothed i x *
      ∑' z, smoothed j z * ENNReal.ofReal (markedKernel L β (x-z))
    let row (t i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
      sourceRowRate L β (arm t) (Φ i j) p.1 p.2
    let size (t i j : Fin 3) :=
      (∫⁻ p, (row t i j p) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1/100 : ℝ)
    (∀ t i j, t = 0 ∨ i = 0 ∨ j = 0 →
      size t i j ≤ ENNReal.ofReal (C * d ^ ((48 : ℝ) / 2 - 2 - ε))) ∧
    (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3) := by
  intro smoothed Φ row size
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 / 100 := by rw [hρ]; linarith
  have hP'0 : 0 ≤ P' := by
    by_contra h
    have : ρ * P' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0.le (not_le.1 h).le
    linarith
  have hcW0 := cW_nonneg hρ0 hρ1
  have hcU2 := cU_two_le hCX
  have hcR0 := cRow_nonneg hε'0 hρ0 hρ1 hCX hCLF hCp hCT hC₀ hC₁ hcSrc.le
  have hCX3 : 0 ≤ CX ^ (1 / 3 : ℝ) := Real.rpow_nonneg hCX _
  have hY0 : 0 ≤ CLF * (1 + ℓ ^ 4) := by positivity
  have hY30 : 0 ≤ (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hY0 _
  obtain ⟨Ke, hKed⟩ : ∃ Ke : ℝ, Ke = 2 * cSrc * d ^ P' / corrLength L β ^ (3 : ℝ) := ⟨_, rfl⟩
  have hdP' : 0 ≤ d ^ P' := Real.rpow_nonneg hd'.le _
  have hKe0 : 0 ≤ Ke := by rw [hKed]; positivity
  have hKl2 : ∀ A a, (∑' y, ENNReal.ofReal (2 * eT A a y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal Ke := fun A a => by
    rw [hKed]
    exact Auxiliary2525.l2_of_scaled hξ' (fun y => 2 * eT A a y)
      (fun y => mul_nonneg (by norm_num) (heT A a y)) (h2eT A a)
  have hKξ : Ke * corrLength L β ^ 3 = 2 * cSrc * d ^ P' := by
    rw [hKed, ← Real.rpow_natCast, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity)]
  -- the gain `G`
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = 2 * ((1 + CX ^ (1 / 3 : ℝ)) * d ^ (24 : ℝ)) +
      cW ρ * 4 * d ^ (24 - 144 * ρ) * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ)) +
      (1 + 2 * cSrc) * d ^ (4 * ρ * P') + (2 * cSrc * d ^ P') ^ ρ * (cU CX / d) := ⟨_, rfl⟩
  have hT1 : 0 ≤ 2 * ((1 + CX ^ (1 / 3 : ℝ)) * d ^ (24 : ℝ)) := by positivity
  have hT2 : 0 ≤ cW ρ * 4 * d ^ (24 - 144 * ρ) * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ)) := by
    positivity
  have hT3 : 0 ≤ (1 + 2 * cSrc) * d ^ (4 * ρ * P') := by positivity
  have hcU0 : 0 ≤ cU CX := by linarith
  have hT4 : 0 ≤ (2 * cSrc * d ^ P') ^ ρ * (cU CX / d) := by positivity
  have hG0 : 0 ≤ G := by rw [hGd]; positivity
  have hgain0 : ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤ ENNReal.ofReal G := by
    have key : ∀ x : ℝ, x < 1 → 25 ≤ 60 * (3 * x - 2) → weakConst x⁻¹ ≤ cW ρ →
        24 - 144 * ρ ≤ 48 * (3 * x - 2) → 0 ≤ weakConst x⁻¹ →
        scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤ ENNReal.ofReal G := by
      intro x hx2 hκ hwx hex hw0
      refine (hgainE x hx2 hκ).trans (ENNReal.ofReal_le_ofReal ?_)
      have hdx : d ^ (48 * (3 * x - 2)) ≤ d ^ (24 - 144 * ρ) :=
        Real.rpow_le_rpow_of_exponent_ge hd' hd1' hex
      rw [hGd]
      exact e0_le_G hwx hw0 hdx (Real.rpow_nonneg hd'.le _) hY30 hT3 hT4
    have hw1 : 0 ≤ weakConst (1 - 2 * ρ)⁻¹ := weakConst_nonneg
      ((one_lt_inv₀ (by linarith)).2 (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith)
    have hw2 : 0 ≤ weakConst (5 / 6 - ρ)⁻¹ := weakConst_nonneg
      ((one_lt_inv₀ (by linarith)).2 (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith)
    rintro x (rfl | rfl)
    · exact key _ (by linarith) (by linarith) (by unfold cW; linarith) (by linarith) hw1
    · exact key _ (by linarith) (by linarith) (by unfold cW; linarith) (by linarith) hw2
  have hgain2 : ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹)
        (fun w => min (normalizedTwoPoint L β w) (2 * eT ∅ 0 w)) ≤ ENNReal.ofReal G := by
    have key : ∀ x : ℝ, 1 / 2 < x → x < 1 → 4 * ρ ≤ 2 * (1 - x) → 2 * (1 - x) ≤ 1 →
        scaledNorm L β (ENNReal.ofReal x⁻¹)
          (fun w => min (normalizedTwoPoint L β w) (2 * eT ∅ 0 w)) ≤ ENNReal.ofReal G := by
      intro x hx1 hx2 hy0 hy1
      refine (gain_err L β (normalizedTwoPoint L β) (eT ∅ 0) (normalizedTwoPoint_nonneg L β)
        (summable_normalizedTwoPoint hβ) (tsum_normalizedTwoPoint hβ).le (heT ∅ 0)
        (by positivity) (h2eT ∅ 0) hx1 hx2).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hGd]
      exact le_sum_three (gain_err_real (C := 2 * cSrc) (by positivity) hd' hd1' hP'0 hy0 hy1
        hρ0.le) hT1 hT2 hT4
    rintro x (rfl | rfl)
    · exact key _ (by linarith) (by linarith) (by linarith) (by linarith)
    · exact key _ (by linarith) (by linarith) (by linarith) (by linarith)
  have hKG : (Ke * corrLength L β ^ 3) ^ ρ * (cU CX / d) ≤ G := by
    rw [hKξ, hGd]; exact le_sum_four le_rfl hT1 hT2 hT3
  have hμU : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ≤
      ENNReal.ofReal (cU CX / d / 2) := by
    refine hμb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold cU; ring
  have hU2 : 2 ≤ cU CX / d := by
    rw [le_div_iff₀ hd']
    calc 2 * d ≤ 2 * 1 := by linarith
      _ ≤ cU CX := by linarith
  -- the tree norm of `φ`
  have htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) *
          eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (2 / 3 - ρ)⁻¹) (fun x => (g' x).toReal) := by
    intro g' hg'
    have h := htr g' hg'
    rwa [show 2 * (2 / 3 - ρ)⁻¹ / 2 = (2 / 3 - ρ)⁻¹ by ring] at h
  have hq3' : (0 : ℝ) < 2 * (2 / 3 - ρ)⁻¹ := by
    have : 0 < 2 / 3 - ρ := by linarith
    positivity
  have hFφ := eLpNorm_phi_le hβ hq3' hφi hφ'
  obtain ⟨Φb, hΦbd⟩ : ∃ Φb : ℝ,
      Φb = ((Cp * (1 + ℓ ^ 4)) ^ (1 / (2 * (2 / 3 - ρ)⁻¹))) ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ Cp * (1 + ℓ ^ 4) := by positivity
  have hΦ0 : 0 ≤ Φb := by rw [hΦbd]; positivity
  have hΦle : eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β) ^ 2 ≤
      ENNReal.ofReal Φb := by
    rw [hΦbd, ENNReal.ofReal_pow (Real.rpow_nonneg hX0 _)]
    exact pow_le_pow_left₀ zero_le hFφ 2
  have hΦb : Φb ≤ (1 + 2 * Cp) * ℓ ^ 4 := by rw [hΦbd]; exact phi_bound hCp hℓ' hρ0 hρ1
  have hS : ∀ t i j : Fin 3, ¬(t = 1 ∧ i = 1 ∧ j = 1) →
      size t i j ≤ ENNReal.ofReal (cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc *
        d ^ (22 - 13 * ε' / 16)) := by
    intro t i j htij
    have hr := rows hL hβ hξ' arm e₀ (normalizedTwoPoint L β) eT
      (normalizedTwoPoint_nonneg L β) (Auxiliary2110.normalizedTwoPoint_le_one' hβ)
      (summable_normalizedTwoPoint hβ) (tsum_normalizedTwoPoint hβ).le
      (normalizedTwoPoint_neg L β) he0 he2 heev
      heT harm0 harm1 harm2 harm2' hρ0 hρ1 hU2 hG0 hKe0
      (mul_nonneg hC₀ (Real.rpow_nonneg hd'.le _)) (mul_nonneg hC₁ (Real.rpow_nonneg hd'.le _))
      hCT hμU hgain0 hgain2 hKl2 hKG
      (markedKernel L β) q₀ q₁ (fun x => (hqx x).1) (fun x => (hqx x).2.1)
      (fun x => (hqx x).2.2) (Auxiliary426.marked_le_one hβ) hq3 hq2 _ htree t i j htij
    refine hr.trans ?_
    calc ENNReal.ofReal CT *
          eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β) ^ 2 *
          ENNReal.ofReal (cU CX / d * (cU CX / d) *
            (C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ)) * G)
        ≤ ENNReal.ofReal CT * ENNReal.ofReal Φb *
          ENNReal.ofReal (cU CX / d * (cU CX / d) *
            (C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ)) * G) := by
          gcongr
      _ = ENNReal.ofReal (CT * Φb * (cU CX / d * (cU CX / d) *
            (C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ)) * G)) := by
          rw [← ENNReal.ofReal_mul hCT, ← ENNReal.ofReal_mul (mul_nonneg hCT hΦ0)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (rows_real hd' hd1' hℓd hℓ' hε'0 hε'1 hρ hP' hCX
          hCLF hCp hCT hC₀ hC₁ hcSrc.le hΦ0 hΦb hGd)
  exact final_sums hd' hd1' hε'0 hε'ε hε'1 hcR0 hCR hS

end Auxiliary2568

end Z6
