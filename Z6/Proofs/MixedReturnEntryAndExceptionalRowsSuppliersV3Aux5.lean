module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux2
public import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
public import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Kernel bounds on the three arms

On the stopped window the target's intensities are those of the positive-source decomposition, so
its factor and source are the decomposition's; every arm is then at most the normalized two-point
kernel, the entry arm at most twice the earlier kernel, and the error arm at most the integrated
error.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2525

/-- The interaction has mass at most one. -/
theorem tsum_ofReal_interaction_le {L : ℕ} (hL : 1 ≤ L) :
    ∑' x, ENNReal.ofReal (interaction L x) ≤ 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

/-- The arm bounds from the decomposition, for one triple `(A, x, y)`. -/
theorem arm_bounds {L : ℕ} {β b₀ : ℝ≥0} {χ x₀ : ℝ} (hχ : 0 < χ) (hx : x₀ ≤ χ)
    (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (E b : ℝ → ℝ) (fac src gg ee : ℝ → ℝ)
    (hint : IntervalIntegrable (fun s => E s * b s) volume x₀ χ)
    (hdec : (twoPointOff L β A x y).toReal =
      E x₀ * (twoPointOff L b₀ A x y).toReal + ∫ s in x₀..χ, E s * b s)
    (hE : ∀ s ∈ Set.Icc x₀ χ, 1 ≤ E s ∧ E s ≤ 2) (hb : ∀ s ∈ Set.Icc x₀ χ, 0 ≤ b s)
    (hfac : ∀ s ∈ Set.Icc x₀ χ, fac s = E s) (hsrc : ∀ s ∈ Set.Icc x₀ χ, src s = b s)
    (hg : ∀ s ∈ Set.Icc x₀ χ, 0 ≤ gg s) (he : ∀ s ∈ Set.Icc x₀ χ, 0 ≤ ee s)
    (hse : ∀ s ∈ Set.Icc x₀ χ, src s ≤ gg s + ee s) :
    ENNReal.ofReal (fac x₀ * (twoPointOff L b₀ A x y).toReal / χ) ≤
      min (2 * twoPoint L b₀ (y - x) / ENNReal.ofReal χ) (twoPoint L β (y - x) / ENNReal.ofReal χ) ∧
    (∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (fac s * src s * gg s / ((gg s + ee s) * χ))) ≤
      twoPoint L β (y - x) / ENNReal.ofReal χ ∧
    (∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (fac s * src s * ee s / ((gg s + ee s) * χ))) ≤
      twoPoint L β (y - x) / ENNReal.ofReal χ ∧
    (∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (fac s * src s * ee s / ((gg s + ee s) * χ))) ≤
      ∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (2 * ee s / χ) := by
  have hx0 : x₀ ∈ Set.Icc x₀ χ := ⟨le_rfl, hx⟩
  have hI : 0 ≤ ∫ s in x₀..χ, E s * b s := intervalIntegral.integral_nonneg hx fun s hs =>
    mul_nonneg (zero_le_one.trans (hE s hs).1) (hb s hs)
  have hτ0 := ENNReal.toReal_nonneg (a := twoPointOff L b₀ A x y)
  have hfac0 : fac x₀ = E x₀ := hfac x₀ hx0
  have hEτ : E x₀ * (twoPointOff L b₀ A x y).toReal ≤ (twoPointOff L β A x y).toReal := by
    rw [hdec]; linarith
  have hIle : ∫ s in x₀..χ, E s * b s ≤ (twoPointOff L β A x y).toReal := by
    rw [hdec]; nlinarith [(hE x₀ hx0).1]
  have hK1 := twoPointOff_div_le (L := L) β A x y hχ
  refine ⟨le_min ?_ ?_, ?_, ?_, ?_⟩
  · calc ENNReal.ofReal (fac x₀ * (twoPointOff L b₀ A x y).toReal / χ)
        ≤ ENNReal.ofReal (2 * ((twoPointOff L b₀ A x y).toReal / χ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hfac0, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hE x₀ hx0).2 hτ0) hχ.le
      _ = 2 * ENNReal.ofReal ((twoPointOff L b₀ A x y).toReal / χ) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ 2 * (twoPoint L b₀ (y - x) / ENNReal.ofReal χ) :=
          mul_le_mul' le_rfl (twoPointOff_div_le b₀ A x y hχ)
      _ = _ := by rw [mul_div_assoc]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hK1
    rw [hfac0]
    exact div_le_div_of_nonneg_right hEτ hχ.le
  · refine le_trans (arm_lintegral_le hχ hx (fun s => E s * b s) _ hint
      (fun s hs => mul_nonneg (zero_le_one.trans (hE s hs).1) (hb s hs)) (fun s hs => ?_)
      hIle) hK1
    rw [hfac s hs, hsrc s hs] at *
    exact (arm_integrand_le (zero_le_one.trans (hE s hs).1) (hE s hs).2 (hb s hs)
      (hsrc s hs ▸ hse s hs) (hg s hs) (he s hs) hχ).1
  · refine le_trans (arm_lintegral_le hχ hx (fun s => E s * b s) _ hint
      (fun s hs => mul_nonneg (zero_le_one.trans (hE s hs).1) (hb s hs)) (fun s hs => ?_)
      hIle) hK1
    rw [hfac s hs, hsrc s hs]
    exact (arm_integrand_le (zero_le_one.trans (hE s hs).1) (hE s hs).2 (hb s hs)
      (hsrc s hs ▸ hse s hs) (hg s hs) (he s hs) hχ).2.1
  · refine setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal ?_
    rw [hfac s hs, hsrc s hs]
    exact (arm_integrand_le (zero_le_one.trans (hE s hs).1) (hE s hs).2 (hb s hs)
      (hsrc s hs ▸ hse s hs) (hg s hs) (he s hs) hχ).2.2

end Auxiliary2525
end Z6
