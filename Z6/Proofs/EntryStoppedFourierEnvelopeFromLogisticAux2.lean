module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Assembly.PhiBounds
import Z6.Bridge.Critical

/-!
# Auxiliary lemmas for the stopped Fourier envelope

Decay of `j R^4`, the bound `|Jhat| ≤ 1`, the time derivative of the flow time, and the derivative
of the reciprocal of `phi`.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary616

private theorem decay (n : ℕ) :
    Tendsto (fun L => entryJ L * Real.log (rangeCount L) ^ n) atTop (𝓝 0) := by
  refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    tendsto_log_rangeCount).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hr : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL
  simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hr, entryJ, mul_comm]

theorem tendsto_mul_entryJ_entryR_pow_four (C : ℝ) :
    Tendsto (fun L => C * (entryJ L * entryR L ^ 4)) atTop (𝓝 0) := by
  have h := ((((decay 0).add ((decay 1).const_mul 4)).add ((decay 2).const_mul 6)).add
    ((decay 3).const_mul 4)).add (decay 4)
  have h2 := h.const_mul C
  simp only [mul_zero, add_zero] at h2
  refine h2.congr fun L => ?_
  rw [entryR_eq]
  ring

theorem norm_Jhat_le_one {L : ℕ} (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    ‖∑' z : Fin 6 → ℤ, (interaction L z : ℂ) * mFourier z θ‖ ≤ 1 := by
  have hs : Summable (interaction L) := Bridge.summable_interaction L
  have hterm : ∀ z, ‖(interaction L z : ℂ) * mFourier z θ‖ ≤ interaction L z := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L z)]
    have h1 : ‖mFourier z θ‖ ≤ 1 := by
      calc ‖mFourier z θ‖ ≤ ‖mFourier z‖ := ContinuousMap.norm_coe_le_norm _ θ
        _ = 1 := mFourier_norm
    have h0 := Bridge.interaction_nonneg L z
    nlinarith
  have hsn : Summable fun z => ‖(interaction L z : ℂ) * mFourier z θ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs
  calc ‖∑' z : Fin 6 → ℤ, (interaction L z : ℂ) * mFourier z θ‖
      ≤ ∑' z, ‖(interaction L z : ℂ) * mFourier z θ‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' z, interaction L z := hsn.tsum_le_tsum hterm hs
    _ = 1 := Auxiliary269.tsum_interaction_eq_one hL

theorem re_Jhat_le_one {L : ℕ} (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    (∑' z : Fin 6 → ℤ, (interaction L z : ℂ) * mFourier z θ).re ≤ 1 :=
  (Complex.re_le_norm _).trans (norm_Jhat_le_one hL θ)

theorem neg_one_le_re_Jhat {L : ℕ} (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    -1 ≤ (∑' z : Fin 6 → ℤ, (interaction L z : ℂ) * mFourier z θ).re := by
  have := (Complex.abs_re_le_norm (∑' z : Fin 6 → ℤ, (interaction L z : ℂ) * mFourier z θ)).trans
    (norm_Jhat_le_one hL θ)
  linarith [neg_abs_le (∑' z : Fin 6 → ℤ, (interaction L z : ℂ) * mFourier z θ).re]

/-- `∂_β t = G χ` as a genuine derivative on the carrier. -/
theorem hasDerivAt_flowTime {L : ℕ} {x : ℝ} (hx0 : 0 < x)
    (hx : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
  have hd := (Auxiliary269.analyticOnNhd_chiReal L x ⟨hx0, hx⟩).differentiableAt.hasDerivAt
  have hpos := chiReal_pos hx
  have h := hd.log hpos.ne'
  have e : flowG L x * chiReal L x = deriv (chiReal L) x / chiReal L x := by
    rw [flowG_eq_deriv L hx0]
    field_simp
  rw [e]
  exact h

/-- The reciprocal of a function with differentiable logarithm. -/
theorem hasDerivAt_inv_of_log {φ : ℝ → ℝ} {x : ℝ} (hpos : ∀ᶠ y in 𝓝 x, 0 < φ y)
    (hd : DifferentiableAt ℝ (fun y => Real.log (φ y)) x) :
    HasDerivAt (fun y => (φ y)⁻¹) (-(deriv (fun y => Real.log (φ y)) x) * (φ x)⁻¹) x := by
  have h1 := (hd.hasDerivAt.neg).exp
  have hx : 0 < φ x := hpos.self_of_nhds
  have h2 : (fun y => (φ y)⁻¹) =ᶠ[𝓝 x] fun y => Real.exp (-Real.log (φ y)) := by
    filter_upwards [hpos] with y hy
    rw [Real.exp_neg, Real.exp_log hy]
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [Pi.neg_apply, Real.exp_neg, Real.exp_log hx]
  ring

end Auxiliary616
end Z6

end
