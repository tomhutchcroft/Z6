module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockStoppedScaleConsequencesAux

/-!
# Scale variation on the initial history

The log of the scale S varies by at most H j times the clock increment on the window, so a = chi^3
/ xi^6 = S^(-3) changes by a factor exp(3 H j |log chi_b / chi_beta|).
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2980

-- Cauchy mean value comparison.
private theorem comparison {s b B : ℝ} {F E F' E' : ℝ → ℝ}
    (hsb : s ≤ b) (hF : ContinuousOn F (Icc s b))
    (hE : ContinuousOn E (Icc s b)) (hd : ∀ x ∈ Ioo s b,
      HasDerivAt F (F' x) x ∧ HasDerivAt E (E' x) x ∧ E' x ≠ 0 ∧
      |F' x| ≤ |E' x| * B) :
    |F b - F s| ≤ |E b - E s| * B := by
  rcases hsb.eq_or_lt with rfl | h
  · simp
  obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' h hF
    (fun x hx => (hd x hx).1) E E' hE (fun x hx => (hd x hx).2.1)
  obtain ⟨-, -, hn, hle⟩ := hd x hx
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hn)
  rw [← abs_mul, ← he, abs_mul, mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- The log scale varies at most `B` times the clock increment. -/
theorem logS_variation {L : ℕ} (hL : 1 ≤ L) {s b : ℝ} {B : ℝ}
    (hsb : s ≤ b) (hs0 : 0 < s) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc s b, 0 < flowG L x) (hu : ∀ x ∈ Icc s b, |uRate L x| ≤ B) :
    |Real.log (flowS L b) - Real.log (flowS L s)| ≤ |flowTime L b - flowTime L s| * B := by
  have hx0 (x : ℝ) (hx : x ∈ Icc s b) : 0 < x := hs0.trans_le hx.1
  have hxc (x : ℝ) (hx : x ∈ Icc s b) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hd (x : ℝ) (hx : x ∈ Icc s b) :
      0 < flowG L x * chiReal L x ∧ HasDerivAt (flowTime L) (flowG L x * chiReal L x) x ∧
      HasDerivAt (fun y => Real.log (flowS L y)) (uRate L x * (flowG L x * chiReal L x)) x := by
    have h0 := hx0 x hx
    have hsub := hxc x hx
    have hw := mul_pos (hG x hx) (chiReal_pos hsub)
    have ht := derivWithin_flowTime h0.le hsub
    have ht' : HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
      rw [← ht]
      exact (differentiableWithinAt_of_derivWithin_ne_zero
        (ht.trans_ne hw.ne')).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds h0)
    refine ⟨hw, ht', ?_⟩
    have hS := flowS_pos hL h0 hsub
    have hdl := (Auxiliary645.differentiableAt_flowS h0 hsub).log hS.ne'
    have hu' : uRate L x = deriv (fun y => Real.log (flowS L y)) x / (flowG L x * chiReal L x) := by
      rw [uRate, timeDeriv_eq _ h0.le hsub, derivWithin_of_mem_nhds (Ici_mem_nhds h0)]
    rw [hu', div_mul_cancel₀ _ hw.ne']
    exact hdl.hasDerivAt
  have hcont : ContinuousOn (flowTime L) (Icc s b) :=
    fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt
  apply comparison (F' := fun x => uRate L x * (flowG L x * chiReal L x))
    (E' := fun x => flowG L x * chiReal L x) hsb
    (fun x hx => (hd x hx).2.2.continuousAt.continuousWithinAt) hcont
  intro x hx
  obtain ⟨hw, ht, hf⟩ := hd x (Ioo_subset_Icc_self hx)
  refine ⟨hf, ht, hw.ne', ?_⟩
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hu x (Ioo_subset_Icc_self hx)) (abs_nonneg _)

/-- chi cubed over xi to the sixth is the inverse cube of the scale. -/
theorem a_eq_inv_S {L : ℕ} {b : ℝ≥0} (hχ : 0 < chiReal L b) (hS : 0 < flowS L b) :
    chiReal L b ^ 3 / corrLength L b ^ 6 = (flowS L b) ⁻¹ ^ 3 := by
  have hxi : xiSqReal L b = flowS L b * chiReal L b := by
    unfold flowS
    field_simp
  rw [show corrLength L b ^ 6 = (corrLength L b ^ 2) ^ 3 by ring, corrLength_sq, hxi]
  field_simp

/-- The ratio of `a` at two window points. -/
theorem a_ratio_bound {L : ℕ} (hL : 1 ≤ L) {b β : ℝ≥0} (hbβ : b ≤ β) (hb0 : 0 < (b : ℝ))
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {B : ℝ}
    (hG : ∀ x ∈ Icc (b : ℝ) β, 0 < flowG L x) (hu : ∀ x ∈ Icc (b : ℝ) β, |uRate L x| ≤ B) :
    chiReal L b ^ 3 / corrLength L b ^ 6 ≤
      Real.exp (3 * B * |Real.log (chiReal L b / chiReal L β)|) *
        (chiReal L β ^ 3 / corrLength L β ^ 6) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr hbβ)).trans_lt hβ'
  have hbR : (b : ℝ) ≤ β := NNReal.coe_le_coe.mpr hbβ
  have hχb := chiReal_pos hb'
  have hχβ := chiReal_pos hβ'
  have hSb := flowS_pos hL hb0 hb'
  have hSβ := flowS_pos hL (hb0.trans_le hbR) hβ'
  have hv := logS_variation hL hbR hb0 hβ' hG hu
  have htime : flowTime L b - flowTime L β = Real.log (chiReal L b / chiReal L β) := by
    unfold flowTime
    rw [Real.log_div hχb.ne' hχβ.ne']
  rw [abs_sub_comm (Real.log (flowS L β)), abs_sub_comm (flowTime L β), htime] at hv
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hu b ⟨le_rfl, hbR⟩)
  rw [a_eq_inv_S hχb hSb, a_eq_inv_S hχβ hSβ, ← div_le_iff₀ (by positivity)]
  have e3 (x : ℝ) (hx : 0 < x) : Real.exp (3 * Real.log x) = x ^ 3 := by
    rw [show (3 : ℝ) * Real.log x = ((3 : ℕ) : ℝ) * Real.log x by norm_num, ← Real.log_pow,
      Real.exp_log (by positivity)]
  have h1 : (flowS L b)⁻¹ ^ 3 / (flowS L β)⁻¹ ^ 3 =
      Real.exp (-3 * (Real.log (flowS L b) - Real.log (flowS L β))) := by
    rw [show -3 * (Real.log (flowS L b) - Real.log (flowS L β)) =
      3 * Real.log (flowS L β) - 3 * Real.log (flowS L b) by ring, Real.exp_sub,
      e3 _ hSβ, e3 _ hSb]
    field_simp
  rw [h1]
  apply Real.exp_le_exp.mpr
  have := (abs_le.mp hv).1
  have h3 := abs_le.mp (le_refl |Real.log (chiReal L b / chiReal L β)|)
  nlinarith [abs_nonneg (Real.log (chiReal L b / chiReal L β)), abs_sub_comm (Real.log (flowS L b)) (Real.log (flowS L β)),
    le_abs_self (Real.log (chiReal L b / chiReal L β)), neg_abs_le (Real.log (chiReal L b / chiReal L β)), hB, mul_nonneg hB (abs_nonneg (Real.log (chiReal L b / chiReal L β)))]

end Auxiliary2980
end Z6
