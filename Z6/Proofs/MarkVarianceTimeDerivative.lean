module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

/-! # Time derivative of the normalized mark variance -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

/-- Chain rule in the time `t = log χ`: if the unnormalized variance `V` equals `G²χ³ A_k` near `β`
and has derivative `V'` there, then `A_k' + (3 + 2g) A_k = V'/(G³χ⁴)`. This is calculus: `dt/dβ =
χ'/χ = Gχ` and `g = (log G)'`. The value `β = 0` is allowed, so `analyticOnNhd_chiReal`, whose
window is `0 < b < β_c`, does not apply directly. -/
theorem mark_variance_time_derivative_of_unnormalized {L : ℕ} {β : ℝ≥0}
    (θ : UnitAddTorus (Fin 6)) (V : ℝ → ℝ) (V' : ℝ)
    (hV : HasDerivWithinAt V V' (Set.Ici 0) (β : ℝ))
    (hVeq : ∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ),
      V b = flowG L b ^ 2 * chiReal L b ^ 3 * (markVariance L b.toNNReal θ).toReal)
    (hG : DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) (β : ℝ))
    (hχ : DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) (β : ℝ))
    (hG0 : 0 < flowG L β) (hχ0 : 0 < chiReal L β) :
    let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    timeDeriv L Avar β + (3 + 2 * gRate L β) * Avar β =
      V' / (flowG L β ^ 3 * chiReal L β ^ 4) := by
  intro Avar
  have hU : UniqueDiffWithinAt ℝ (Set.Ici 0) (β : ℝ) :=
    uniqueDiffOn_Ici 0 _ β.coe_nonneg
  -- The normalizing factor stays nonzero locally, so the quotient gives
  -- differentiability of the variance even at the left endpoint.
  have hD := (hG.hasDerivWithinAt.fun_pow 2).fun_mul (hχ.hasDerivWithinAt.fun_pow 3)
  have hD0 : flowG L β ^ 2 * chiReal L β ^ 3 ≠ 0 := by positivity
  have hA : DifferentiableWithinAt ℝ Avar (Set.Ici 0) (β : ℝ) := by
    refine (hV.div hD hD0).differentiableWithinAt.congr_of_eventuallyEq_of_mem ?_ β.coe_nonneg
    filter_upwards [hVeq, hD.continuousWithinAt.tendsto.eventually_ne hD0] with b hb hne
    exact (eq_div_iff hne).2 ((mul_comm _ _).trans hb.symm)
  -- Identify the given derivative with the product rule in intensity.
  have hV' := hU.eq_deriv _ hV
    ((hD.fun_mul hA.hasDerivWithinAt).congr_of_eventuallyEq_of_mem hVeq β.coe_nonneg)
  have hχ' : derivWithin (chiReal L) (Set.Ici 0) β = flowG L β * chiReal L β ^ 2 := by
    rw [flowG, div_mul_cancel₀ _ (pow_ne_zero _ hχ0.ne')]
  -- Compute both logarithmic derivatives from the pointwise hypotheses.
  have ht : derivWithin (flowTime L) (Set.Ici 0) β = flowG L β * chiReal L β := by
    unfold flowTime
    rw [(hχ.hasDerivWithinAt.log hχ0.ne').derivWithin hU, hχ']
    field_simp
  unfold gRate timeDeriv
  rw [ht, (hG.hasDerivWithinAt.log hG0.ne').derivWithin hU, hV', hχ']
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

end Z6
