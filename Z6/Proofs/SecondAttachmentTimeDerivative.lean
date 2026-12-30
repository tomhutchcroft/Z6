module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

/-!
# Time derivative of the second attachment variance

Differentiate the normalizing factor through its logarithm on the intensity half-line.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

private theorem normalized_deriv_P912 {s : Set ℝ} {x E' r : ℝ} {E D η : ℝ → ℝ}
    (hx : x ∈ s) (hu : UniqueDiffWithinAt ℝ s x)
    (hE : HasDerivWithinAt E E' s x) (heq : ∀ᶠ y in 𝓝[s] x, E y = D y * η y)
    (hD : DifferentiableWithinAt ℝ D s x) (hd : D x ≠ 0)
    (hr : HasDerivWithinAt (fun y => Real.log (D y)) r s x) :
    derivWithin η s x + r * η x = E' / D x := by
  have hη : η =ᶠ[𝓝[s] x] (fun y => E y / D y) := by
    filter_upwards [heq, hD.continuousWithinAt.eventually_ne hd] with y hy hdy
    exact (eq_div_iff hdy).mpr (by rw [hy, mul_comm])
  have hq := (hE.fun_div hD.hasDerivWithinAt hd).congr_of_eventuallyEq_of_mem hη hx
  rw [hq.derivWithin hu, heq.self_of_nhdsWithin hx, ← hr.derivWithin hu,
    (hD.hasDerivWithinAt.log hd).derivWithin hu]
  field_simp
  ring

private theorem log_normalizer_P912 {G m χ : ℝ} (hg : G ≠ 0) (hm : m ≠ 0) (hc : χ ≠ 0) :
    Real.log (G ^ 2 * m ^ 2 * χ) =
      7 * Real.log χ + 2 * Real.log G + 2 * Real.log (m / χ / χ ^ 2) := by
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 hg) (pow_ne_zero 2 hm)) hc,
    Real.log_mul (pow_ne_zero 2 hg) (pow_ne_zero 2 hm),
    Real.log_div (div_ne_zero hm hc) (pow_ne_zero 2 hc), Real.log_div hm hc]
  simp only [Real.log_pow, Nat.cast_ofNat]
  ring

/-- Chain rule in `t = log χ` for `η₂ = ⟨e₂²⟩/(G² m₂² χ)`: "the normalization contributes `7 + 2g +
2v`", since `(log m₂)' = v + 3` and `dt/dβ = Gχ`. This is calculus.
* `hχ` is supplied by `h_chi_deriv_le_chi_sq`; `analyticOnNhd_chiReal` does not apply directly,
  since its window `0 < b < β_c` excludes `β = 0`.
* `hχ0` is `chiReal_pos`.
* `hm` is supplied by `volume_forcing_identity`.
* `hm0`: `m₂ = ζ χ` with `ζ ≥ 1` and `χ > 0`, so `m₂ ≥ χ > 0`.
* Chain rule: `dt/dβ = Gχ` is `derivWithin_flowTime`. -/
theorem second_attachment_time_derivative_of_unnormalized {L : ℕ} {β : ℝ≥0}
    (E2 : ℝ → ℝ) (E2' : ℝ)
    (hE : HasDerivWithinAt E2 E2' (Set.Ici 0) (β : ℝ))
    (hEeq : ∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ),
      E2 b = flowG L b ^ 2 * (volumeSecondMoment L b.toNNReal).toReal ^ 2 * chiReal L b *
        (eta2 L b.toNNReal).toReal)
    (hG : DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) (β : ℝ))
    (hχ : DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) (β : ℝ))
    (hm : DifferentiableWithinAt ℝ (fun b : ℝ => (volumeSecondMoment L b.toNNReal).toReal)
      (Set.Ici 0) (β : ℝ))
    (hG0 : 0 < flowG L β) (hχ0 : 0 < chiReal L β) (hm0 : 0 < (volumeSecondMoment L β).toReal) :
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    timeDeriv L eta β + (7 + 2 * gRate L β + 2 * vRate L β) * eta β =
      E2' / (flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2) := by
  intro eta
  let m := fun b : ℝ => (volumeSecondMoment L b.toNNReal).toReal
  let D := fun b : ℝ => flowG L b ^ 2 * m b ^ 2 * chiReal L b
  have hx : (β : ℝ) ∈ Set.Ici (0 : ℝ) := β.coe_nonneg
  have hu := uniqueDiffOn_Ici (0 : ℝ) (β : ℝ) hx
  have hm' : DifferentiableWithinAt ℝ m (Set.Ici 0) (β : ℝ) := hm
  have hm₀ : m β ≠ 0 := by simpa only [m, Real.toNNReal_coe] using hm0.ne'
  have hD : DifferentiableWithinAt ℝ D (Set.Ici 0) (β : ℝ) :=
    ((hG.fun_pow 2).mul (hm'.fun_pow 2)).mul hχ
  have hd : D β ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG0.ne') (pow_ne_zero 2 hm₀)) hχ0.ne'
  -- The time change follows directly from the assumed derivative of χ, even at zero.
  have ht : DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (β : ℝ) := hχ.log hχ0.ne'
  have htime : derivWithin (flowTime L) (Set.Ici 0) (β : ℝ) = flowG L β * chiReal L β := by
    unfold flowTime flowG
    rw [(hχ.hasDerivWithinAt.log hχ0.ne').derivWithin hu]
    field_simp
  have ht₀ : derivWithin (flowTime L) (Set.Ici 0) (β : ℝ) ≠ 0 :=
    htime ▸ mul_ne_zero hG0.ne' hχ0.ne'
  -- The logarithms also require nonvanishing in the two rate definitions.
  have hV : DifferentiableWithinAt ℝ (flowV L) (Set.Ici 0) (β : ℝ) :=
    (hm'.div hχ hχ0.ne').div (hχ.fun_pow 2) (pow_ne_zero 2 hχ0.ne')
  have hV₀ : flowV L β ≠ 0 :=
    div_ne_zero (div_ne_zero hm₀ hχ0.ne') (pow_ne_zero 2 hχ0.ne')
  have hg := (hG.log hG0.ne').hasDerivWithinAt
  have hv := (hV.log hV₀).hasDerivWithinAt
  let r := 7 * derivWithin (flowTime L) (Set.Ici 0) (β : ℝ) +
    2 * derivWithin (fun b => Real.log (flowG L b)) (Set.Ici 0) (β : ℝ) +
    2 * derivWithin (fun b => Real.log (flowV L b)) (Set.Ici 0) (β : ℝ)
  have hr : HasDerivWithinAt (fun b => Real.log (D b)) r (Set.Ici 0) (β : ℝ) := by
    refine (((ht.hasDerivWithinAt.const_mul 7).add (hg.const_mul 2)).add
      (hv.const_mul 2)).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [hG.continuousWithinAt.eventually_ne hG0.ne',
      hm'.continuousWithinAt.eventually_ne hm₀, hχ.continuousWithinAt.eventually_ne hχ0.ne']
      with b hbG hbm hbχ
    exact log_normalizer_P912 hbG hbm hbχ
  have hnorm := normalized_deriv_P912 (D := D) (η := eta) hx hu hE hEeq hD hd hr
  have hrate : 7 + 2 * gRate L β + 2 * vRate L β =
      r / derivWithin (flowTime L) (Set.Ici 0) (β : ℝ) := by
    unfold gRate vRate timeDeriv r
    field_simp
  rw [hrate, timeDeriv, div_mul_eq_mul_div, ← add_div, hnorm, div_div, htime]
  simp only [D, m, Real.toNNReal_coe]
  ring

end Z6
