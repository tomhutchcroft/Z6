module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Proofs.MarkedKernelHatLocalRegularityOfInputs
public import Z6.Foundations.UniformIntegrability
public import Z6.Assembly.BoxTruncation

/-! # Local regularity of the marked kernel transform -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Use the real transform and coefficients in `marked_energy_multiplier_flow`. The two-sided
intensity interval and a common bound for the transform and its derivative work for every
frequency. The derivative and coefficient measurability conclusions concern the base intensity. -/
theorem marked_kernel_hat_local_regularity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let q := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) => (markedKernelHat L b.toNNReal θ).re
    let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
    let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
    ∃ η > (0 : ℝ), ∃ C : ℝ,
      (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η),
        0 < a ∧ ENNReal.ofReal a < criticalIntensity L) ∧
      (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η), ∀ θ : UnitAddTorus (Fin 6),
        HasDerivAt (fun x => q x θ) (deriv (fun x => q x θ) a) a ∧
        |q a θ| ≤ C ∧ |deriv (fun x => q x θ) a| ≤ C) ∧
      (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η), Measurable (q a)) ∧
      Measurable (fun θ => deriv (fun x => q x θ) (β : ℝ)) ∧
      Measurable c ∧ Measurable b := by
  exact marked_kernel_hat_local_regularity_of_inputs
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    box_truncation hL hβ0 hβ

end Z6
