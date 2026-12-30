module

public import Mathlib
public import Z6.Proofs.MarkedEnergyEquationAndTests
public import Z6.Assembly.MarkedKernelFlowIdentity
public import Z6.Assembly.MarkedEnergyMultiplierFlow
public import Z6.Assembly.MarkedRowCrudeSquareBound
public import Z6.Assembly.EvenKernelFourVertexTest

/-! # Assembly of the marked energy equation and the vertex tests -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The same real forms as the two flow displays, with a C¹ profile in scaled radius and intensity.
The vertex-test exponent is fixed before the range. -/
theorem marked_energy_equation_and_tests (p : ℝ) (hp : 3 < p) (hp4 : p ≤ 4)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    (∀ θ : UnitAddTorus (Fin 6),
      let Q := fun b : ℝ => (markedKernelHat L b.toNNReal θ).re
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      DifferentiableAt ℝ Q β ∧
      timeDeriv L Q β + (2 + vRate L β - 2 * (markRayleigh L β θ).re) * Q β =
        2 * (volumeBiasedComplex L β (fun _ A =>
          ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)).re + c θ ∧
      timeDeriv L Q β = -(2 + vRate L β) * Q β + c θ + 2 * b θ) ∧
    (∀ E : ℝ × ℝ → ℝ, ContDiff ℝ 1 E →
      let q := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) => (markedKernelHat L b.toNNReal θ).re
      let e := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) =>
        E (torusFreqNorm θ * corrLength L b.toNNReal, b)
      let I := fun b : ℝ => ∫ θ, e b θ * q b θ ^ 2 ∂nuMeasure L b.toNNReal
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      DifferentiableAt ℝ I β ∧
      Integrable (fun θ => e β θ * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => timeDeriv L (fun a => e a θ) β * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * c θ) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * b θ) (nuMeasure L β) ∧
      timeDeriv L I β + (1 + 2 * vRate L β - 3 * uRate L β) * I β =
        (∫ θ, timeDeriv L (fun a => e a θ) β * q β θ ^ 2 ∂nuMeasure L β) +
        2 * (∫ θ, e β θ * q β θ * c θ ∂nuMeasure L β) +
        4 * (∫ θ, e β θ * q β θ * b θ ∂nuMeasure L β)) ∧
    (let b := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
      let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      (∀ θ, n θ < ⊤ ∧ ENNReal.ofReal (‖b θ‖ ^ 2) ≤ ENNReal.ofReal ((markedKernelHat L β θ).re) * n θ) ∧
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
          ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β) ∧
    (∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, g (-x) = g x) → Summable (fun x => g x ^ 2) →
      volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) ≤
        (ENNReal.ofReal (C * flowV L β ^ (-p / 4)) *
          (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) * scaledNorm L β 2 g) ^ 2) := by
  exact marked_energy_equation_and_tests_of_inputs
    (fun δ M c₀ K K' hc₀ hc₀1 => marked_kernel_flow_identity δ M c₀ K K' hc₀ hc₀1)
    (fun δ M c₀ K K' hc₀ hc₀1 => marked_energy_multiplier_flow δ M c₀ K K' hc₀ hc₀1)
    (fun L hL β hβ0 hβ => marked_row_crude_square_bound L hL β hβ0 hβ)
    (fun p hp hp4 δ M c₀ K K' hc₀ hc₀1 =>
      even_kernel_four_vertex_test p hp hp4 δ M c₀ K K' hc₀ hc₀1)
    p hp hp4 δ M c₀ K K' hc₀ hc₀1

end Z6
