module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.External.Russo
public import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.MarkResidualAndKernelIdentities

/-! # Assembly of the marked row crude square bound -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem mark_residual_and_kernel_identities_explicit (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let card : Set (Fin 6 → ℤ) → ℝ := fun A => (A.encard : ℝ≥0∞).toReal
    let X := fourierMark θ
    let N := markResidual L β θ
    let μ := percolationMeasure L β
    Integrable (fun ω => (card (cluster ω 0) : ℂ) * (conj (N (cluster ω 0)) * X (cluster ω 0))) μ ∧
    volumeBiasedComplex L β (fun _ A => conj (N A) * X A) = 0 ∧
    markVariance L β 0 = eta1 L β ∧
    Integrable (fun ω => card (cluster ω 0) *
      (normalizedVolume L β (cluster ω 0) * ‖X (cluster ω 0)‖ ^ 2)) μ ∧
    markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) ∧
    Summable (normalizedTwoPoint L β) ∧ Summable (markedKernel L β) ∧
    Summable (fun x => (markedKernel L β x : ℂ) • mFourier x θ) ∧
    Integrable (fun k => (markedKernelHat L β k).re ^ 2) (nuMeasure L β) ∧
    (∑' x, normalizedTwoPoint L β x) = 1 ∧ (∑' x, markedKernel L β x) = 1 := by
  exact mark_residual_and_kernel_identities (L := L) hL (β := β) hβ θ

/-- The row inequalities are algebraic and subcritical; the provisional bounds are unused. The
nonnegative trace is a lower Lebesgue integral. -/
theorem marked_row_crude_square_bound (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let b := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
      let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      (∀ θ, n θ < ⊤ ∧ ENNReal.ofReal (‖b θ‖ ^ 2) ≤ ENNReal.ofReal ((markedKernelHat L β θ).re) * n θ) ∧
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
          ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β := by
  exact marked_row_crude_square_bound_of_inputs
    @contactOperator_self_adjoint
    @cluster_conditioning_indep
    mark_residual_and_kernel_identities_explicit L hL β hβ0 hβ

end Z6
