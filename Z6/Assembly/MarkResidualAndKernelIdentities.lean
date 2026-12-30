module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Assembly.AttachmentNormalization
import Z6.Foundations.FourierMarkNorm

/-! # Assembly of the mark residual and kernel identities -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

theorem mark_residual_and_kernel_identities {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
  exact mark_residual_and_kernel_identities_of_inputs
    (fun _L hL _β hβ => attachment_normalization hL hβ)
    (fun _L _β hβ θ => fourier_mark_norm hβ θ) hL hβ θ

end Z6
