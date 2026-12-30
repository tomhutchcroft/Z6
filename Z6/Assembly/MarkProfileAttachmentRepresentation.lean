module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.MarkProfileAttachmentRepresentation
import Z6.Foundations.FourierMarkNorm
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Assembly.MarkResidualAndKernelIdentities

/-! # Assembly of the attachment representation of the mark profile -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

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
  exact mark_residual_and_kernel_identities hL hβ θ

/-- **`F = φ_k ‖T_k X_k‖₂² - ω_k²`.** Below `β_c`, for every frequency (`k = 2πθ`): `φ_k A_k = φ_k
‖T_k X_k‖₂² - ω_k²`, with `ω_k = σ̂(k)` (real; its real part is used). At `k = w e₁/ξ` the left
side is `F(w)` (`markProfileF`). -/
theorem mark_profile_attachment_representation {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    phi L β θ * (markVariance L β θ).toReal =
      phi L β θ * (volumeBiased L β fun K =>
            (‖contactOperator L β (fourierMark (θ)) K‖₊ : ℝ≥0∞) ^ 2).toReal -
        ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ))).re ^ 2 := by
  exact mark_profile_attachment_representation_of_inputs
    @fourier_mark_norm @sigma_transform_eq_rayleigh
    mark_residual_and_kernel_identities_explicit hβ θ

end Z6
