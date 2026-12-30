module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.MarkProfileDerivativeBounds
public import Z6.Assembly.SpatialMomentsExitClosure
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.MarkProfileAttachmentRepresentation
public import Z6.Assembly.ContactOperatorSelfAdjoint

/-! # Assembly of the mark-profile derivative bounds -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Derivative bounds for `F = φ_k A_k`.** Under SH, for `n ≥ 1` there is `C_n`: at `t` in the
stopped history, with `k = w e₁/ξ` (`axisFrequency`), `K(w) = ‖T_k X_k‖₂²`, `φ(w) = φ_k` and `ω(w)
= ω_k = σ̂(k)`: `F = φ K - ω²`; for `j ≤ 2n` and every `w`, `|∂_w^j K| ≤ 2^j M_j^σ/(G ξ^j)`,
`|∂_w^j φ| ≤ M_j/ξ^j`, `|∂_w^j ω| ≤ M_j^σ/ξ^j`, `K ≤ Ê D² ≤ G⁻¹`, and hence `|F^(j)(w)| ≤ C_n/G`;
`F`, `K`, `φ`, `ω` are `2n` times continuously differentiable. -/
theorem mark_profile_derivative_bounds (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        (∀ w : ℝ, markProfileF L βt w =
            phi L βt (axisFrequency L βt w) * (volumeBiased L βt fun K =>
            (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal -
              ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re ^ 2) ∧
        ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
        ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞)
          (fun w : ℝ => (volumeBiased L βt fun K =>
            (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) ∧
        ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (fun w : ℝ => phi L βt (axisFrequency L βt w)) ∧
        ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (fun w : ℝ => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re) ∧
        ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
          |iteratedDeriv j
              (fun w : ℝ => (volumeBiased L βt fun K =>
            (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) w| ≤
            2 ^ j * sigmaMoment L βt j / (flowG L βt * corrLength L βt ^ j) ∧
          |iteratedDeriv j (fun w : ℝ => phi L βt (axisFrequency L βt w)) w| ≤
            twoPointMoment L βt j / corrLength L βt ^ j ∧
          |iteratedDeriv j (fun w : ℝ => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re) w| ≤
            sigmaMoment L βt j / corrLength L βt ^ j ∧
          (volumeBiased L βt fun K =>
            (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal ≤ (volumeBiased L βt (finLift fun A => ENNReal.ofReal (attachRate L βt 1 A ^ 2))).toReal ∧
          (volumeBiased L βt (finLift fun A => ENNReal.ofReal (attachRate L βt 1 A ^ 2))).toReal ≤ (flowG L βt)⁻¹ ∧
          |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt := by
  exact mark_profile_derivative_bounds_of_inputs
    Z6.spatial_moments_exit_closure
    (fun L hL β hβ => Z6.moment_generator hL hβ)
    (fun L β hβ θ => Z6.mark_profile_attachment_representation hβ θ)
    (fun L hL β hβ θ f g hf hg hf2 hg2 => Z6.contactOperator_self_adjoint hL hβ θ f g hf hg hf2 hg2)
    n hn δ M c₀ K K' hc₀ hc₀1

end Z6
