module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.UniformSpatialMoments
public import Z6.Assembly.SpatialMomentsExitClosure
public import Z6.Assembly.SpatialReroot
public import Z6.Assembly.MarkProfileDerivativeBounds

/-! # Assembly of the uniform spatial moments -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Uniform spatial moments.** Under SH, for every fixed integer `n ≥ 1` there are `C_n` and `L₀`
such that for `L ≥ L₀`, every stopping time `T` and every `t ∈ [s₀, T]`: `M_(2n) + M_(2n)^σ ≤ C_n
ξ^(2n)`; with `𝓛(A) = (a² ξ²)⁻¹ ∑_(u,v ∈ A) |u - v|²`, `Ê 𝓛^n ≤ C_n`; and `F(w) = φ_k A_k` (`k = w
e₁/ξ`, `markProfileF`) is `2n` times continuously differentiable with `sup_w |F^(j)(w)| ≤ C_n/G`
for `j ≤ 2n`.
The differentiability of `F` is implicit in the paper. -/
theorem uniform_spatial_moments (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt := by
  exact uniform_spatial_moments_of_inputs
    Z6.spatial_moments_exit_closure
    (fun L βs βt hst hβ p => Z6.spatial_reroot hst hβ p)
    Z6.mark_profile_derivative_bounds
    n hn δ M c₀ K K' hc₀ hc₀1

end Z6
