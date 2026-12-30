module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.ConditionalSecondInterpolation
public import Z6.Assembly.ConditionalSecondTransformError
public import Z6.Assembly.ConditionalSecondHighDerivative
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.SpatialMomentFlow

/-! # Assembly of the conditional second interpolation -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Interpolation with `m = 12`.** Under SH, there is `C` (independent of `H`) such that for every
`H ≥ 1`: at `t` in the stopped history, `d = λ(t)`, `s = t - 2 log(1/d)`, if `M_24(t) ≤ H ξ(t)^24`
then for every coordinate vector `e`, `‖f''(0)‖_(L²(P̂_s)) ≤ C H d^(3/10)` (`f` as in
`conditional_second_high_derivative`), and, summing the six directions, `‖h_2 - 1‖_(L²(P̂_s)) ≤ C
H d^(3/10)`. -/
theorem conditional_second_interpolation
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        (∀ i : Fin 6,
          volumeBiased L βs (finLift fun A =>
              ‖iteratedDeriv 2 (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ)) 0‖ₑ ^ 2) ≤
            ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2)) ∧
        volumeBiased L βs (finLift fun A =>
            ENNReal.ofReal (((seedRadialMoment L βs βt 2 A).toReal - 1) ^ 2)) ≤
          ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2) := by
  exact conditional_second_interpolation_of_inputs
    conditional_second_transform_error conditional_second_high_derivative
    stopped_scale_window
    (fun L hL β hβ0 hβ p => spatial_moment_flow hL hβ0 hβ p)
    δ M c₀ K K' hc₀ hc₀1

end Z6
