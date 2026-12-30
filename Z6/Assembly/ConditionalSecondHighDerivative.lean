module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.ConditionalSecondHighDerivative
public import Z6.Assembly.SpatialSeedBound
public import Z6.Assembly.SpatialReroot
public import Z6.Assembly.CrudeSpatialMomentBound
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the twenty-fourth derivative bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Twenty-fourth derivative bound.** Under SH, there is `C` (independent of `H`) such that for
every `H ≥ 1`: at `t` in the stopped history, `d = λ(t)`, `s = t - 2 log(1/d)`, `G = G(s)`, if
`M_24(t) ≤ H ξ(t)^24` then for every coordinate vector `e` the function `f(w) = σ̂_A(w e) - φ_t(w
e/ξ(t))` (with values in `E = L²(P̂_s)`) has `‖f^(24)(w)‖_E ≤ C H/G` for `w ∈ [-1, 1]`; for every
seed `A`, `f` is `C^24` (needed by the application of base:interpolation). The derivative of the
`E`-valued map is taken pointwise in `A`. -/
theorem conditional_second_high_derivative
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
      ∀ i : Fin 6,
        (∀ A : Finset (Fin 6 → ℤ), ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞)
          (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ))) ∧
        ∀ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 →
        volumeBiased L βs (finLift fun A =>
            ‖iteratedDeriv 24 (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ)) r‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * H / flowG L βs) ^ 2) := by
  exact conditional_second_high_derivative_of_inputs
    (fun p hp δ M c₀ K K' hc₀ hc₀1 => spatial_seed_bound p hp δ M c₀ K K' hc₀ hc₀1)
    (fun L βs βt hst hβ p => spatial_reroot hst hβ p)
    (fun n hn δ M c₀ K K' hc₀ hc₀1 => crude_spatial_moment_bound n hn δ M c₀ K K' hc₀ hc₀1)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hc₀ hc₀1

end Z6
