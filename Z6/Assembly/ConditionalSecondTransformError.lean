module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.ConditionalSecondTransformError
public import Z6.Assembly.ConditionalSecondPlaneWave
public import Z6.Assembly.SpatialReroot
public import Z6.Assembly.CrudeSpatialMomentBound
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the uniform error of the seed transform -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Uniform `L²` error of the seed transform.** Under SH, at `t` in the stopped history, `d = λ(t)`,
`s = t - 2 log(1/d)`, `h = t - s`, `G = G(s)`, for every `w ∈ ℝ⁶` with `|w| ≤ 1`: `‖σ̂_A(w) -
φ_t(w/ξ(t))‖_(L²(P̂_s)) ≤ C h √(d/G) + C d² G^(-1/2) =: ε`, where `σ̂_A(w) = ∫ e^(i w·P) dσ_A(P)`
and `w/ξ(t)` is read on the torus as `θ = w/(2π ξ(t))`. -/
theorem conditional_second_transform_error
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
        volumeBiased L βs (finLift fun A =>
            ‖(∫ P, Complex.exp (((inner ℝ (w) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun i => (((w) i / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ)‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * (2 * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs) +
            C * flowLambda L βt ^ 2 / Real.sqrt (flowG L βs)) ^ 2) := by
  exact (conditional_second_transform_error_of_inputs Z6.conditional_second_plane_wave
    (fun L βs βt hst hβ p => Z6.spatial_reroot hst hβ p) Z6.crude_spatial_moment_bound
    Z6.stopped_scale_window) δ M c₀ K K' hc₀ hc₀1

end Z6
