module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.SpatialMomentFlow
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Spatial moment flow below the critical intensity -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Spatial moment flow.** Below `β_c`, for every `p`, `M_p` is differentiable (in `β`, hence in
`t`) and `M_p' + M_p = M_p^σ`; moreover `M_2 = ξ²`, `M_2^σ = (2 + u) ξ²` and `𝔰₂ = χ M_2`. Both
moment series converge. Stated for `L ≥ 1` and `0 < β < β_c` (positive time): at `β = 0`, `S = 0`
and `u` is not defined, and for `L = 0` there is no flow. -/
theorem spatial_moment_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
    DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
    timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
      sigmaMoment L β p ∧
    twoPointMoment L β 2 = xiSqReal L β ∧
    sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
    (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2 := by
  exact spatial_moment_flow_of_inputs box_truncation
    (fun _ hL' _ hβ₂ => subcritical_uniform_integrability hL' hβ₂) hL hβ0 hβ p

end Z6
