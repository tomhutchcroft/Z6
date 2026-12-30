module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.ScaleExponentLowerBound
import Z6.Assembly.StoppedScaleWindow

/-! # Scale exponent lower bound -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Scale comparison.** Under SH with `δ ≤ 10⁻⁸` there are `c > 0` and `L₀` such that `G ≥ c λ^θ`,
`θ = 2/7 + 8δ`, on the stopped history. -/
theorem scale_exponent_lower_bound
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt := by
  exact scale_exponent_lower_bound_of_inputs stopped_scale_window δ M c₀ K K' hc₀ hc₀1 hδ

end Z6
