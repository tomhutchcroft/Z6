module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.CrudeSpatialSigmaRecursion
public import Z6.Assembly.CrudeSpatialThreeTerm
public import Z6.Assembly.SpatialPurePairBound
public import Z6.Assembly.SpatialMixedPairBound
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the crude spatial sigma recursion -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Recursive bound on `M_(2n)^σ`.** Under SH, for `n ≥ 2`, given the crude bounds for the orders `m
< n` on the stopped history (induction hypothesis, constants `C'`), there is `C_n` with, at `t` in
the stopped history, `d = λ(t)`, `s = t - log(1/d)`: `M_(2n)^σ(t) ≤ (9/4) M_(2n)(t) + C_n
ξ(t)^(2n) G(t)^(1-n) + C_n G(s)⁻³ M_(2n)(s)`. -/
theorem crude_spatial_sigma_recursion (n : ℕ) (hn : 2 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (C' : ℕ → ℝ) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        twoPointMoment L β (2 * m) + sigmaMoment L β (2 * m) ≤
          C' m * corrLength L β ^ (2 * m) / flowG L β ^ (m - 1)) →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - Real.log (1 / flowLambda L βt) →
        sigmaMoment L βt (2 * n) ≤ 9 / 4 * twoPointMoment L βt (2 * n) +
          C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1) +
          C * twoPointMoment L βs (2 * n) / flowG L βs ^ 3 := by
  exact crude_spatial_sigma_recursion_of_inputs
    crude_spatial_three_term spatial_pure_pair_bound spatial_mixed_pair_bound
    stopped_scale_window n hn δ M c₀ K K' hc₀ hc₀1 C'

end Z6
