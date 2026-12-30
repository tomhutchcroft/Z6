module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.CrudeSpatialMomentBound
public import Z6.Assembly.CrudeSpatialGronwallClosure
public import Z6.Assembly.SpatialMomentFlow

/-! # Assembly of the crude spatial moment bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **A preliminary moment bound.** Under SH, for every fixed `n ≥ 1` there is `C_n` with `M_(2n) +
M_(2n)^σ ≤ C_n ξ^(2n) G^(1-n)` at every time of the stopped history. -/
theorem crude_spatial_moment_bound (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
          C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1) := by
  exact crude_spatial_moment_bound_of_inputs crude_spatial_gronwall_closure
    (fun L hL β hβ0 hβ p => spatial_moment_flow hL hβ0 hβ p) n hn δ M c₀ K K' hc₀ hc₀1

end Z6
