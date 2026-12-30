module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.CrudeSpatialGronwallClosure
public import Z6.Assembly.CrudeSpatialSigmaRecursion
public import Z6.Assembly.SpatialMomentFlow
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the delayed Gronwall closure -/

public section

open scoped NNReal ENNReal

namespace Z6

/-- **Delayed Gronwall closure.** Under SH, for `n ≥ 1`, given the crude bounds for the orders `m < n`
on the stopped history (induction hypothesis, constants `C'`; vacuous for `n = 1`), `Y_n = G^(n-1)
M_(2n)/ξ^(2n)` is bounded on the stopped history, uniformly in the stopping time, and hence
`M_(2n) + M_(2n)^σ ≤ C_n ξ^(2n) G^(1-n)` there. -/
theorem crude_spatial_gronwall_closure (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (C' : ℕ → ℝ) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        twoPointMoment L β (2 * m) + sigmaMoment L β (2 * m) ≤
          C' m * corrLength L β ^ (2 * m) / flowG L β ^ (m - 1)) →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        flowG L βt ^ (n - 1) * twoPointMoment L βt (2 * n) / corrLength L βt ^ (2 * n) ≤ C ∧
          twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1) := by
  exact crude_spatial_gronwall_closure_of_inputs crude_spatial_sigma_recursion
    (fun L hL β hβ0 hβ p => spatial_moment_flow hL hβ0 hβ p) stopped_scale_window
    n hn δ M c₀ K K' hc₀ hc₀1 C'

end Z6
