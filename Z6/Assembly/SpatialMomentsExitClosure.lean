module

public import Mathlib
public import Z6.Spatial.SpatialMomentsExitClosure
public import Z6.Assembly.SpatialMomentsPureDelayed
public import Z6.Assembly.SeedMomentLogConvexity
public import Z6.Assembly.SpatialMomentsBadEventMixed
public import Z6.Assembly.SpatialMomentFlow
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.SpatialMomentsStoppingSetup
public import Z6.Assembly.CrudeSpatialThreeTerm

/-! # Assembly of the first-exit closure for the spatial moments -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Strict improvement at the first exit.** Under SH, for `N ≥ 12` there is `C_N`, independent of
`H`, such that for every `H > 4 C_N` above twice the entry bound of `Y = M_(2N)/ξ^(2N)` (`H > 2
K_N`), for `L` large (the entry coupling small after `ε` and `H`): before the stop `M_(2N)^σ ≤
(19/8) M_(2N) + C_N ξ^(2N)`; the stop never occurs (`Y < H` on the whole stopped history); hence
`M_(2n) + M_(2n)^σ ≤ C ξ^(2n)` for `1 ≤ n ≤ N`. The intermediate differential inequality `Y' +
[N(1+u) + 1 - 19/8] Y ≤ C_N` is a proof step and is not restated. -/
theorem spatial_moments_exit_closure (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ CN : ℝ, ∀ H : ℝ, 4 * CN < H → 2 * K N < H → ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
          sigmaMoment L βt (2 * N) ≤
            19 / 8 * twoPointMoment L βt (2 * N) + CN * corrLength L βt ^ (2 * N)) ∧
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * N) < H * corrLength L βt ^ (2 * N)) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
          C * corrLength L βt ^ (2 * n) := by
  exact spatial_moments_exit_closure_of_inputs
    spatial_moments_pure_delayed seed_moment_log_convexity spatial_moments_bad_event_mixed
    (fun L hL β hβ0 hβ p => spatial_moment_flow hL hβ0 hβ p)
    stopped_scale_window
    (fun L β hβ N hN H hH hY => spatial_moments_stopping_setup hβ hN hH hY)
    crude_spatial_three_term N hN δ M c₀ K K' hc₀ hc₀1

end Z6
