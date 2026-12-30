module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.SpatialMomentsPureDelayed
public import Z6.Assembly.CrudeSpatialThreeTerm
public import Z6.Assembly.SpatialPurePairBound
public import Z6.Assembly.CrudeSpatialMomentBound
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the pure and delayed spatial-moment terms -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Pure and earlier-displacement terms at order `2N`.** Under SH, for `N ≥ 2` there is `C_N` such
that for every `ε > 0`, for `L` large: at `t` in the stopped history, `d = λ(t)`, `s = t - 2
log(1/d)`, `G = G(s)`, the two pure terms contribute `𝔼_(p,s)[H_(2N)(A) H_0(B) + H_0(A) H_(2N)(B)] ≤
2(1 + ε) M_(2N)(t) + C_N G⁻³ M_(2N)(s)` (the paper's `2(1+o(1))`), the earlier-displacement term has
the same delayed bound, and `G⁻³ M_(2N)(s) ≤ C_N d^N ξ(t)^(2N)`. The paper applies the window
estimates of base:crude-spatial with `s = t - 2 log(1/d)` without restating them. -/
theorem spatial_moments_pure_delayed (N : ℕ) (hN : 2 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt (2 * N) A' * seedSpatialMoment L βs βt 0 B' +
              seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt (2 * N) B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (2 * (1 + ε) * twoPointMoment L βt (2 * N) + C * twoPointMoment L βs (2 * N) / flowG L βs ^ 3) ∧
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * N)))) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (C * twoPointMoment L βs (2 * N) / flowG L βs ^ 3) ∧
        twoPointMoment L βs (2 * N) / flowG L βs ^ 3 ≤ C * flowLambda L βt ^ N * corrLength L βt ^ (2 * N) := by
  exact spatial_moments_pure_delayed_of_inputs crude_spatial_three_term spatial_pure_pair_bound
    crude_spatial_moment_bound stopped_scale_window N hN δ M c₀ K K' hc₀ hc₀1

end Z6
