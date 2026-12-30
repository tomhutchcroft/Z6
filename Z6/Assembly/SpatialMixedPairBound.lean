module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.SpatialMixedPairBound
public import Z6.Assembly.SpatialSeedBound
public import Z6.Assembly.CrudeSpatialWindowTransport
public import Z6.Assembly.SpatialReroot

/-! # Assembly of the spatial mixed pair bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Mixed pair bound.** Under SH, for `i, j ≥ 2`, at `t` in the stopped history with `d = λ(t)`, `s
= t - log(1/d)`, `G = G(s)`: `𝔼_(p,s) H_i(A) H_j(B) ≤ C_(i,j) [(1 + √d/G) G⁻¹ M_i(t) M_j(t) + G⁻³
(M_i(s) M_j(t) + M_i(t) M_j(s) + M_(i+j)(s))]`. -/
theorem spatial_mixed_pair_bound (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt i A' *
            seedSpatialMoment L βs βt j B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (C * ((1 + Real.sqrt (flowLambda L βt) / flowG L βs) / flowG L βs * twoPointMoment L βt i * twoPointMoment L βt j +
            (twoPointMoment L βs i * twoPointMoment L βt j + twoPointMoment L βt i * twoPointMoment L βs j + twoPointMoment L βs (i + j)) /
              flowG L βs ^ 3)) := by
  exact spatial_mixed_pair_bound_of_inputs
    (fun p hp δ M c₀ K K' hc₀ hc₀1 => spatial_seed_bound p hp δ M c₀ K K' hc₀ hc₀1)
    (fun κ hκ δ M c₀ K K' hc₀ hc₀1 => crude_spatial_window_transport κ hκ δ M c₀ K K' hc₀ hc₀1)
    (fun L βs βt hst hβ p => spatial_reroot hst hβ p)
    i j hi hj δ M c₀ K K' hc₀ hc₀1

end Z6
