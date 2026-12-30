module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.SpatialOneEndPairBound
public import Z6.Assembly.SpatialReroot
public import Z6.Assembly.SpatialSeedBound
public import Z6.Assembly.CrudeSpatialWindowTransport

/-! # Assembly of the one-ended pair bound -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- **One-ended pair bound.** Under SH, for `p ≥ 2` and a window factor `κ ∈ {1, 2}`, at `t` in the
stopped history with `d = λ(t)`, `s = t - κ log(1/d)`, `G = G(s)`: `|𝔼_(p,s) H_p(A) - M_p(t)| ≤ C_p
[G⁻¹ √d M_p(t) + G⁻² M_p(s)]`. These two values of `κ` are the ones used
later. -/
theorem spatial_one_end_pair_bound (p : ℕ) (hp : 2 ≤ p) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (twoPointMoment L βt p + C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 2)) ∧
        ENNReal.ofReal (twoPointMoment L βt p - C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 2)) ≤
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) := by
  exact spatial_one_end_pair_bound_of_inputs
    (fun L βs βt hst hβ p => spatial_reroot hst hβ p)
    (fun p hp δ M c₀ K K' hc₀ hc₀1 => spatial_seed_bound p hp δ M c₀ K K' hc₀ hc₀1)
    (fun κ hκ δ M c₀ K K' hc₀ hc₀1 => crude_spatial_window_transport κ hκ δ M c₀ K K' hc₀ hc₀1)
    p hp κ hκ δ M c₀ K K' hc₀ hc₀1

end Z6
