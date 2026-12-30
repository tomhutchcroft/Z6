module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.SeedMomentLogConvexity
public import Z6.Assembly.SpatialOneEndPairBound

/-! # Assembly of the mixed seed moments on the good event -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- **Mixed terms on the good event.** For `N ≥ 2` and `ε > 0` there is `C_(N,ε)` such that for all
intensities `βs ≤ βt < β_c` and seeds `A, B` with `h_2(A), h_2(B) ≤ 2`, and `1 ≤ j < N`
(log-convexity for the positive measures `σ_A`, `σ_B`): `h_(2j)(A) h_(2N-2j)(B) ≤ 4
h_(2N)(A)^((j-1)/(N-1)) h_(2N)(B)^((N-j-1)/(N-1)) ≤ ε [h_(2N)(A) + h_(2N)(B)] + C_(N,ε)`. The
inequality holds for every pair of seeds, without the standing hypotheses. Second conjunct: under
SH, at `t` in the stopped history with `d = λ(t)`, `s = t - 2 log(1/d)`, `G = G(s)`, the pair mean
of `H_(2N)` is bounded by eq:spatial-one-end (`κ = 2`): `𝔼_(p,s) H_(2N)(A) ≤ M_(2N)(t) + C [G⁻¹ √d
M_(2N)(t) + G⁻² M_(2N)(s)]`. -/
theorem seed_moment_log_convexity (N : ℕ) (hN : 2 ≤ N) (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    (∃ C : ℝ, ∀ (L : ℕ) (βs βt : ℝ≥0), βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      ∀ A B : Finset (Fin 6 → ℤ), seedRadialMoment L βs βt 2 A ≤ 2 → seedRadialMoment L βs βt 2 B ≤ 2 →
      ∀ j : ℕ, 1 ≤ j → j < N →
        seedRadialMoment L βs βt (2 * j) A * seedRadialMoment L βs βt (2 * N - 2 * j) B ≤
            4 * seedRadialMoment L βs βt (2 * N) A ^ (((j : ℝ) - 1) / ((N : ℝ) - 1)) *
              seedRadialMoment L βs βt (2 * N) B ^ (((N : ℝ) - j - 1) / ((N : ℝ) - 1)) ∧
          4 * seedRadialMoment L βs βt (2 * N) A ^ (((j : ℝ) - 1) / ((N : ℝ) - 1)) *
              seedRadialMoment L βs βt (2 * N) B ^ (((N : ℝ) - j - 1) / ((N : ℝ) - 1)) ≤
            ENNReal.ofReal ε * (seedRadialMoment L βs βt (2 * N) A + seedRadialMoment L βs βt (2 * N) B) +
              ENNReal.ofReal C) ∧
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt (2 * N) A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (twoPointMoment L βt (2 * N) + C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt (2 * N) +
            twoPointMoment L βs (2 * N) / flowG L βs ^ 2)) := by
  exact seed_moment_log_convexity_of_inputs
    (fun p hp κ hκ δ M c₀ K K' hc₀ hc₀1 =>
      spatial_one_end_pair_bound p hp κ hκ δ M c₀ K K' hc₀ hc₀1)
    N hN ε hε δ M c₀ K K' hc₀ hc₀1

end Z6
