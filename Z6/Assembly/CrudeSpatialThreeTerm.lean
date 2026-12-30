module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.CrudeSpatialThreeTerm
public import Z6.Assembly.FutureWiredSeedPairComparison
public import Z6.Assembly.CrudeSpatialWindowTransport
public import Z6.Assembly.RangeLeCorrLengthHistory
public import Z6.Assembly.EntryPivotalPointwiseInequalities

/-! # Assembly of the crude spatial three-term decomposition -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Terminal pair domination and three-term split.** For `n ≥ 2` and `α > 0` there is `C_(n,α)` (the
constant of eq:even-power) and, under SH, `C_n`, such that for times `s < t` of the history (`s ≥
s₀/2`, `t ∈ [s₀, T]`): writing the terminal displacement as `v - w = (v - U_A) + (U_B - w) + (U_A
- U_B)` with independent uniform vertices `U_A, U_B` of the earlier pair, the terminal
joining-pair moment satisfies `M_(2n)^σ(t) ≤ (G(s)/G(t)) 𝔼_(p,s)[(1+α)(H_(2n)(A) H_0(B) + H_0(A)
H_(2n)(B)) + C_(n,α)(H_0(A) H_0(B) (ab)⁻¹ ∑_(u ∈ A, u' ∈ B) |u - u'|^(2n) + ∑_(k=1)^(n-1)
H_(2k)(A) H_(2n-2k)(B))]`, and the earlier-displacement term costs at most `C_n G(s)⁻³ M_(2n)(s)`. -/
theorem crude_spatial_three_term (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 0 < α)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ Cα : ℝ,
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        ENNReal.ofReal (sigmaMoment L βt (2 * n)) ≤
            ENNReal.ofReal (flowG L βs / flowG L βt) *
            (rootBracket L βs (fun ω A =>
                ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                      (1 + ENNReal.ofReal α) *
              (seedSpatialMoment L βs βt (2 * n) A' * seedSpatialMoment L βs βt 0 B' +
                seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt (2 * n) B') +
            ENNReal.ofReal Cα *
              (seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * n))) +
              ∑ k ∈ Finset.Icc 1 (n - 1),
                seedSpatialMoment L βs βt (2 * k) A' * seedSpatialMoment L βs βt (2 * n - 2 * k) B')) (B : Set (Fin 6 → ℤ))) A) /
              ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ∧
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    seedSpatialMoment L βs βt 0 A' * seedSpatialMoment L βs βt 0 B' *
                (((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))⁻¹ *
                ∑ u ∈ A', ∑ u' ∈ B', ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ (2 * n)))) (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
            ENNReal.ofReal (C * twoPointMoment L βs (2 * n) / flowG L βs ^ 3) := by
  exact crude_spatial_three_term_of_inputs
    (fun δ M c₀ K K' hc₀ hc₀1 => future_wired_seed_pair_comparison δ M c₀ K K' hc₀ hc₀1)
    (fun κ hκ δ M c₀ K K' hc₀ hc₀1 => crude_spatial_window_transport κ hκ δ M c₀ K K' hc₀ hc₀1)
    (fun δ M c₀ K K' hc₀ hc₀1 => range_le_corrLength_history δ M c₀ K K' hc₀ hc₀1)
    (fun _L hL _β hβ => entry_pivotal_pointwise_inequalities hL hβ)
    n hn α hα δ M c₀ K K' hc₀ hc₀1

end Z6
