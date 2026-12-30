module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FixedRankCrudeCycleBound
public import Z6.Assembly.TwoSeededCycleSwitching
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.PivotalPairAllPowerTail
public import Z6.Assembly.ResolvedTwoContactMassAndMarginal

/-! # Assembly of the fixed-rank crude cycle bound -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- The three marks can coincide in pairs. -/
theorem fixed_rank_crude_cycle_bound (r : ℕ) [NeZero r] (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
          (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
          cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
          normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
            C * flowLambda L β ^ (-ν) := by
  exact fixed_rank_crude_cycle_bound_of_inputs @two_seeded_cycle_switching
    joining_pair_moments_and_power_tails pivotal_pair_all_power_tail
    resolved_two_contact_mass_and_marginal r hr ν hν δ M c₀ K K' hc₀ hc₁

end Z6
