module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Assembly.DoubleMarkedCycleSeededRegion
import Z6.Assembly.PivotalPairAllPowerTail
import Z6.Assembly.SmallClosingClusterShells
import Z6.Proofs.DoubleMarkCycleSwitching
import Z6.Proofs.SmallClusterDoubleMarkedCycle

/-! # `small_cluster_double_marked_cycle` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-- δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem small_cluster_double_marked_cycle (r : ℕ) [NeZero r] (hr : 6 ≤ r) (he : Even r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        ∀ i : Fin r, cycle (markVector [i, i])
          (fun q => if ∃ j, normalizedVolume L β (q j) < flowLambda L β ^ γ then 1 else 0) ≤
          ENNReal.ofReal (C * flowLambda L β ^ (γ / 320)) := by
  exact
    have h_double_mark_cycle_switching := @Z6.double_mark_cycle_switching
    have h_small_closing_cluster_shells := @Z6.small_closing_cluster_shells
    have h_double_marked_cycle_seeded_region := @Z6.double_marked_cycle_seeded_region
    have h_pivotal_pair_all_power_tail := @Z6.pivotal_pair_all_power_tail
    @Z6.small_cluster_double_marked_cycle_of_inputs (@h_double_mark_cycle_switching)
        (@h_small_closing_cluster_shells) (@h_double_marked_cycle_seeded_region)
        (@h_pivotal_pair_all_power_tail) r _ hr he γ hγ hγ₁ δ M c₀ K K' hδ hc₀ hc₁

end Z6
