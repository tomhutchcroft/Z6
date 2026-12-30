module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Proofs.ClockVertexDeficitDominatesPairSeparatingBridges
import Z6.Assembly.ClockExteriorDeficitsNonnegative

/-!
# The H mass dominates the pair bridge closure

Apply the conditional bound using the vertex deficit bound for pair-separating
bridges and the nonnegativity and summability of exterior deficits.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators ContDiff
open Z6.TreeWitnesses (Site)

namespace Z6

/-- Count only x–y pivotal bonds preserving both pairs. Labels outside the common exterior cluster
have zero bridge count and contribute zero to this test. Keep the closure as a per-site
nonnegative integral. -/
theorem clock_H_mass_dominates_pair_bridge_closure {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (z : ℝ) (hz : z ∈ Set.Icc 0 (clockScale L β)) :
    let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
      {e ∈ pivotalBonds (closeAt U cfg) x y |
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y}
    let O (f : ℕ → ℝ≥0∞) :=
      clusterAverage L β (finLift fun U : Finset Site =>
        ∑ b ∈ U, ∑ c ∈ U,
          ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
    0 < clockScale L β ∧ 0 < cycleUnitU L β 2 ∧ clockH L β Set.univ < ⊤ ∧
    O (fun N => ENNReal.ofReal (1 - clockTest (clockScale L β) z N)) ≤ clockH L β Set.univ := by
  exact clock_H_mass_dominates_pair_bridge_closure_of_inputs
    clock_vertex_deficit_dominates_pair_separating_bridges
    (fun _ hL _ hβ => clock_exterior_deficits_nonnegative hL hβ) hL hβ₀ hβ z hz

end Z6
