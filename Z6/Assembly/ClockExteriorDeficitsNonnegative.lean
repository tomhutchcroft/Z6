module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder
public import Z6.Proofs.ClockExteriorDeficitsNonnegative
import Z6.Assembly.DeficitPositivity

/-!
# Clock exterior deficit nonnegativity

The assembly applies the foundations theorem on deficit nonnegativity to the
conditional clock exterior deficit theorem.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

/-- This use of the Sec. 2 identities retains their subcritical carrier and their zero extension at
deleted roots. The double sum is indexed by ordered pairs. -/
theorem clock_exterior_deficits_nonnegative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Site,
      0 ≤ offDeficit L β U k l x y) ∧
    (∀ (U : Finset Site) (x x' y y' : Site), 0 ≤ vertexDeficit L β U x x' y y') ∧
    ∀ (U : Finset Site) (x y : Site),
      Summable (fun p : Site × Site => vertexDeficit L β U x p.1 y p.2) ∧
      offDeficit L β U 1 1 x y = ∑' p : Site × Site, vertexDeficit L β U x p.1 y p.2 := by
  exact clock_exterior_deficits_nonnegative_of_inputs (@deficit_positivity) hL hβ

end Z6
