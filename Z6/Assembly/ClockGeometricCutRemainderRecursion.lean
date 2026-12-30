module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder
public import Z6.Proofs.ClockGeometricCutRemainderRecursion
import Z6.Proofs.ClockGeometricFiniteCut

/-!
# Geometric cut remainder recursion

The finite cut identity supplies the input for the recursion at consecutive cut orders.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

/-- The q and q+1 cuts may use independently chosen gaps. -/
theorem clock_geometric_cut_remainder_recursion
    (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
    (N q h h' : ℕ) (hq : 1 ≤ q) (hh : h ≤ q) (hh' : h' ≤ q + 1) :
    let R (q h : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun i =>
          i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
    R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h' := by
  exact clock_geometric_cut_remainder_recursion_of_inputs clock_geometric_finite_cut
    n z hn hz N q h h' hq hh hh'

end Z6
