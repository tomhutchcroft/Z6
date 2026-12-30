module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Phased cycle generator remainder

Combine the phased merger estimate, the directional moments and the spatial curvature equation.
The interpolation order is independent of the requested moment order. Both error estimates use the
smaller of the two exponents, since the coupling is at most one for sufficiently large ranges. The
contraction tolerance is the smaller of the two tolerances supplied by the merger and the
curvature inputs.
-/

public section

open Filter MeasureTheory Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped ENNReal NNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2977
namespace PhasedCycleGeneratorRemainder

theorem interpolation_order {d : ℝ} (hd : 0 < d) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * d * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ) ≥ d := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * d + 2) / d)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  refine ⟨m, Nat.succ_le_of_lt (by exact_mod_cast hm0), ?_⟩
  rw [div_lt_iff₀ hd] at hm
  field_simp
  linarith

end PhasedCycleGeneratorRemainder
end Auxiliary2977

end Z6
