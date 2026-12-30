module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Constant B bulk improvement

Conditional on the absorption bound, the filter order and range choice, and the stopped scale
consequences. The entry time comes from the intermediate value theorem for the susceptibility, the
sign of `λ'` gives `λ(t) ≤ λ(s₀)`, and the absorbed inequality with the stopped rate bound for `v`
gives the bulk estimate.
-/

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary754

theorem error_nonneg {terms : List ClockErrorTerm} (hnn : ∀ e ∈ terms, 0 ≤ e.coefficient)
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ clockAdmissibleError terms m x := by
  unfold clockAdmissibleError
  apply List.sum_nonneg
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨e, he, rfl⟩ := hy
  have hb : (1 : ℝ) ≤ e.base := e.base.2
  exact mul_nonneg (mul_nonneg (mul_nonneg (hnn e he) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (pow_nonneg (by linarith) _)) (Real.rpow_nonneg hx _)

end Auxiliary754

end Z6
