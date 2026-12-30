module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FirstSecondAttachRateBounds
public import Z6.Foundations.ClusterConditioning

/-! # Assembly of the first and second attachment rate bounds -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- Deleted-set domination and the total attachment weight give the bounds. -/
theorem first_second_attach_rate_bounds
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
  ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
    attachRate L β 1 A ≤ (flowG L β)⁻¹ ∧
    0 ≤ attachRate L β 2 A ∧ attachRate L β 2 A ≤ (flowG L β)⁻¹ :=
  first_second_attach_rate_bounds_of_inputs
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hβ

end Z6
