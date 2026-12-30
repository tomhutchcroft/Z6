module

public import Z6.Statements.CriticalIntensity
import Z6.Model.Supercritical

/-!
# The critical intensity is finite

It follows from the supercritical phase (`Z6.exists_susceptibility_eq_top`): every `β` with `χ(β)
< ∞` lies below the `β₁` given there.
-/

public section

open scoped NNReal ENNReal

namespace Z6

theorem criticalIntensity_lt_top (L : ℕ) (hL : 1 ≤ L) : criticalIntensity L < ⊤ := by
  obtain ⟨β₁, hβ₁⟩ := exists_susceptibility_eq_top L hL
  refine lt_of_le_of_lt (b := (β₁ : ℝ≥0∞)) ?_ ENNReal.coe_lt_top
  refine iSup₂_le fun β hβ => ?_
  by_contra hlt
  rw [not_le] at hlt
  exact absurd (hβ₁ β (ENNReal.coe_le_coe.1 hlt.le)).2 hβ.ne

end Z6

end
