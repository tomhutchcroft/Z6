module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryWalkCriticalIntensityLowerBound
import Z6.Proofs.EntryWalkPathDomination

/-!
# Lower bound on the critical intensity from walk domination

The path domination theorem supplies the susceptibility estimate below one.
-/

public section

open scoped DiscreteConvolution NNReal ENNReal

namespace Z6

private lemma pathDominationAdapter (L : ℕ) (β : ℝ≥0) (hβ : β < 1) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
    (∀ z, twoPoint L β z ≤ U z) ∧
      susceptibility L β ≤ ENNReal.ofReal ((1 - (β : ℝ))⁻¹) ∧ susceptibility L β < ⊤ := by
  exact entry_walk_path_domination L β hβ

theorem entry_walk_critical_intensity_lower_bound (L : ℕ) :
    (1 : ℝ≥0∞) ≤ criticalIntensity L ∧ 0 < criticalIntensity L := by
  exact entry_walk_critical_intensity_lower_bound_of_inputs pathDominationAdapter L

end Z6
