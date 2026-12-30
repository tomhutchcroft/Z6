module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

/-! # Critical intensity bound from walk domination -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
theorem entry_walk_critical_intensity_lower_bound_of_inputs
    (h_entry_walk_path_domination : ∀ (L : ℕ) (β : ℝ≥0) (hβ : β < 1),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
      (∀ z, twoPoint L β z ≤ U z) ∧
        susceptibility L β ≤ ENNReal.ofReal ((1 - (β : ℝ))⁻¹) ∧ susceptibility L β < ⊤)
    (L : ℕ) :
    (1 : ℝ≥0∞) ≤ criticalIntensity L ∧ 0 < criticalIntensity L := by
  have hcritical : (1 : ℝ≥0∞) ≤ criticalIntensity L := by
    apply le_of_forall_lt
    intro a ha
    obtain ⟨β, haβ, hβ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
    have hfinite : susceptibility L β < ⊤ :=
      (h_entry_walk_path_domination L β (ENNReal.coe_lt_one_iff.mp hβ)).2.2
    apply haβ.trans_le
    unfold criticalIntensity
    exact le_iSup₂ (f := fun b (_ : susceptibility L b < ⊤) => (b : ℝ≥0∞)) β hfinite
  exact ⟨hcritical, zero_lt_one.trans_le hcritical⟩

end Z6

end
