module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.SubcriticalSusceptibilityTimeBijectionAfterEntry
import Z6.Assembly.ChiBijection

/-! # Subcritical susceptibility time after entry -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

/-- The endpoint limit is expressed in the extended nonnegative intensity carrier, with the filter
restricted to the subcritical tail after entry. -/
theorem subcritical_susceptibility_time_bijection_after_entry
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L ∧
      let I : Set ℝ≥0 := {β | β₀ ≤ β ∧ (β : ℝ≥0∞) < criticalIntensity L}
      let t : ℝ≥0 → ℝ := fun β => flowTime L β
      StrictMonoOn t I ∧ Set.BijOn t I (Set.Ici (entryS0 L)) ∧
      Tendsto (fun β : ℝ≥0 => (β : ℝ≥0∞)) (comap t atTop ⊓ 𝓟 I)
        (𝓝[<] (criticalIntensity L)) := by
  exact subcritical_susceptibility_time_bijection_after_entry_of_inputs
    (fun L' hL' => chi_bijection (L := L') hL') hL

end Z6
