module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockStoppedHMassBound
import Z6.Assembly.ExactForcingIdentities

/-! # Assembly of the stopped-clock H mass bound -/

public section

open scoped NNReal ENNReal

namespace Z6

/-- A zero clock parameter tests the whole H mass on the full stop. -/
theorem clock_stopped_H_mass_bound
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 := by
  exact clock_stopped_H_mass_bound_of_inputs
    (fun L hL β hβ0 hβ =>
      exact_forcing_identities (L := L) (β := β) hL hβ0 hβ)
    δ M_B c₀ K K' hc₀ hc₀₁

end Z6
