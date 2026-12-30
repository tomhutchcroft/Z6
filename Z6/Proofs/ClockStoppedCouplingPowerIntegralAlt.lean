module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.ClockStoppedCouplingPowerIntegral

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

/-! # Clock stopped coupling power integral -/

public section

namespace Z6

/-- The displayed interval integrability uses its intensity Jacobian Gχ. -/
theorem clock_stopped_coupling_power_integral
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ (ε : ℝ), 0 < ε → ∀ βs βt : ℝ≥0, βs ≤ βt →
        (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let f : ℝ → ℝ := fun b => flowLambda L b ^ (1 + ε) * (flowG L b * chiReal L b)
        IntervalIntegrable f volume (βs : ℝ) (βt : ℝ) ∧
        F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt)
          (fun b => flowLambda L b ^ ε) ≤ flowLambda L βs ^ ε / (10 * ε) := by
  exact clock_stopped_coupling_power_integral_of_inputs
    clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁

end Z6

end
