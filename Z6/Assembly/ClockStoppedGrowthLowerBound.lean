module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder
public import Z6.Proofs.ClockStoppedGrowthLowerBound
import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the stopped growth lower bound -/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

/-- The exponent is `δ/8`. -/
theorem clock_stopped_growth_lower_bound
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ cₑ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        cₑ * flowLambda L β ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β := by
  exact clock_stopped_growth_lower_bound_of_inputs
    stopped_scale_window δ M_B c₀ K K' hc₀ hc₀₁

end Z6
