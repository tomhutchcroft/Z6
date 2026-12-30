module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Assembly.ChiBijection

/-!
# Assembly of the stopped history availability theorem

The inputs are the stopped reciprocal-coupling estimate, the stopped growth lower bound,
and the susceptibility and flow-time bijections.
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The available history is the interval from s₀/2 to T. -/
theorem stopped_history_availability
    (W : ℝ) (hW : 0 ≤ W)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ Ct > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt)) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β := by
  exact stopped_history_availability_of_inputs
    stopped_reciprocal_coupling stopped_growth_lower_bound
    (fun L hL => chi_bijection (L := L) hL) W hW δ M c₀ K K' hc₀ hc₀1

end Z6
