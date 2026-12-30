module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockEntryReciprocalCouplingAndLogWindow
import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the clock entry reciprocal coupling and log window -/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

/-- The comparison holds on the stop, and the deterministic time-minus-log bound holds on the whole
real half-line from s₀ using s₀ = (1 + log D_L)². -/
theorem clock_entry_reciprocal_coupling_and_log_window
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∀ A : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let timeMinusLog (t : ℝ) := t - A * Real.log (C * ((rangeCount L : ℝ) + t))
      StrictMonoOn timeMinusLog (Set.Ici (entryS0 L)) ∧
      (∀ t : ℝ, entryS0 L ≤ t → entryS0 L / 2 < timeMinusLog t) ∧
      ∀ T : ℝ, EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          0 < flowLambda L β ∧
          (flowLambda L β)⁻¹ ≤ C * ((rangeCount L : ℝ) + flowTime L β) := by
  exact clock_entry_reciprocal_coupling_and_log_window_of_inputs
    stopped_scale_window δ M_B c₀ K K' hc₀ hc₀₁

end Z6
