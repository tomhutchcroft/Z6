module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockStoppedScaleConsequencesAlt
public import Z6.Assembly.ClockEntryReciprocalCouplingAndLogWindow
public import Z6.Proofs.ClockThinningExactIntensityShift
import Z6.Proofs.ClockThinningPastLogTimeWindow

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

/-! # Clock thinning past log-time window -/

public section

namespace Z6

/-- Each earlier log time is represented by its subcritical intensity. -/
theorem clock_thinning_past_log_time_window
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ z : ℝ, 0 ≤ z → z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
          let t := flowTime L β
          let vₛ := Real.log (1 + 4 * z)
          let p (b : ℝ≥0) := 1 - Real.exp (-((b : ℝ) * entryJ L))
          z < clockScale L β ∧
          ∃ βₛ : ℝ≥0, βₛ ≤ β ∧ flowTime L βₛ = t - vₛ ∧
            (∀ v ∈ Set.Icc 0 vₛ, entryS0 L / 2 ≤ t - v ∧
              ∃ b : ℝ≥0, βₛ ≤ b ∧ b ≤ β ∧ flowTime L b = t - v ∧
                flowLambda L b ≤ 2 * flowLambda L β ∧ flowG L b ≤ 2 * flowG L β) ∧
            flowG L β * chiReal L β * ((β : ℝ) - (βₛ : ℝ)) ≥ 2 * z ∧
            ∃ γ : ℝ≥0, 0 < γ ∧ βₛ ≤ γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) := by
  exact clock_thinning_past_log_time_window_of_inputs
    clock_stopped_scale_consequences
    clock_entry_reciprocal_coupling_and_log_window
    (@clock_thinning_exact_intensity_shift)
    δ M_B c₀ K K' hc₀ hc₀₁

end Z6

end
