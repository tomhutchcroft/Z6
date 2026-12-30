module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.ClockStoppedGrowthLowerBound
import Z6.Proofs.ClockStoppedScaleConsequences

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

/-!
# Clock stopped scale consequences

The unconditional statement is assembled from the stopped scale window and the stopped growth
lower bound.
-/

public section

namespace Z6

/-- The final inverse-scale constant and the range threshold may depend on A. -/
theorem clock_stopped_scale_consequences
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A := by
  exact clock_stopped_scale_consequences_of_inputs
    stopped_scale_window clock_stopped_growth_lower_bound δ M_B c₀ K K' hc₀ hc₀₁

end Z6

end
