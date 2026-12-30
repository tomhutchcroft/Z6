module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockDisplacementPairLossAndMass
import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the clock displacement pair loss and mass bound -/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

/-- The sum identity holds below the threshold, and the normalized bound uses the stop. -/
theorem clock_displacement_pair_loss_and_mass :
    (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      lossP L β < ⊤ ∧ (∑' x : Site, lossPDisp L β x) = lossP L β ∧
      ∀ x : Site, lossPDisp L β x =
        ∫⁻ ω, (if cluster ω 0 ≠ cluster ω x then
          mergeRate L (cluster ω 0) (cluster ω x) ^ 2 else 0) ∂percolationMeasure L β) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          0 < flowG L β ^ 2 * chiReal L β ^ 3 ∧
          lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
            ENNReal.ofReal (C * flowLambda L β)) := by
  exact clock_displacement_pair_loss_and_mass_of_inputs stopped_scale_window

end Z6
