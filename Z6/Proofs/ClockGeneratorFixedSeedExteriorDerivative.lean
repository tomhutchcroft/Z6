module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Proofs.ClockAppendedGapSwitching
import Z6.Proofs.ClockFixedSeedDerivativeOfGap

/-!
# Fixed-seed exterior derivative of the clock generator

Assembly of the two chain helpers.
-/

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

public section

namespace Z6

/-- Freeze the seed law at β using seedClockSum and vary only the exterior intensity. The two root
contributions each supply one appended-gap term. The bound uses the first group in ρ_H, with both
directed root insertions. -/
theorem clock_generator_fixed_seed_exterior_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let mixed (b : ℝ≥0) := F18.seedClockSum L β fun F _ x y N =>
      ENNReal.ofReal (clockDeficit L b F 1 1 x y) • Measure.dirac N
    let rootBound := clusterAverageReal L β (finLift fun F =>
      let f := fun A y => clockSigmaOne L β F A * momentDeletionIncrement L β F A 1 y
      ∑ b ∈ F, ∑ c ∈ F, F18.rootErrors L β F b c f f)
    let gaps (N : ℕ) := ∑ j ∈ Finset.range N, φ j
    Integrable φ (clockMuH L β) ∧ Integrable gaps (clockMuH L β) ∧
    Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → Integrable φ (mixed b)) ∧
    ∃ R : ℝ,
      HasDerivWithinAt (fun b : ℝ => ∫ N, φ N ∂mixed b.toNNReal)
        (cycleUnitU L β 3 * clockCycleSource L β φ +
          2 * flowG L β * chiReal L β * (∫ N, φ N ∂clockMuH L β) +
          2 * switchingFactor L β * (∫ N, gaps N ∂clockMuH L β) + R)
        (Set.Ici 0) (β : ℝ) ∧
      |R| ≤ (⨆ N, |φ N|) * rootBound := by
  exact Z6.ClockGeneratorFixedSeedExteriorDerivative.fixed_seed_derivative_of_gap hL hβ0 hβ φ hφ (Z6.ClockGeneratorFixedSeedExteriorDerivative.appended_gap_switching hL hβ0 hβ φ hφ)

end Z6
