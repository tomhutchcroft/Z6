module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
import Z6.Proofs.SmallSeedBiasedComparison
import Z6.Proofs.SmallSeedStoppedLikelihoodBoundAlt

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

public section

namespace Z6

/-- The volume-biased expectations are at finite susceptibilities, so the upper intensity is
subcritical. For a shape test the finite-sublevel indicator is written inline. -/
theorem small_seed_biased_comparison (q₀ C₀ : ℝ) (hq₀ : 1 < q₀) :
    ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      (βx : ℝ≥0∞) < criticalIntensity L →
      ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
      volumeBiased L βx (fun A =>
          if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
        ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
          volumeBiased L βy f ^ (1 - 1 / q₀) := by
  exact small_seed_biased_comparison_of_inputs
    small_seed_stopped_likelihood_bound q₀ C₀ hq₀

end Z6
