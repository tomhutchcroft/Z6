module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
import Z6.Proofs.SmallSeedStoppedLikelihoodBound
import Z6.Proofs.SmallSeedTiltedQueryBounds
import Z6.Proofs.GhostHittingIntensityComparisonAlt

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

public section

namespace Z6

/-- The exhaustion condition is only on the support of the positive-rate percolation model. No
subcriticality premise is imposed on this unnormalized estimate. -/
theorem small_seed_stopped_likelihood_bound (r C₀ : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
      ∀ next : List (Bond × Bool) → Option Bond,
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let cap := ⌊R⌋₊ + 1
      let N := rangeCount L * cap
      (∀ ω m e, next (run ω m) = some e →
        e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
          (∀ x ∈ e.1, x ∉ U) ∧
          ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
      (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
      (∀ ω, next (run ω N) = none) →
      (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
        (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
      let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
      let ratio := fun T : List (Bond × Bool) =>
        (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ((clusterOff U ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
        ENNReal.ofReal C * offMoment L βy U 1 u := by
  exact small_seed_stopped_likelihood_bound_of_inputs
    small_seed_tilted_query_bounds
    (fun L β₁ β₂ hβ₁ hβ₂ h hh hhalf U u =>
      ghost_hitting_intensity_comparison (L := L) (β₁ := β₁) (β₂ := β₂)
        hβ₁ hβ₂ h hh hhalf U u)
    r C₀ hr

end Z6
