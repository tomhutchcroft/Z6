module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-! # Small clusters at two intensities -/

public section

open Classical
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
/-- The biased-law assertion is subcritical (the normalization is by finite susceptibilities). The
stopped likelihood assertion applies at arbitrary intensities in the displayed range. -/
theorem small_seed_intensity_and_likelihood_of_inputs
    (h_small_seed_biased_comparison :
      ∀ (q₀ C₀ : ℝ) (hq₀ : 1 < q₀),
        ∃ C : ℝ,
          ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
          1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
          ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
          (βx : ℝ≥0∞) < criticalIntensity L →
          ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
          volumeBiased L βx (fun A =>
              if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
            ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
              volumeBiased L βy f ^ (1 - 1 / q₀))
    (h_small_seed_stopped_likelihood_bound :
      ∀ (r C₀ : ℝ) (hr : 1 ≤ r),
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
            ENNReal.ofReal C * offMoment L βy U 1 u)
    (C₀ : ℝ) :
    (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      (βx : ℝ≥0∞) < criticalIntensity L →
      ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
      volumeBiased L βx (fun A =>
          if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
        ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
          volumeBiased L βy f ^ (1 - 1 / q₀)) ∧
    ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ,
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
  exact ⟨fun q₀ hq₀ => h_small_seed_biased_comparison q₀ C₀ hq₀,
    fun r hr => h_small_seed_stopped_likelihood_bound r C₀ hr⟩

end Z6
