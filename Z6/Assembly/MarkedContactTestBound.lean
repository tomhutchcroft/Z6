module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.MarkedContactTestBound
import Z6.Assembly.MomentGenerator

/-!
# Assembly of the marked contact test bound

The moment generator supplies the sole input to the conditional bound for ana:contact-test.
-/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
/-- The marked measure is evaluated by exposing `C` first, summing out its volume vertex and its
endpoints of the ordered contact bonds via `attachWeight`, and keeping the exterior configuration,
the contact ends in `A`, and its volume vertex `w`. The signed real test `F` is measurable in the
exterior configuration for each fixed cluster and pair of vertices. The inequality is expressed
using the positive and negative parts of `F`. A finite squared-test bound gives a finite absolute
integral. -/
theorem marked_contact_test_bound (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        ν j (fun _ _ _ _ => 1) = pair (fun A C => Y A C ^ j) ∧
          ∀ (i : Fin (j + 1))
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ)
            (hF : ∀ A u w, Measurable fun ω => F ω A u w),
            let Φ₂ := ⨆ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
              (∫⁻ ω, ∑' w : clusterOff U ω u,
                ENNReal.ofReal (F (closeAt U ω) (clusterOff U ω u) u w ^ 2)
                  ∂percolationMeasure L β) /
                susceptibility L β
            let bound := ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) * Φ₂ ^ (1 / 2 : ℝ)
            (Φ₂ < ⊤ → ν j (fun ω A u w => ENNReal.ofReal |F ω A (u i) w|) < ⊤) ∧
              ν j (fun ω A u w => ENNReal.ofReal (F ω A (u i) w)) ≤
                ν j (fun ω A u w => ENNReal.ofReal (-F ω A (u i) w)) + bound := by
  exact marked_contact_test_bound_of_inputs
    (fun _L hL _β hβ => moment_generator hL hβ) j hj δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
