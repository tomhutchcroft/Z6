module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.External.Russo
public import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Assembly: two-stage cluster exploration transcript

Assembled from `two_stage_cluster_exploration_transcript_of_inputs` and
`cluster_conditioning_indep`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- First reveal percolation at the earlier intensity, then query fresh bonds of positive rate with
independent increment configurations. The conditional-law assertion is written as factorization
against measurable events in the earlier configuration after closing at C. -/
theorem two_stage_cluster_exploration_transcript (L : ℕ) (hL : 1 ≤ L)
    (βy β : ℝ≥0) (hβy : βy < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℝ) (ha : 0 < a) (g : (Fin 6 → ℤ) → ℝ) (hg : ∀ x, 0 ≤ g x) (w : (Fin 6 → ℤ)) :
    let Ω := (Bond → Bool) × (Bond → Bool)
    let Transcript := List (Bond × Bool)
    let P : Measure Ω := (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
    let terminal := fun ω : Ω => cluster (fun e => ω.1 e || ω.2 e) w
    let discovered := fun (ω : Bond → Bool) (T : Transcript) =>
      cluster ω w ∪ {v : (Fin 6 → ℤ) | ∃ p ∈ T, p.2 = true ∧ ∃ u ∈ p.1.1, v ∈ cluster ω u}
    ∃ next : (Bond → Bool) → Transcript → Option Bond,
    ∃ far : (Bond → Bool) → Transcript → (Fin 6 → ℤ),
      let run := fun (ω : Ω) (n : ℕ) =>
        (fun T : Transcript => (next ω.1 T).elim T (fun e => T ++ [(e, ω.2 e)]))^[n] []
      let earlier := fun (ω : Ω) (i : ℕ) => cluster ω.1 (far ω.1 (run ω i))
      let Hg := fun C : Set (Fin 6 → ℤ) => ∑' v : C, g ((v : (Fin 6 → ℤ)) - w)
      let v := fun ω i => min (Hg (earlier ω i) / a) 1
      let X := fun (ω : Ω) i => (next ω.1 (run ω i)).elim 0 (fun e => if ω.2 e then (1 : ℝ) else 0)
      let p := 1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L))
      (∀ T e, MeasurableSet {ω : Bond → Bool | next ω T = some e}) ∧
      (∀ T z, MeasurableSet {ω : Bond → Bool | far ω T = z}) ∧
      (∀ (T : Transcript) (e : Bond) (i : ℕ), ∀ A : Set (Bond → Bool), MeasurableSet A →
        let event := {ω : Ω | ω.1 ∈ A ∧ run ω i = T ∧ next ω.1 T = some e}
        P (event ∩ {ω | ω.2 e = true}) = ENNReal.ofReal p * P event) ∧
      (∀ᵐ ω ∂P,
        (∀ i e, next ω.1 (run ω i) = some e →
          0 < bondRate L e ∧ e ∉ (run ω i).map Prod.fst ∧
          ∃ u ∈ discovered ω.1 (run ω i),
            far ω.1 (run ω i) ∉ discovered ω.1 (run ω i) ∧
              e.1 = s(u, far ω.1 (run ω i))) ∧
        ∃ N : ℕ, next ω.1 (run ω N) = none ∧ discovered ω.1 (run ω N) = terminal ω ∧
          (∀ i < N, X ω i = 1 → earlier ω i ⊆ terminal ω) ∧
          (∀ i < N, ∀ j < N, i ≠ j → X ω i = 1 → X ω j = 1 →
            Disjoint (earlier ω i) (earlier ω j)) ∧
          a * (∑ i ∈ Finset.range N, X ω i * v ω i) ≤ Hg (terminal ω) ∧
          (∀ (e : Bond) u v, e.1 = s(u, v) → 0 < bondRate L e → u ∈ terminal ω →
            v ∉ terminal ω → (e, false) ∈ run ω N)) ∧
      ∀ (C : Finset (Fin 6 → ℤ)) (A : Set (Bond → Bool)), MeasurableSet A →
        P {ω | terminal ω = (C : Set (Fin 6 → ℤ)) ∧ closeAt C ω.1 ∈ A} =
          P {ω | terminal ω = (C : Set (Fin 6 → ℤ))} *
            percolationMeasure L βy {ω | closeAt C ω ∈ A} := by
  exact two_stage_cluster_exploration_transcript_of_inputs
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE) L hL βy β hβy hβ a ha g hg w

end Z6
