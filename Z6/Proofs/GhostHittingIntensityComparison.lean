module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo

/-! # Ghost hitting at two intensities -/

public section

open Classical
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
theorem ghost_hitting_intensity_comparison_of_inputs
    (h_ghost_hitting_score_derivative_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : 0 < β)
        (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2)
        (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (n N : ℕ)
        (next : ((Fin 6 → ℤ) → Bool) → List (Bond × Bool) → Option Bond),
        let marks : Measure ((Fin 6 → ℤ) → Bool) :=
          Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
        let box : ℕ → Set (Fin 6 → ℤ) := fun n => {x | ∀ i, |x i| ≤ (n : ℤ)}
        let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
          if ∀ x ∈ e.1, x ∈ box n then ω e else false
        let hitBox : ℕ → (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Prop :=
          fun n ω η => u ∈ box n ∧ ∃ v ∈ clusterOff U (cfg n ω) u, η v = true
        let massBox : ℕ → ℝ≥0 → ℝ := fun n b =>
          ((percolationMeasure L b).prod marks {p | hitBox n p.1 p.2}).toReal
        let run : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → ℕ → List (Bond × Bool) :=
          fun ω η m =>
            (fun T : List (Bond × Bool) =>
              (next η T).elim T fun e => T ++ [(e, closeAt U (cfg n ω) e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let score : List (Bond × Bool) → ℝ := fun T =>
          (T.map fun p => if p.2 = true then
            bondRate L p.1 * Real.exp (-((β : ℝ) * bondRate L p.1)) /
              (1 - Real.exp (-((β : ℝ) * bondRate L p.1)))
            else -bondRate L p.1).sum
        u ∈ box n → u ∉ U →
        (∀ η η' T, (∀ x ∈ box n, η x = η' x) → next η T = next η' T) →
        (∀ ω η, next η (run ω η N) = none) →
        (∀ ω η m e, next η (run ω η m) = some e →
          e ∉ (run ω η m).map Prod.fst ∧
          (∀ x ∈ e.1, x ∈ box n ∧ x ∉ U) ∧
          ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω η m) ∧ w ∉ disc (run ω η m)) →
        (∀ ω η m, (∃ v ∈ disc (run ω η m), η v = true) → next η (run ω η m) = none) →
        (∀ ω η, hitBox n ω η ↔ ∃ v ∈ disc (run ω η N), η v = true) →
        (∀ ω η η' m, (∀ v ∈ disc (run ω η m), η v = η' v) →
          run ω η' m = run ω η m ∧ next η' (run ω η' m) = next η (run ω η m)) →
        let μ := (percolationMeasure L β).prod marks
        let m := massBox n β
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let m₁ := a * (∫⁻ p in {p | hitBox n p.1 p.2},
            (({e : Bond | closeAt U (cfg n p.1) e = true ∧
                ¬ ∃ v ∈ clusterOff U (Function.update (cfg n p.1) e false) u, p.2 v = true} :
                  Set Bond).ncard : ℝ≥0∞) ∂μ).toReal
        let scoreSq : ((Bond → Bool) × ((Fin 6 → ℤ) → Bool)) → ℝ :=
          fun p => (score (run p.1 p.2 N)) ^ 2
        Integrable scoreSq μ ∧
          HasDerivAt (fun b : ℝ => massBox n b.toNNReal) m₁ (β : ℝ) ∧
          m₁ ≤ Real.sqrt (∫ p, scoreSq p ∂μ) * Real.sqrt (m * (1 - m)) ∧
          Real.sqrt (∫ p, scoreSq p ∂μ) * Real.sqrt (m * (1 - m)) ≤
            m / ((β : ℝ) * Real.sqrt (h : ℝ)))
    (h_ghost_hitting_free_box_limit :
      ∀ (L : ℕ) (β₁ β₂ : ℝ≥0) (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂)
        (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2)
        (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        let marks : Measure ((Fin 6 → ℤ) → Bool) :=
            Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
        let hit : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Finset (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → Prop := fun ω η U u => ∃ v ∈ clusterOff U ω u, η v = true
        let mass : ℝ≥0 → ℝ := fun b =>
            ((percolationMeasure L b).prod marks {p | hit p.1 p.2 U u}).toReal
        let box : ℕ → Set (Fin 6 → ℤ) := fun n => {x | ∀ i, |x i| ≤ (n : ℤ)}
          let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
            if ∀ x ∈ e.1, x ∈ box n then ω e else false
          let hitBox : ℕ → (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Prop :=
            fun n ω η => u ∈ box n ∧ ∃ v ∈ clusterOff U (cfg n ω) u, η v = true
          let massBox : ℕ → ℝ≥0 → ℝ := fun n b =>
            ((percolationMeasure L b).prod marks {p | hitBox n p.1 p.2}).toReal
        let factor := Real.exp (((β₂ : ℝ) - β₁) / ((β₁ : ℝ) * Real.sqrt (h : ℝ)))
        (∀ n, massBox n β₂ ≤ massBox n β₁ * factor) ∧
          (∀ b : ℝ≥0, Tendsto (fun n => massBox n b) atTop (𝓝 (mass b))) ∧
          mass β₂ ≤ mass β₁ * factor)
    (L : ℕ) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂)
    (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2)
    (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) :
    let marks : Measure ((Fin 6 → ℤ) → Bool) :=
        Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
    let hit : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Finset (Fin 6 → ℤ) →
          (Fin 6 → ℤ) → Prop := fun ω η U u => ∃ v ∈ clusterOff U ω u, η v = true
    let mass : ℝ≥0 → ℝ := fun b =>
        ((percolationMeasure L b).prod marks {p | hit p.1 p.2 U u}).toReal
    let factor := Real.exp (((β₂ : ℝ) - β₁) / ((β₁ : ℝ) * Real.sqrt (h : ℝ)))
    mass β₂ ≤ mass β₁ * factor := by
  -- The free-box limit already gives the integrated inequality on the lattice.
  exact (h_ghost_hitting_free_box_limit L β₁ β₂ hβ₁ hβ₂ h hh hhalf U u).2.2

end Z6
