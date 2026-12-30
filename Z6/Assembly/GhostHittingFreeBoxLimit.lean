module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.GhostHittingFreeBoxLimit
import Z6.Assembly.GhostHittingScoreDerivativeBound

/-!
# Assembly of the ghost hitting free box limit

The ghost hitting score derivative bound discharges the sole input of the conditional theorem.
-/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- The hit event is empty when the root lies outside the box. A hit admits a finite path to a mark,
so the box hit events increase to the lattice event, also above the susceptibility threshold. -/
theorem ghost_hitting_free_box_limit (L : ℕ) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂)
    (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2)
    (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) :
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
      mass β₂ ≤ mass β₁ * factor := by
  exact ghost_hitting_free_box_limit_of_inputs
    (fun L hL β hβ h hh hhalf U u n N next =>
      ghost_hitting_score_derivative_bound (L := L) hL (β := β) hβ h hh hhalf U u n N next)
    L hβ₁ hβ₂ h hh hhalf U u

end Z6
