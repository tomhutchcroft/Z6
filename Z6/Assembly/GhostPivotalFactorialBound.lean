module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.GhostPivotalFactorialBound
import Z6.Assembly.GhostPivotalFactorialRecursion
import Z6.Assembly.GhostHittingScoreDerivativeBound

/-! # Assembly of the ghost pivotal factorial bound -/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- The lattice moment is the limit of the finite-box formulation. On a hit, a finite path to one
discovered mark bounds the possible pivotal set, and finite witness paths for the nonpivotal bonds
on that path give eventual stabilization. -/
theorem ghost_pivotal_factorial_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2) :
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let marks : Measure ((Fin 6 → ℤ) → Bool) :=
        Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
    let hit : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Finset (Fin 6 → ℤ) →
          (Fin 6 → ℤ) → Prop := fun ω η U u => ∃ v ∈ clusterOff U ω u, η v = true
    let mj : ℕ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun j U u =>
        ENNReal.ofReal (a ^ j) *
          (∫⁻ p in {p | hit p.1 p.2 U u},
            (({e : Bond | closeAt U p.1 e = true ∧
                ¬ ∃ v ∈ clusterOff U (Function.update p.1 e false) u, p.2 v = true} :
                  Set Bond).ncard.choose j : ℝ≥0∞)
                ∂(percolationMeasure L β).prod marks)
    ∀ (j : ℕ) (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        mj j U u ≤ (percolationMeasure L β).prod marks {p | hit p.1 p.2 U u} *
          ENNReal.ofReal (((β : ℝ) * Real.sqrt (h : ℝ))⁻¹ ^ j) := by
  exact ghost_pivotal_factorial_bound_of_inputs
    (fun L hL β hβ h hh hhalf =>
      ghost_pivotal_factorial_recursion (L := L) (β := β) hL hβ h hh hhalf)
    (fun L hL β hβ h hh hhalf U u n N next =>
      ghost_hitting_score_derivative_bound (L := L) (β := β)
        hL hβ h hh hhalf U u n N next)
    hL hβ h hh hhalf

end Z6
