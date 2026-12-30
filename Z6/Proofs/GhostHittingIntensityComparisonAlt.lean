module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
import Z6.Proofs.GhostHittingIntensityComparison
import Z6.Assembly.GhostHittingFreeBoxLimit
import Z6.Assembly.GhostHittingScoreDerivativeBound

/-! # Ghost hitting intensity comparison -/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

theorem ghost_hitting_intensity_comparison (L : ℕ) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂)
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
  exact ghost_hitting_intensity_comparison_of_inputs
    (fun L hL β hβ h hh hhalf U u n N next =>
      ghost_hitting_score_derivative_bound (L := L) hL (β := β) hβ h hh hhalf U u n N next)
    (fun L β₁ β₂ hβ₁ hβ₂ h hh hhalf U u =>
      ghost_hitting_free_box_limit (L := L) (β₁ := β₁) (β₂ := β₂)
        hβ₁ hβ₂ h hh hhalf U u)
    L hβ₁ hβ₂ h hh hhalf U u

end Z6
