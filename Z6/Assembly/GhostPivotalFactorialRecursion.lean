module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.GhostPivotalFactorialRecursion
import Z6.Assembly.SwitchingLemma

/-!
# Assembly of the ghost pivotal factorial recursion

The switching lemma supplies the input to the factorial recursion.
-/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

private theorem switchingLemmaInput :
    ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ := by
  intro L hL β hβ0 hβ
  exact switching_lemma (L := L) (β := β) hL hβ0 hβ

/-- The recursion sums over finite unmarked root clusters. For positive mark density an infinite root
cluster has conditional probability zero of being unmarked. -/
theorem ghost_pivotal_factorial_recursion {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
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
    (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), mj 0 U u = (percolationMeasure L β).prod marks {p | hit p.1 p.2 U u}) ∧
      ∀ (j : ℕ), 1 ≤ j → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        mj j U u =
          ∑' A : Finset (Fin 6 → ℤ),
            percolationMeasure L β {ω | clusterOff U ω u = (A : Set (Fin 6 → ℤ))} *
            ENNReal.ofReal ((1 - (h : ℝ)) ^ A.card) *
            ∑' v : {v : Fin 6 → ℤ // v ∉ U ∪ A},
              ENNReal.ofReal (attachWeight L A v) * mj (j - 1) (U ∪ A) v := by
  exact ghost_pivotal_factorial_recursion_of_inputs switchingLemmaInput hL hβ h hh hhalf

end Z6
