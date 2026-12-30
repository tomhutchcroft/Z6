module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.TranscriptScoreMoment
import Z6.Assembly.ExplorationScore
import Z6.External.MartingaleMoment

/-!
# Transcript score moments

Apply the conditional transcript bound using the exploration score theorem and
the martingale moment inequality.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Transcript score moments.** For `j ≥ 1` there is `C_j` (uniform in `L`, `β`, `U`, `R`) such
that the likelihood score `S_R` of the transcript of any exploration of `K_u^U` stopped when `⌊R⌋ +
1` vertices have been found satisfies `𝔼^U|S_R|^(2j) ≤ C_j (1 + β⁻²)^j 𝔼^U min(|K_u^U|, R + 1)^j`.
On every reached transcript the rule queries no bond twice, queries from a discovered to an
undiscovered vertex, avoids `U`, and stops (`none`) once `⌊R⌋ + 1` vertices are discovered. The
bound is claimed for the transcript after every number `N` of steps. The paper states it for the
transcript of the stopped exploration; that transcript is `run ω N` for all large `N` (after the
stop it no longer changes), so the claim for every `N` implies the paper's by Fatou, and at each
fixed `N` it is the same martingale bound for the score stopped at a bounded time. -/
theorem transcript_score_moment (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ,
      ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
        ∀ R : ℝ, 0 < R → ∀ next : List (Bond × Bool) → Option Bond,
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
          (T.map fun p => if p.2 = true then
              bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                (1 - Real.exp (-(b * bondRate L p.1)))
            else -bondRate L p.1).sum
        (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
        (∀ ω m e, next (run ω m) = some e →
          ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
        (∀ ω m e, next (run ω m) = some e → ∀ x, x ∈ (e : Bond).1 → x ∉ U) →
        (∀ ω m, ⌊R⌋₊ + 1 ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
        ∀ N : ℕ,
          ∫⁻ ω, ENNReal.ofReal (|score β (run ω N)| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
            ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) *
              ∫⁻ ω, min ((clusterOff U ω u).encard : ℝ≥0∞) (ENNReal.ofReal (R + 1)) ^ j
                ∂percolationMeasure L β.toNNReal := by
  exact transcript_score_moment_of_inputs.{0} @exploration_score martingale_moment_inequality j hj

end Z6
