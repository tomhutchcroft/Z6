module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.ShapeScoreTruncated
import Z6.Assembly.TranscriptScoreMoment
import Z6.Assembly.ExplorationScore

/-!
# Truncated shape-score moments

Apply the conditional bound using the transcript moment and exploration score theorems.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem transcriptScoreMomentInput :
    ∀ (j : ℕ), 1 ≤ j →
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
  intro j hj
  exact transcript_score_moment j hj

/-- **Truncated shape-score moments.** For `j ≥ 1` there is `C_j` such that for every `L`, `β > 0`,
finite `U`, root `u` and `R > 0`: `𝔼^U[|s_U(K)|^(2j) 1(|K| ≤ R)] ≤ C_j (1 + β⁻²)^j R^(j-1)
𝔼^U|K|`. The shape score is `s_U(A) = ∂_β log P_β^U(K_u^U = A)` evaluated at the explored cluster
`K = K_u^U` (`clusterOff`), and `𝔼^U|K|^k = offMoment`. -/
theorem shape_score_truncated (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
      ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j * R ^ (j - 1)) * offMoment L β.toNNReal U 1 u := by
  exact shape_score_truncated_of_inputs transcriptScoreMomentInput @exploration_score j hj

end Z6
