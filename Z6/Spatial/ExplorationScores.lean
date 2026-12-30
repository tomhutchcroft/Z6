module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo

/-! # Exploration scores -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- **Exploration scores.** For every integer `j ≥ 1` there is one `C_j` (uniform in `U`, `β`, `R`,
`L`) for all four assertions: the transcript bound (as in `transcript_score_moment`), the
truncated bounds ana:score-truncated and ana:score-weighted, and the untruncated bound (as in
`shape_score_untruncated`). The shape score is `s_U(A) = ∂_β log P_β^U(K_u^U = A)` evaluated at
the explored cluster `K = K_u^U` (`clusterOff`), and `𝔼^U|K|^k = offMoment`. -/
theorem exploration_scores_of_inputs
    (h_transcript_score_moment :
      ∀ (j : ℕ) (hj : 1 ≤ j),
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
                    ∂percolationMeasure L β.toNNReal)
    (h_shape_score_truncated :
      ∀ (j : ℕ) (hj : 1 ≤ j),
        ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
          ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
              ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
                  (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
            ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j * R ^ (j - 1)) * offMoment L β.toNNReal U 1 u)
    (h_shape_score_weighted :
      ∀ (j : ℕ) (hj : 1 ≤ j),
        ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
          ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
              ENNReal.ofReal (((clusterOff U ω u).encard : ℝ≥0∞).toReal *
                |deriv (fun b : ℝ => Real.log
                  (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ j) ∂percolationMeasure L β.toNNReal ≤
            ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) *
              offMoment L β.toNNReal U 1 u)
    (h_shape_score_untruncated :
      ∀ (j : ℕ) (hj : 1 ≤ j),
        ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
          ∫⁻ ω, ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
                  (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
            ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) * offMoment L β.toNNReal U j u)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ,
      (∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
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
                  ∂percolationMeasure L β.toNNReal) ∧
      (∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
                (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
          ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j * R ^ (j - 1)) * offMoment L β.toNNReal U 1 u) ∧
        ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ENNReal.ofReal (((clusterOff U ω u).encard : ℝ≥0∞).toReal *
              |deriv (fun b : ℝ => Real.log
                (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ j) ∂percolationMeasure L β.toNNReal ≤
          ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) *
            offMoment L β.toNNReal U 1 u) ∧
      ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        ∫⁻ ω, ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
                (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
          ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) * offMoment L β.toNNReal U j u := by
  obtain ⟨Ctranscript, transcriptBound⟩ := h_transcript_score_moment j hj
  obtain ⟨Ctruncated, truncatedBound⟩ := h_shape_score_truncated j hj
  obtain ⟨Cweighted, weightedBound⟩ := h_shape_score_weighted j hj
  obtain ⟨Cuntruncated, untruncatedBound⟩ := h_shape_score_untruncated j hj
  let C := max (max Ctranscript Ctruncated) (max Cweighted Cuntruncated)
  have hTranscript : Ctranscript ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hTruncated : Ctruncated ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hWeighted : Cweighted ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hUntruncated : Cuntruncated ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, ?_, ?_, ?_⟩
  · intro L β hβ U u hu R hR next run disc score hFresh hBoundary hAvoid hStop N
    refine (transcriptBound L β hβ U u hu R hR next hFresh hBoundary hAvoid hStop N).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hTranscript (by positivity))) le_rfl
  · intro L β hβ U u R hR
    constructor
    · refine (truncatedBound L β hβ U u R hR).trans ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTruncated (by positivity))
          (by positivity))) le_rfl
    · refine (weightedBound L β hβ U u R hR).trans ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWeighted (by positivity))
          (by positivity))) le_rfl
  · intro L β hβ U u
    refine (untruncatedBound L β hβ U u).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hUntruncated (by positivity))) le_rfl

end Z6
