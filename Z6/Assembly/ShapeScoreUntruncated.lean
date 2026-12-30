module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.ShapeScoreUntruncated
import Z6.Assembly.TranscriptScoreMoment
import Z6.Assembly.ShapeScoreTruncated

/-! # Untruncated shape-score moments -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Untruncated shape-score moments.** For `j ≥ 1` there is `C_j` such that for every `L`, `β > 0`,
finite `U` and root `u`: `𝔼^U|s_U(K)|^(2j) ≤ C_j (1 + β⁻²)^j 𝔼^U|K|^j`, on the infinite lattice.
The shape score is `s_U(A) = ∂_β log P_β^U(K_u^U = A)` evaluated at the explored cluster `K =
K_u^U` (`clusterOff`), and `𝔼^U|K|^k = offMoment`. -/
theorem shape_score_untruncated (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      ∫⁻ ω, ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) * offMoment L β.toNNReal U j u := by
  exact shape_score_untruncated_of_inputs
    (fun j hj => transcript_score_moment j hj)
    (fun j hj => shape_score_truncated j hj) j hj

end Z6
