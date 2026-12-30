module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.ShapeScoreWeighted
import Z6.Assembly.ShapeScoreTruncated

/-! # Volume-weighted truncated shape-score moments -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Volume-weighted truncated shape-score moments.** For `j ≥ 1` there is `C_j` such that for every
`L`, `β > 0`, finite `U`, root `u` and `R > 0`: `𝔼^U[|K| |s_U(K)|^j 1(|K| ≤ R)] ≤ C_j (1 +
β⁻²)^(j/2) R^(j/2) 𝔼^U|K|`. The shape score is `s_U(A) = ∂_β log P_β^U(K_u^U = A)` evaluated at
the explored cluster `K = K_u^U` (`clusterOff`), and `𝔼^U|K|^k = offMoment`. -/
theorem shape_score_weighted (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
      ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ENNReal.ofReal (((clusterOff U ω u).encard : ℝ≥0∞).toReal *
            |deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ j) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) *
          offMoment L β.toNNReal U 1 u := by
  exact shape_score_weighted_of_inputs shape_score_truncated j hj

end Z6
