module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Assembly.CommonBoundaryMiddleClusterMarginal
public import Z6.Assembly.CommonBoundarySmallRateOverlap
import Z6.Proofs.CommonBoundaryLargeMiddleMass

/-! # Common-boundary mass of large middle clusters -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- This split is on `D ≤ 2`. The preceding marginal bound handles `D > 2`. Large rate means that both
exterior rates exceed one. -/
theorem common_boundary_large_middle_mass
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let μ := boundaryMeasure L β
        let D := attachRate L β 1
        let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
        let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
          mergeRate L C A / ENNReal.ofReal (G * x)
        let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
            (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
        let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        let R (r : ℝ) := (G * x * r) ^ 2
        let high := volumeBiased L β (finLift (H (Set.Ioi 1)))
        let E := {q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) |
          R (1 / 8) < (q.1.card : ℝ) ∧ D q.1 ≤ 2}
        (∫⁻ q in {q ∈ E | 1 < Y q.1 q.2.1 ∧ 1 < Y q.1 q.2.2}, P q ∂μ) ≤ 2 * high ∧
        2 * high ≤ 2 * p₂ ∧
        (∫⁻ q in {q ∈ E | Y q.1 q.2.1 ≤ 1 ∨ Y q.1 q.2.2 ≤ 1}, P q ∂μ) ≤
            ENNReal.ofReal (C₁ / G) * p₂ ∧
        (∫⁻ q in E, P q ∂μ) ≤ 2 * high + ENNReal.ofReal (C₁ / G) * p₂ := by
  exact common_boundary_large_middle_mass_of_inputs
    common_boundary_middle_cluster_marginal common_boundary_small_rate_overlap
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
