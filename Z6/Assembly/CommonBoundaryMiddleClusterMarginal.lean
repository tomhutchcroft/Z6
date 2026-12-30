module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.CommonBoundaryMiddleClusterMarginal
import Z6.Assembly.MomentGenerator

/-! # The middle-cluster marginal of the common-boundary measure -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The middle marginal is stated on arbitrary events of finite middle clusters. Each contact-rate
test uses the actual weighted normalized merger rate. -/
theorem common_boundary_middle_cluster_marginal
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let μ := boundaryMeasure L β
        let D := attachRate L β 1
        let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
          mergeRate L C A / ENNReal.ofReal (G * x)
        let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        (∀ C : Finset (Fin 6 → ℤ), C.Nonempty → H Set.univ C = ENNReal.ofReal (D C)) ∧
        μ {q | 2 < D q.1} ≤ 4 * eta1 L β ∧
        ∀ E : Set (Finset (Fin 6 → ℤ)),
          μ {q | q.1 ∈ E} =
            volumeBiased L β (finLift fun C => if C ∈ E then ENNReal.ofReal (D C ^ 2) else 0) ∧
          μ {q | q.1 ∈ E ∧ D q.1 ≤ 2} ≤
            4 * volumeBiased L β (finLift fun C => if C ∈ E then 1 else 0) ∧
          ∀ ℓ : ℝ, 0 ≤ ℓ →
            μ {q | q.1 ∈ E ∧ D q.1 ≤ 2 ∧ ENNReal.ofReal ℓ < Y q.1 q.2.1 ∧
              ENNReal.ofReal ℓ < Y q.1 q.2.2} =
              volumeBiased L β (finLift fun C =>
                if C ∈ E ∧ D C ≤ 2 then H (Set.Ioi (ENNReal.ofReal ℓ)) C ^ 2 else 0) := by
  exact common_boundary_middle_cluster_marginal_of_inputs
    (fun _L hL _β hβ => moment_generator hL hβ) δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
