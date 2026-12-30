module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.CommonBoundarySmallRateOverlap
import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the small-rate overlap bound -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The exterior rooted sum and both orientations of the contribution are included. -/
theorem common_boundary_small_rate_overlap
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let μ := boundaryMeasure L β
        let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
        let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
          mergeRate L C A / ENNReal.ofReal (G * x)
        let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
            (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
        ∀ (R ℓ : ℝ), 0 < R → 0 ≤ ℓ →
        ∀ E : Set (Finset (Fin 6 → ℤ)), (∀ C ∈ E, R < (C.card : ℝ)) →
        let g (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :=
          ∫⁻ ω, ((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v)
            ∂percolationMeasure L β
        let gSmall (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :=
          ∫⁻ ω, if Y C (clusterOff C ω v) ≤ ENNReal.ofReal ℓ then
            ((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v) else 0
            ∂percolationMeasure L β
        let gSum := clusterAverage L β (finLift fun C =>
          if R < (C.card : ℝ) then
            ∑' v : {v : Fin 6 → ℤ // v ∉ C}, ENNReal.ofReal (attachWeight L C v) * g C v else 0)
        let bound := ENNReal.ofReal ((β : ℝ) * ℓ * G * x ^ 2 / R) * p₂
        (∀ (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ), gSmall C v ≤ ENNReal.ofReal (ℓ * G * x ^ 2)) ∧
        gSum = clusterAverage L β (finLift fun C =>
          if R < (C.card : ℝ) then
            ∫⁻ ω, ∑' A : clustersOff C ω,
              ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A ^ 2
              ∂percolationMeasure L β else 0) ∧
        gSum ≤ ENNReal.ofReal (G ^ 2 * x ^ 3 / R) * p₂ ∧
        (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.1 ≤ ENNReal.ofReal ℓ}, P q ∂μ) ≤ bound ∧
        (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.2 ≤ ENNReal.ofReal ℓ}, P q ∂μ) ≤ bound := by
  exact common_boundary_small_rate_overlap_of_inputs
    stopped_scale_window δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
