module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryCoarseSpatialCurvature
public import Z6.Assembly.CurvatureIdentity

/-! # Assembly of the entry coarse spatial curvature bound -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

noncomputable section

namespace Z6

/-- The lower bound on G is in force in the corollary. The argument uses pointwise early bounds,
before the later entry history has been established. -/
theorem entry_coarse_spatial_curvature (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β →
      (β : ℝ≥0∞) < criticalIntensity L →
      let G := flowG L β
      let χ := chiReal L β
      let ξ2 := xiSqReal L β
      let F := markProfileF L β
      let gammaTerm := finLift fun A =>
        ((attachMoment L β A 1).toReal - G * χ * A.card) *
          ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2
      let Γ := 4 * clusterAverageReal L β gammaTerm
      1 / 2 ≤ G →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) →
      twoPointMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) →
      sigmaMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
      (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2) →
      0 < ξ2 ∧
      Integrable (fun ω => gammaTerm (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      ContDiff ℝ 4 F ∧ (∀ w, |iteratedDeriv 4 F w| ≤ C) ∧
      (∀ w, |F w| ≤ C * entryJ L ^ 2) ∧
      |iteratedDeriv 2 F 0| ≤ C * entryJ L ∧
      |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L := by
  exact entry_coarse_spatial_curvature_of_inputs @curvature_identity C₀ hC₀

end Z6
