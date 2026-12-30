module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The three forcing identities together below criticality. -/
theorem exact_forcing_identities_of_inputs
    (h_g_forcing_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
      lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      gRate L β = 2 * (eta1 L β).toReal -
        ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3))
    (h_volume_forcing_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
          boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2 =
        6 * secondBiasedVar L β (attachRate L β 1) +
          6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
          (3 * (lossP2 L β).toReal +
              6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β))
    (h_spatial_forcing_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      Integrable (fun ω => finLift (fun A =>
          ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
              ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
      derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
        (4 * clusterAverageReal L β (finLift fun A =>
              ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                  ((attachSecondMoment L β A).toReal -
                    flowG L β * chiReal L β * clusterInertia A) -
                ‖attachFirstMoment L β A‖ ^ 2) -
            ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
          (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
      lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      gRate L β = 2 * (eta1 L β).toReal -
        ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
          boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2 =
        6 * secondBiasedVar L β (attachRate L β 1) +
          6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
          (3 * (lossP2 L β).toReal +
              6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      Integrable (fun ω => finLift (fun A =>
          ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
              ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
      derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
        (4 * clusterAverageReal L β (finLift fun A =>
              ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                  ((attachSecondMoment L β A).toReal -
                    flowG L β * chiReal L β * clusterInertia A) -
                ‖attachFirstMoment L β A‖ ^ 2) -
            ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
          (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)) := by
  exact ⟨h_g_forcing_identity L hL β hβ, h_volume_forcing_identity L hL β hβ,
    h_spatial_forcing_identity L hL β hβ0 hβ⟩

end Z6
