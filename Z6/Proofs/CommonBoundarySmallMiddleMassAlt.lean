module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SmallSeedIntensityAndLikelihoodAlt
public import Z6.Assembly.BetaDifferenceOnCommonBoundaryWindow
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Proofs.CommonBoundarySmallMiddleMass

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

/-- The cutoff is the real radius `(G χ r)²` compared with the site count. No rounding of the
susceptibility fraction or size threshold is needed. -/
theorem common_boundary_small_middle_mass
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        let R (r : ℝ) := (G * x * r) ^ 2
        let rstar := d ^ (3 / 5 : ℝ)
        volumeBiased L β (fun C =>
            if (C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (R rstar) then 1 else 0) ≤
          ENNReal.ofReal (C₁ * rstar) := by
  exact common_boundary_small_middle_mass_of_inputs
    small_seed_intensity_and_likelihood beta_difference_on_common_boundary_window
    stopped_scale_window δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
