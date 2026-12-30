module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Assembly.EntryWalkWeightedDyadicBound
import Z6.Proofs.EntryFirstMergerLoss
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Proofs.EntryInitialSpatialScale

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

/-! # Initial spatial scale -/

public section

namespace Z6

/-- The cutoff at one half is for the logarithmic derivative u. -/
theorem entry_initial_spatial_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let t := flowTime L β
        let χ := chiReal L β
        let q := entryQJ L
        (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < flowG L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowS L) (Set.Ici 0) β ∧
        |timeDeriv L (flowS L) β - q / (flowG L β * χ)| ≤ C * entryJ L * q * (1 + t) ∧
        |flowS L β - q * β| ≤ C * entryJ L * q * (1 + t) ^ 2 ∧
        (1 / 2 ≤ (β : ℝ) →
          0 < flowS L β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          |uRate L β| ≤ C * (χ⁻¹ + entryJ L * (1 + t))) := by
  exact entry_initial_spatial_scale_of_inputs
    entry_walk_weighted_dyadic_bound
    (fun L β hβ => entry_first_merger_loss (L := L) (β := β) hβ)
    entry_walk_initial_bounds

end Z6
