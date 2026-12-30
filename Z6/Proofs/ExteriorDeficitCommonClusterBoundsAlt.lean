module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.ExteriorDeficitCommonClusterBounds
import Z6.Proofs.IncreasingDistinctClusterComparisonAlt

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

/-! # Common-cluster bounds on exterior deficits -/

public section

namespace Z6

/-- The two upper bounds use the common-cluster term in the same deleted domain. -/
theorem exterior_deficit_common_cluster_bounds
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) :
    let μ := percolationMeasure L β
    (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
      let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
      let joint := ∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ^ (p : ℕ) *
        ((clusterOff U ω v).encard : ℝ≥0∞) ^ (q : ℕ) ∂μ
      let deficit := offDeficit L β U p q u v
      offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧ joint < ⊤ ∧
      0 ≤ deficit ∧ deficit ≤ common.toReal ∧
      common.toReal - deficit =
        joint.toReal - (offMoment L β U p u).toReal * (offMoment L β U q v).toReal) ∧
    ∀ u z v y : Fin 6 → ℤ,
      let common := μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u}
      let joint := μ {ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v}
      let deficit := vertexDeficit L β U u z v y
      0 ≤ deficit ∧ deficit ≤ common.toReal ∧
      common.toReal - deficit = joint.toReal -
        (twoPointOff L β U u z * twoPointOff L β U v y).toReal := by
  exact exterior_deficit_common_cluster_bounds_of_inputs
    (fun L β hβ m D r hr =>
      @increasing_distinct_cluster_comparison L β hβ m D r hr)
    L β hβ U

end Z6
