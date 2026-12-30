module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrder
public import Z6.Proofs.ExteriorDeficitCommonClusterBoundsAlt
public import Z6.Assembly.ExteriorDeficitDomainOrderOnLattice

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

/-! # Exterior deficit nonnegativity and domain order -/

public section

namespace Z6

/-- The common-cluster event for four labels is tested in the smaller deleted domain. The rooted
moments and the common-cluster moment are finite at subcritical intensity. -/
theorem exterior_deficits_nonneg_and_domain_order
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U U' : Finset (Fin 6 → ℤ)) (hUU' : U ⊆ U') :
    let μ := percolationMeasure L β
    (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
      let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
      offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
      0 ≤ offDeficit L β U' p q u v ∧
      offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
      offDeficit L β U p q u v ≤ common.toReal) ∧
    ∀ u z v y : Fin 6 → ℤ,
      0 ≤ vertexDeficit L β U' u z v y ∧
      vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
      vertexDeficit L β U u z v y ≤
        (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
          y ∈ clusterOff U ω u}).toReal := by
  exact exterior_deficits_nonneg_and_domain_order_of_inputs
    exterior_deficit_common_cluster_bounds
    exterior_deficit_domain_order_on_lattice
    L β hβ U U' hUU'

end Z6
