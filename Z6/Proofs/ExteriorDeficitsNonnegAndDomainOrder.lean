module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-!
# Exterior deficit bounds and domain order

The common-cluster bounds give finiteness and upper bounds at U and nonnegativity at U'. The
lattice order compares the two deficits across these deleted sets.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- The common-cluster event for four labels is tested in the smaller deleted domain. The rooted
moments and the common-cluster moment are finite at subcritical intensity. -/
theorem exterior_deficits_nonneg_and_domain_order_of_inputs
    (h_exterior_deficit_common_cluster_bounds :
      ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (U : Finset (Fin 6 → ℤ)),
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
            (twoPointOff L β U u z * twoPointOff L β U v y).toReal)
    (h_exterior_deficit_domain_order_on_lattice :
      ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (U U' : Finset (Fin 6 → ℤ)) (_hUU' : U ⊆ U'),
        (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ, offDeficit L β U' p q u v ≤ offDeficit L β U p q u v) ∧
        ∀ u z v y : Fin 6 → ℤ, vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y)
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
  obtain ⟨hMom, hVertex⟩ := h_exterior_deficit_common_cluster_bounds L β hβ U
  obtain ⟨hMom', hVertex'⟩ := h_exterior_deficit_common_cluster_bounds L β hβ U'
  obtain ⟨hMomOrder, hVertexOrder⟩ :=
    h_exterior_deficit_domain_order_on_lattice L β hβ U U' hUU'
  constructor
  · intro p q u v
    obtain ⟨hp, hq, hc, _, _, hUpper, _⟩ := hMom p q u v
    obtain ⟨_, _, _, _, hNonneg, _⟩ := hMom' p q u v
    exact ⟨hp, hq, hc, hNonneg, hMomOrder p q u v, hUpper⟩
  · intro u z v y
    exact ⟨(hVertex' u z v y).1, hVertexOrder u z v y, (hVertex u z v y).2.1⟩

end Z6
