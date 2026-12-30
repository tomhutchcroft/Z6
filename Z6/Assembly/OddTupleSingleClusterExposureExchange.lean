module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.OddTupleSingleClusterExposureExchange
public import Z6.Proofs.PrescribedClustersProbabilityInVolume

/-!
# Assembly of the odd-tuple exposure exchange

The exchange follows from the finite-volume probability formula for prescribed clusters.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- The odd shape is a tuple of distinct specified clusters. The domain may be the whole lattice or a
deleted domain. -/
theorem odd_tuple_single_cluster_exposure_exchange (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) {m : ℕ} (O : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (hr : ∀ i, r i ∈ O i) (hv : v ∈ E) (hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
    (hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hOE : ∀ i, Disjoint (O i) E) :
    let U := Finset.univ.biUnion O
    let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.1, x ∈ S then ω e else false
    let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
    let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
    let μ := percolationMeasure L β
    μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
      μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)) := by
  exact odd_tuple_single_cluster_exposure_exchange_of_inputs
    (fun L' β' V n A q σ hq hV hA =>
      prescribed_clusters_probability_in_volume L' β' V (m := n) A q σ hq hV hA)
    L β D O r E v hr hv hO hE hd hOE

end Z6
