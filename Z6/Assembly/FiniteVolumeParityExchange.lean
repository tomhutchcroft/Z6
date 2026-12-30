module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FiniteVolumeParityExchange
public import Z6.Proofs.PrescribedClustersProbabilityInVolume
public import Z6.Proofs.EvenOverlapBoundaryFormula

/-!
# Finite-volume parity exchange

The prescribed cluster probability and the even overlap boundary formula
supply the two inputs to the finite-volume identity.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- Other label constraints, contacts and marks multiply both sides by the same weight. -/
theorem finite_volume_parity_exchange (L : ℕ) (β : ℝ≥0) (V : Finset (Fin 6 → ℤ))
    (g : ContactGraph) (r : Fin g.n → Fin 6 → ℤ) :
    let Tuple := Fin g.n → Finset (Fin 6 → ℤ) × Finset Bond
    let μ := percolationMeasure L β
    let event := fun (D : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (q : Tuple) (i : Fin g.n) =>
      let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
      r i ∈ D ∧ cluster σ (r i) = ((q i).1 : Set (Fin 6 → ℤ)) ∧
        ∀ e, e ∈ (q i).2 ↔ (∀ x ∈ e.1, x ∈ (q i).1) ∧ σ e = true
    let joint := fun D (q : Tuple) p => μ {ω |
      Set.InjOn (fun i => (q i).1) (g.parityClass p : Set (Fin g.n)) ∧
        ∀ i ∈ g.parityClass p, event D ω q i}
    let I := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
      (∏ i ∈ g.parityClass false, μ {ω | event D ω q i}) *
        joint (D \ g.evenUnion (fun i => (q i).1)) q true
    let J := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
      joint D q true * ∏ i ∈ g.parityClass false,
        μ {ω | event (D \ g.oddUnion (fun j => (q j).1)) ω q i}
    let tilt := fun q : Tuple => ENNReal.ofReal
      (Real.exp (-(β : ℝ) * sharedBoundary L g (fun i => (q i).1)))
    ∀ q, I V q = J V q * tilt q ∧
      ((∃ i j, g.odd i ≠ g.odd j ∧ ¬ Disjoint (q i).1 (q j).1) → I V q = 0 ∧ J V q = 0) := by
  exact finite_volume_parity_exchange_of_inputs
    (fun L β D m => prescribed_clusters_probability_in_volume L β D (m := m))
    even_overlap_boundary_formula L β V g r

end Z6
