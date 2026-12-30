module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.BoundedMarksBoundaryPairing
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Assembly.AlternatingClusterKernel

/-! # Assembly of the bounded-marks boundary pairing -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem bounded_marks_boundary_pairing {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
    (hfCov : IsCovariant θ f) (hgCov : IsCovariant θ g)
    (hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
    (hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G) :
    let B := markedBlock L β (fun _ _ _ _ => 1)
    let delta := contactOperator L β (contactOperator L β g) - B g
    (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
      markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) * g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
    Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G := by
  exact bounded_marks_boundary_pairing_of_inputs
    (fun L hL β hβ θ f hf hf₂ =>
      contact_operator_boundary_form hL hβ θ f hf hf₂)
    (fun L hL β hβ θ => alternating_cluster_kernel hL hβ θ)
    hL hβ θ f g F G hfCov hgCov hf hg

end Z6
