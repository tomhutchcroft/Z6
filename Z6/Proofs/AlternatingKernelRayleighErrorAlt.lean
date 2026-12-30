module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Assembly.BoundedMarksBoundaryPairing
public import Z6.Proofs.AlternatingKernelRayleighError

/-! # Rayleigh quotient error for the alternating kernel -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem alternating_kernel_rayleigh_error {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let u := normalizedMark L β θ
    let Bu := markedBlock L β (fun _ _ _ _ => 1) u
    Integrable (fun q => conj (u q.1) * Bu q.1) (rootedLaw L β) ∧
    markVariance L β θ < ⊤ ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β u Bu - markRayleigh L β θ ^ 2‖ ≤
      ((markVariance L β θ).toReal + (boundaryMass L β).toReal) / phi L β θ := by
  exact alternating_kernel_rayleigh_error_of_inputs @bounded_marks_boundary_pairing hL hβ θ

end Z6
