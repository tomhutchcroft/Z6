module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwoPointDerivPivotal
import Z6.Evolution.Generator
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# Assembly of the pivotal formula for the two-point function

The inputs are the merger generator formula, box truncation and subcritical uniform integrability.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Pivotal formula.** Below `β_c`, `∂_β τ(x) = ∑_e J(e) P(e closed and pivotal for 0 ↔ x)`
(summable; `J(e) = j` on the bonds in range, `0` otherwise). -/
theorem twoPoint_deriv_pivotal {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Fin 6 → ℤ) :
    Summable (fun e : Bond => bondRate L e *
      (percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) ∧
    HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
      (∑' e : Bond, bondRate L e *
        (percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)
      (Set.Ici 0) β := by
  exact twoPoint_deriv_pivotal_of_inputs.{0}
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂) hL hβ x

end Z6
