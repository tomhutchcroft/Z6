module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Proofs.DeletedTwoPointIntensityDerivativeOfInputs
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Assembly of the deleted two-point intensity derivative -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- At a positive subcritical intensity the real derivative is two-sided. The definition of `sigmaOff`
divides by Gχ². Variation of constants uses both the derivative identity and continuity of the
quotient at each point. -/
theorem deleted_two_point_intensity_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    HasDerivAt (fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal)
      (sigmaOff L β U u v * (flowG L β * chiReal L β ^ 2)) (β : ℝ) ∧
    ContinuousAt (fun b : ℝ => sigmaOff L b U u v) (β : ℝ) := by
  exact deleted_two_point_intensity_derivative_of_inputs
    Z6.box_truncation
    (fun L _hL β₂ _hβ₂ => Z6.subcritical_uniform_integrability _hL _hβ₂)
    hL hβ0 hβ U u v

end Z6
