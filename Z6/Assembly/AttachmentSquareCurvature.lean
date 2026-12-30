module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.AttachmentSquareCurvature
import Z6.Assembly.ContactOperatorSelfAdjoint

/-! # Curvature of the attachment square -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Second derivative of the attachment square.** With `K(w) = ‖T_k X_k‖₂²` at `k = w e₁/ξ`: `-6
K''(0) = 2⟨S₁ T_A - |p_A|²⟩/(G² χ³ ξ²)`. Stated for `L ≥ 1` and `0 < β < β_c`. -/
theorem attachment_square_curvature {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    -6 * iteratedDeriv 2
        (fun w : ℝ => (volumeBiased L β fun K =>
            (‖contactOperator L β (fourierMark (axisFrequency L β w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) 0 =
      2 * clusterAverageReal L β (finLift fun A =>
          (attachMoment L β A 1).toReal * (attachSecondMoment L β A).toReal -
            ‖attachFirstMoment L β A‖ ^ 2) /
        (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β) := by
  exact attachment_square_curvature_of_inputs
    (fun _L hL _β hβ => contactOperator_self_adjoint hL hβ) hL hβ0 hβ

end Z6
