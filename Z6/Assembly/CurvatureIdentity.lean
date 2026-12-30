module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.CurvatureIdentity
public import Z6.Assembly.AttachmentSquareCurvature
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.SpatialMomentFlow
public import Z6.Assembly.MarkProfileAttachmentRepresentation
public import Z6.Assembly.SpatialMassFirstDerivative

/-! # Assembly of the curvature identity -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Curvature identity.** With `Γ_S = 4⟨(S₁ - G χ a)(T_A - G χ I_A) - |p_A|²⟩`, `-6 F''(0) = η₁ +
Γ_S/(2 G² χ³ ξ²)`, where `F = markProfileF`. Stated for `L ≥ 1` and `0 < β < β_c`, where `G, χ, ξ >
0`. -/
theorem curvature_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    -6 * iteratedDeriv 2 (markProfileF L β) 0 =
      (eta1 L β).toReal +
        4 * clusterAverageReal L β (finLift fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal -
                  flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) /
          (2 * flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β) := by
  exact curvature_identity_of_inputs
    @attachment_square_curvature
    @moment_generator
    @spatial_moment_flow
    @mark_profile_attachment_representation
    @spatial_mass_first_derivative
    hL hβ0 hβ

end Z6
