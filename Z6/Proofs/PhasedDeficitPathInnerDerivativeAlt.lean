module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Evolution.Generator
public import Z6.Assembly.ExteriorDeficitByRootExposure
public import Z6.Assembly.DeletedMeanPhasedAttachmentVolume
import Z6.Proofs.PhasedDeficitPathInnerDerivative

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

public section
namespace Z6

/-- Freeze the outer law and vary the exterior deficit. The two end insertions give the two appended
paths. The remainder is the sum of the two directed residuals. -/
theorem phased_deficit_path_inner_derivative
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del (k : Space) (B U : Finset Site) :=
      (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
        (gx * B.card : ℝ)
    let rh (k : Space) (U : Finset Site) (u v : Site) := fun ω =>
      finLift (fun B => (B.card : ℂ) * (markResidual L β (θ (-k)) B - del k B U) *
        phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
    let Res (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      (gx : ℂ) * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
          (∫ ω, rh k U u v ω + rh (-k) U v u ω ∂μ)
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let inner (b : ℝ) := rootBracketComplex L β (F16.pathSum L n (fun A =>
      phasedPathEndDeficit L b.toNNReal (A 0) (A (Fin.rev 0)) (pathUnion A) k))
    integH (Res k) ∧
    HasDerivWithinAt inner
      (phasedCycleSum L β (n + 2) 1 k + 2 * phasedPathDeficit L β (n + 1) k +
        (2 * gx : ℝ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
        brH (Res k)) (Ici 0) (β : ℝ) := by
  exact phased_deficit_path_inner_derivative_of_inputs.{0}
    (fun Λ instF instD J hJ f β hβ =>
      @merger_generator_deriv Λ instF instD J hJ f β hβ)
    exterior_deficit_by_root_exposure
    deleted_mean_phased_attachment_volume
    L hL β hβ n k

end Z6

end
