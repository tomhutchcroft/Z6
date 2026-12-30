module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.PhasedAttachmentDeletionLossBound

/-! # Assembly of the deleted mean phased attachment volume -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- The operator residual at negative frequency has the same Rayleigh coefficient by symmetry. -/
theorem deleted_mean_phased_attachment_volume
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (B U : Finset (Fin 6 → ℤ)) (hBU : Disjoint B U) (hB : B.Nonempty)
    (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (w : Space) : UnitAddTorus (Fin 6) := fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del := (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
      (gx * B.card : ℝ)
    let terms (ω : Bond → Bool) := fun C : clustersOff (U ∪ B) ω =>
      ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume (-k)) C
    (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' C, terms ω C) μ ∧
    (∫ ω, ∑' C, terms ω C ∂μ) =
      (gx : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) B +
        (B.card : ℂ) * (markResidual L β (θ (-k)) B - del)) := by
  exact deleted_mean_phased_attachment_volume_of_inputs
    (fun L hL β hβ θ f g hf hg hf2 hg2 =>
      contactOperator_self_adjoint hL hβ θ f g hf hg hf2 hg2)
    (fun L β A x _E hE => cluster_conditioning_indep L β A x hE)
    (fun L hL β hβ A C hAC m hm =>
      exterior_deletion_loss_nonneg hL hβ A C hAC m hm)
    (fun L hL β hβ B U hBU hB =>
      phased_attachment_deletion_loss_bound L hL β hβ B U hBU hB)
    L hL β hβ B U hBU hB k

end Z6
