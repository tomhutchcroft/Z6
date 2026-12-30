module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PhasedAttachmentDeletionLossBound
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ContactOperatorSelfAdjoint

/-! # Assembly of the phased attachment deletion loss bound -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- At zero it is L₁. -/
theorem phased_attachment_deletion_loss_bound
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (B U : Finset (Fin 6 → ℤ)) (hBU : Disjoint B U) (hB : B.Nonempty) :
    let f (k : EuclideanSpace ℝ (Fin 6)) :=
      fun x => (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)
    let unit := flowG L β * chiReal L β * B.card
    let loss := fun k => (∑' x, f k x) / (unit : ℂ)
    let μ := percolationMeasure L β
    (∀ x y, twoPointOff L β (B ∪ U) x y ≤ twoPointOff L β B x y ∧
      twoPointOff L β B x y - twoPointOff L β (B ∪ U) x y =
        μ {ω | y ∈ clusterOff B ω x ∧ y ∉ clusterOff (B ∪ U) ω x}) ∧
    0 < unit ∧ (∀ k, Summable (f k) ∧ ‖loss k‖ ≤ contactLoss L β 1 B U ∧
      (unit : ℂ) * loss k = ∑' x, f k x) ∧
    loss 0 = (contactLoss L β 1 B U : ℂ) := by
  exact phased_attachment_deletion_loss_bound_of_inputs
    (fun L hL β hβ A C hAC m hm =>
      exterior_deletion_loss_nonneg hL hβ A C hAC m hm)
    (fun L β A x _E hE => cluster_conditioning_indep L β A x hE)
    (fun L hL β hβ θ f g hf hg hf2 hg2 =>
      contactOperator_self_adjoint hL hβ θ f g hf hg hf2 hg2)
    L hL β hβ B U hBU hB

end Z6
