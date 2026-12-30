module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Proofs.EntryInitialVolumeDriftAlt
import Z6.Proofs.EntrySecondAttachmentDeletionLoss
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Assembly.MomentGenerator
import Z6.Assembly.EntryWalkInitialBounds

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

/-! # Initial volume drift at the entry intensity -/

public section

namespace Z6

theorem entry_initial_volume_drift :
    let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    let majorant (L : ℕ) :=
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L (βe L)
      let τ2 := τ ⋆ᵣ₊ τ
      (⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z) +
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L (βe L)
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      (βe L : ℝ≥0∞) < criticalIntensity L ∧ majorant L < ⊤ ∧
      0 < flowV L (βe L) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
      |vRate L (βe L)| ≤ C * (majorant L).toReal) ∧
    Tendsto (fun L : ℕ => (majorant L).toReal) atTop (𝓝 0) := by
  exact entry_initial_volume_drift_of_inputs
    (fun L hL β hβ A =>
      entry_second_attachment_deletion_loss (L := L) hL (β := β) hβ A)
    (fun L β hβ =>
      entry_marked_two_point_tree_bounds (L := L) (β := β) hβ)
    (fun L hL β hβ =>
      moment_generator (L := L) hL (β := β) hβ)
    entry_walk_initial_bounds

end Z6
