module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryScalarVolumeLossTreeContractions
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Proofs.EntryMarkedTwoPointTreeBounds

/-! # Tree contractions for scalar and volume losses -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

noncomputable section

namespace Z6

theorem entry_scalar_volume_loss_tree_contractions {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
      let J := fun z => ENNReal.ofReal (interaction L z)
      let J2 := J ⋆ᵣ₊ J
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let χ := susceptibility L β
      let h := volumeMarkedTwoPoint L β
      let h₂ := volumeSquaredMarkedTwoPoint L β
      let hτ := h ⋆ᵣ₊ τ
      let qBound := (J2 ⋆ᵣ₊ (τ ⋆ᵣ₊ (fun z => χ * hτ z))) 0
      let q₂Bound := (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ (fun z => χ * hτ z))) 0 +
        (J2 ⋆ᵣ₊ (τ ⋆ᵣ₊ (fun z => 2 * χ * (h ⋆ᵣ₊ h) z + volumeMoment L β 2 * hτ z))) 0
      let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2
      let q₂ := clusterAverageReal L β D₂
      let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
      let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
      lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      qBound < ⊤ ∧ q₂Bound < ⊤ ∧ interactionSquareDiagram L β < ⊤ ∧
      (J2 ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0 < ⊤ ∧
      lossP L β ≤ (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ h)) 0 ∧ lossP2 L β ≤ (J2 ⋆ᵣ₊ (h ⋆ᵣ₊ h₂)) 0 ∧
      lossQ L β ≤ qBound.toReal ∧ q₂ ≤ q₂Bound.toReal ∧
      scalarLoss ≤ (3 * susceptibility L β ^ 2 * interactionSquareDiagram L β).toReal ∧
      volumeLoss ≤ (9 * susceptibility L β ^ 4 * interactionSquareDiagram L β +
        24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal := by
  exact entry_scalar_volume_loss_tree_contractions_of_inputs
    (fun _ _ h => entry_two_root_deficit_bounds h)
    (fun _ _ h => entry_marked_two_point_tree_bounds h) hβ

end Z6
