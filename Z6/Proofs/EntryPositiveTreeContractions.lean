module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

/-!
# Positive tree contractions

The normalized bound supplies a uniform constant. The scalar and volume contractions
and the spatial kernel bound apply at every subcritical intensity.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- The scalar, volume and spatial contractions hold at every subcritical intensity. Only the
normalized sum uses the square and the two weighted dyadic bounds. -/
theorem entry_positive_tree_contractions_of_inputs
    (h_entry_scalar_volume_loss_tree_contractions :
      ∀ (L : ℕ) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
        24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal)
    (h_entry_spatial_loss_kernel_bound :
      ∀ (L : ℕ) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let K2 := J ⋆ᵣ₊ τ2
      let upper := τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)
      ∀ z, upper z < ⊤ ∧ lossPDisp L β z < ⊤ ∧
        0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ (upper z).toReal)
    (h_entry_normalized_positive_loss_bound :
      ∀ (c₀ C₀ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀),
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let τ3 := τ ⋆ᵣ₊ τ2
        let K2 := J ⋆ᵣ₊ τ2
        let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let χ := chiReal L β
        let G := flowG L β
        let ξ2 := xiSqReal L β
        let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
          boundaryDeficit L β A 1 2
        let q₂ := clusterAverageReal L β D₂
        let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
        let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
        let wR := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
        c₀ ≤ G → c₀ ≤ flowV L β →
        c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
        (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
          ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
          ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
        lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        0 < ξ2 ∧ Summable wR ∧
        scalarLoss / (G ^ 2 * χ ^ 3) +
          volumeLoss / (G ^ 2 * χ ^ 3 * zetaReal L β) +
          (∑' z, wR z) / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let K2 := J ⋆ᵣ₊ τ2
      let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let χ := chiReal L β
      let G := flowG L β
      let ξ2 := xiSqReal L β
      let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2
      let q₂ := clusterAverageReal L β D₂
      let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
      let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
      let wR := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
      lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      interactionSquareDiagram L β < ⊤ ∧ ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0 < ⊤ ∧
      scalarLoss ≤ (3 * susceptibility L β ^ 2 * interactionSquareDiagram L β).toReal ∧
      volumeLoss ≤ (9 * susceptibility L β ^ 4 * interactionSquareDiagram L β +
        24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal ∧
      (let upper := τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)
      ∀ z, upper z < ⊤ ∧ lossPDisp L β z < ⊤ ∧
        0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ (upper z).toReal) ∧
      (
      c₀ ≤ G → c₀ ≤ flowV L β →
      c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
      (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      0 < ξ2 ∧ Summable wR ∧
      scalarLoss / (G ^ 2 * χ ^ 3) +
        volumeLoss / (G ^ 2 * χ ^ 3 * zetaReal L β) +
        (∑' z, wR z) / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L) := by
  obtain ⟨C, hC, hnormalized⟩ := h_entry_normalized_positive_loss_bound c₀ C₀ hc₀ hC₀
  refine ⟨C, hC, fun L hL β hβ => ?_⟩
  obtain ⟨hP, hP2, hI, hI2, _, _, hSquare, hFive, _, _, _, _, hScalar, hVolume⟩ :=
    h_entry_scalar_volume_loss_tree_contractions L β hβ
  exact ⟨hP, hP2, hI, hI2, hSquare, hFive, hScalar, hVolume,
    h_entry_spatial_loss_kernel_bound L β hβ,
    fun hG hV hξlo hξhi hK4 h22 h13 =>
      (hnormalized L hL β hβ hG hV hξlo hξhi hK4 h22 h13).2.2.2.2⟩

end Z6
