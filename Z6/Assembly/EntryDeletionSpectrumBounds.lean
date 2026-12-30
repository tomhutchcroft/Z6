module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Proofs.EntryDeletionSpectrumBounds
import Z6.Assembly.EntryDeletionOperatorSpectralSupport

/-! # Deletion spectrum bounds from operator spectral support -/

public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

noncomputable section

namespace Z6

theorem entry_deletion_spectrum_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
      let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L β
      let G := flowG L β
      let err := (H + 2 * U).toReal
      let n₂ := finLift (centredD2 L β)
      H + 2 * U < ⊤ ∧ 0 < G ∧ eta2 L β < ⊤ ∧
      (volumeBiased L β fun A => ‖contactOperator L β (fun B => (n₂ B : ℂ)) A‖ₑ ^ 2) ^
        (1 / 2 : ℝ) ≤ ENNReal.ofReal (err / G * Real.sqrt (eta2 L β).toReal) ∧
      ∀ θ : UnitAddTorus (Fin 6),
        let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
        let X := fourierMark θ
        let N := markResidual L β θ
        let A := markVariance L β θ
        0 < phi L β θ ∧ A < ⊤ ∧
        Integrable (fun p => conj (X p.1) * contactOperator L β X p.1) (rootedLaw L β) ∧
        Integrable (fun p => conj (N p.1) * contactOperator L β N p.1) (rootedLaw L β) ∧
        ‖markRayleigh L β θ - Jhat * (phi L β θ / G : ℝ)‖ ≤ err / G ∧
        ‖clusterInner L β N (contactOperator L β N)‖ ≤ err * A.toReal / G ∧
        (1 / 2 ≤ G → 1 / 2 ≤ flowV L β → A + eta2 L β ≤ ENNReal.ofReal (C * err ^ 2)) := by
  exact entry_deletion_spectrum_bounds_of_inputs
    (fun _ hL _ hβ => entry_deletion_operator_spectral_support hL hβ)

end Z6
