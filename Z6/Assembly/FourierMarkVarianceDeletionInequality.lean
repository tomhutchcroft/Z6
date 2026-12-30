module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FourierMarkVarianceDeletionInequality
public import Z6.Proofs.MarkVarianceEvolution

/-! # Assembly of the Fourier mark variance deletion inequality -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem fourier_mark_variance_deletion_inequality
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          ∀ θ : UnitAddTorus (Fin 6),
            let N := markResidual L β θ
            let far := E (fun A C => ‖N C‖ₑ * loss 1 A C)
            let near := E (fun A C => ‖N A‖ₑ * Y A C)
            let sq := E (fun A C => ratio A C * loss 1 A C ^ 2)
            let remK := 4 * far + 2 * near + 2 * sq
            let prodK := fun A => conj (N A) * contactOperator L β N A
            let Q := volumeBiasedComplex L β (fun _ A => prodK A)
            let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
            let damping := 3 + 2 * gRate L β - 2 * (markRayleigh L β θ).re
            ContDiffOn ℝ 1 Avar {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
            markVariance L β θ < ⊤ ∧ remK < ⊤ ∧
            Integrable (fun ω =>
              let A := cluster ω 0
              (((A.encard : ℝ≥0∞).toReal : ℂ) * prodK A)) (percolationMeasure L β) ∧
            timeDeriv L Avar β + damping * Avar β ≤ 3 * Q.re + remK.toReal := by
  exact fourier_mark_variance_deletion_inequality_of_inputs
    (fun {L} hL {β} hβ θ => mark_variance_evolution hL hβ θ) δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
