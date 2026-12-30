module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Foundations.Brackets
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.CovarianceSign

/-!
# Fourier mark variance deletion inequality

The conditional form takes the mark variance evolution as a hypothesis and packages its three
finiteness statements into finiteness of the remainder.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem fourier_mark_variance_deletion_inequality_of_inputs
    (h_mark_variance_evolution : ∀ {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let Site := Fin 6 → ℤ
    let N := markResidual L β θ
    let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
    let loss := fun A C => finLift (fun A' => finLift (fun C' =>
      ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
    let far := E (fun A C => ‖N C‖ₑ * loss A C)
    let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
    ContDiffOn ℝ 1 Avar {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
    markVariance L β θ < ⊤ ∧ far < ⊤ ∧ near < ⊤ ∧ sq < ⊤ ∧
    Integrable (fun ω =>
      let A := cluster ω 0
      (((A.encard : ℝ≥0∞).toReal : ℂ) * (conj (N A) * contactOperator L β N A)))
      (percolationMeasure L β) ∧
    timeDeriv L Avar β + (3 + 2 * gRate L β - 2 * (markRayleigh L β θ).re) * Avar β ≤
      3 * (volumeBiasedComplex L β (fun _ A => conj (N A) * contactOperator L β N A)).re +
        4 * far.toReal + 2 * near.toReal + 2 * sq.toReal)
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
  refine ⟨1, fun L hL T _ β hβ _ _ => ?_⟩
  intro Site G χ E Y ratio ell loss θ N far near sq remK prodK Q Avar damping
  obtain ⟨h1, h2, hf, hn, hs, h5, h6⟩ := h_mark_variance_evolution hL hβ θ
  have hrem : remK < ⊤ := by
    have h4 : (4 : ℝ≥0∞) * far < ⊤ := ENNReal.mul_lt_top (by simp) hf
    have h2' : (2 : ℝ≥0∞) * near < ⊤ := ENNReal.mul_lt_top (by simp) hn
    have h3 : (2 : ℝ≥0∞) * sq < ⊤ := ENNReal.mul_lt_top (by simp) hs
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h4, h2'⟩, h3⟩
  have h4 : (4 : ℝ≥0∞) * far < ⊤ := ENNReal.mul_lt_top (by simp) hf
  have h2' : (2 : ℝ≥0∞) * near < ⊤ := ENNReal.mul_lt_top (by simp) hn
  have h3 : (2 : ℝ≥0∞) * sq < ⊤ := ENNReal.mul_lt_top (by simp) hs
  have hr : remK.toReal = 4 * far.toReal + 2 * near.toReal + 2 * sq.toReal := by
    show (4 * far + 2 * near + 2 * sq).toReal = _
    rw [ENNReal.toReal_add (ENNReal.add_lt_top.2 ⟨h4, h2'⟩).ne h3.ne,
      ENNReal.toReal_add h4.ne h2'.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul]
    simp
  refine ⟨h1, h2, hrem, h5, ?_⟩
  rw [hr, ← add_assoc, ← add_assoc]
  exact h6

end Z6
