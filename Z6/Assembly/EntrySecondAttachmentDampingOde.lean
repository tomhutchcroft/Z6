module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntrySecondAttachmentDampingOdeOfInputs
public import Z6.Proofs.SecondAttachmentVarianceEvolution

/-! # Assembly of the entry second attachment damping ODE -/

public section

open MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal ComplexConjugate

namespace Z6

/-- Take L large after fixing the dyadic hypothesis constants. -/
theorem entry_second_attachment_damping_ode (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K3 := fun β =>
        let τ := twoPoint L β
        J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
      let K4 := fun β =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      te ≤ T →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
        c₀ ≤ flowG L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
        (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
        |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
        (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
      eta2 L βe ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let χ := susceptibility L β
        let m₂ := volumeMoment L β 2
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K2 := J ⋆ᵣ₊ τ2
        let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
        let row := finLift fun A : Finset Site =>
          (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
            finLift (fun C =>
              ENNReal.ofReal (contactLossNum L β 2 A C) +
              2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
              2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
            ∂percolationMeasure L β) / A.card
        let squaredLoss := (1 / 2 : ℝ≥0∞) * rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
            finLift (fun A' => finLift (fun B' =>
              ENNReal.ofReal (contactLossNum L β 2 A' B' + contactLossNum L β 2 B' A') ^ 2) B) A)
        let Y := fun A : Set Site => normalizedVolume L β A
        let n₁ := finLift fun A => attachRate L β 1 A - 1
        let e := fun b : ℝ => (eta2 L b.toNNReal).toReal
        (volumeBiased L β (fun A => row A ^ 2)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * entryJ L * chiReal L β * m₂.toReal) ∧
        squaredLoss ≤ 2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ∧
        2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ≤
          ENNReal.ofReal (C * entryJ L ^ 2 * chiReal L β ^ 2 * m₂.toReal ^ 2) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (Y A ^ 2 * n₁ A ^ 2)) ≤
          ENNReal.ofReal (C * entryR L ^ 2) * eta1 L β + ENNReal.ofReal (C * entryJ L ^ 2) ∧
        m₂ < ⊤ ∧ eta1 L β < ⊤ ∧
        DifferentiableWithinAt ℝ e (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L e β + c * e β ≤ C * (entryR L ^ 2 * (eta1 L β).toReal + entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal
          (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 4 +
          C * entryJ L ^ 2 * entryR L ^ 2) := by
  exact entry_second_attachment_damping_ode_of_inputs
    (fun L hL β hβ => second_attachment_variance_evolution hL hβ)
    c₀ C₀ hc₀ hC₀

end Z6
