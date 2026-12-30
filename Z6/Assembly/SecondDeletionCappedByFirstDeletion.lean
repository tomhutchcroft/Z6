module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SecondDeletionCappedByFirstDeletion
public import Z6.Assembly.AttachmentRowMarginalAndLossBounds
public import Z6.Assembly.JoiningPairMomentsAndPowerTails

/-! # Assembly of the second deletion capped by the first deletion -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

theorem second_deletion_capped_by_first_deletion (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          ∀ h : ℝ, 1 ≤ h →
            let tail (A : Finset Site) := R A (fun C =>
              if ENNReal.ofReal h < Z C then Z C else 0)
            (∀ A C : Finset Site, A.Nonempty → Disjoint A C →
              loss 2 A C ≤ ENNReal.ofReal (2 * h) * loss 1 A C + tail A) ∧
            volumeBiased L β (finLift (fun A => tail A ^ 2)) ≤
              ENNReal.ofReal (C * G⁻¹ * h ^ (-(j : ℝ))) := by
  exact second_deletion_capped_by_first_deletion_of_inputs
    attachment_row_marginal_and_loss_bounds
    joining_pair_moments_and_power_tails j hj δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
