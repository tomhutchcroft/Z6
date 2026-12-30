module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.PairDeletionSquareLeMarkedContactLoss
import Z6.Assembly.AttachmentDeletionCovarianceIdentity
import Z6.Assembly.MomentGenerator
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ExteriorDeletionLossNonneg

/-! # Assembly of the deletion square and marked contact loss bound -/

public section

open scoped NNReal ENNReal

namespace Z6

theorem pair_deletion_square_le_marked_contact_loss (i j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
                  let rhs := E (fun A C => mark i (j + m - 1) A C * Y A C * loss m A C)
                  rhs < ⊤ ∧ E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤ rhs := by
  exact pair_deletion_square_le_marked_contact_loss_of_inputs
    (fun L hL β hβ A m hm f =>
      @attachment_deletion_covariance_identity L hL β hβ A m hm f)
    (fun L hL β hβ => @moment_generator L hL β hβ)
    (fun L β A x E hE => @cluster_conditioning_indep L β A x E hE)
    (fun L hL β hβ A C hAC m hm =>
      @exterior_deletion_loss_nonneg L hL β hβ A C hAC m hm)
    i j δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
