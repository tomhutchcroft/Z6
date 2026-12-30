module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.JoiningPairVolumeMoment
public import Z6.Assembly.AttachmentRowMarginalAndLossBounds
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.AttachmentNormalization

/-! # Assembly of the joining pair volume moment -/

public section

open scoped NNReal ENNReal

namespace Z6

theorem joining_pair_volume_moment (q : ℝ) (hq : 0 ≤ q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal C := by
  exact joining_pair_volume_moment_of_inputs
    attachment_row_marginal_and_loss_bounds
    (fun n δ M c₀ K K' hc₀ hc₀1 => stopped_normalized_volume_moments n δ M c₀ K K' hc₀ hc₀1)
    (fun L hL β hβ => attachment_normalization hL hβ)
    q hq δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
