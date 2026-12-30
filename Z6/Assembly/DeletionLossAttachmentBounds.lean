module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.DeletionLossAttachmentBounds
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.ExteriorDeletionLossNonneg
public import Z6.Foundations.ClusterConditioning

/-! # Assembly of the deletion loss attachment bounds -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The two normalizations agree for m = 1, 2. -/
theorem deletion_loss_attachment_bounds (m : ℕ) (hm : m = 1 ∨ m = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        ∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
          0 ≤ contactLossNum L β m A B ∧ 0 ≤ contactLoss L β m A B ∧
          contactLoss L β m A B ≤ C * attachRate L β m A ∧
          C * attachRate L β m A ≤ C / G := by
  exact deletion_loss_attachment_bounds_of_inputs
    stopped_normalized_volume_moments
    (fun L hL β hβ A C hAC m hm => exterior_deletion_loss_nonneg hL hβ A C hAC m hm)
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
    m hm δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
