module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedPositiveLossBounds
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.MomentGenerator
import Z6.Assembly.ExteriorDeletionLossNonneg

/-! # Assembly of the stopped positive loss bounds -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The sharp loss bounds in H4 are absent from EntryHistory; on its interval the provisional variance
and slope bounds also yield them from the exact forcing identity. -/
theorem stopped_positive_loss_bounds
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β := by
  exact stopped_positive_loss_bounds_of_inputs
    (fun _ hL _ hβ => g_forcing_identity hL hβ)
    (fun _ hL _ hβ => deficit_positivity hL hβ)
    (fun _ hL _ hβ => moment_generator hL hβ)
    (fun _ hL _ hβ => exterior_deletion_loss_nonneg hL hβ)
    δ M c₀ K K' hc₀ hc₀1

end Z6
