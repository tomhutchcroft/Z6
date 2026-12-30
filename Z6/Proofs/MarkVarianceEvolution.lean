module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Assembly.FourierResidualUnnormalizedDerivative
public import Z6.Assembly.ExteriorSameEndDeletionIdentity
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.ContactOperatorSelfAdjoint
public import Z6.Assembly.ExteriorDeletionLossNonneg
public import Z6.Foundations.FlowVariables
public import Z6.Assembly.FourierAttachmentFixedSetDerivative
public import Z6.Assembly.GForcingIdentity
import Z6.Proofs.MarkVarianceContactIdentity
import Z6.Proofs.MarkVarianceNormalization
import Z6.Proofs.MarkVarianceTimeDerivative
import Z6.Proofs.MarkVarianceHTermBound
import Z6.Proofs.MarkVarianceYTermBound
import Z6.Proofs.MarkVarianceEvolutionC7
import Z6.Proofs.VarianceEvolutionContDiffOn
import Z6.Proofs.VarianceFinitenessC2
import Z6.Proofs.LossBracketFiniteness
import Z6.Proofs.NearBracketFiniteness
import Z6.Proofs.ContactProductIntegrability

/-! # Mark variance evolution -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The real coefficient is the real part of the complex Rayleigh quotient; it is real by
self-adjointness. -/
theorem mark_variance_evolution {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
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
        4 * far.toReal + 2 * near.toReal + 2 * sq.toReal := by
  refine ⟨mark_variance_evolution_c1 hL hβ θ, mark_variance_evolution_c2 hL hβ θ,
    mark_variance_evolution_c3 hL hβ θ, mark_variance_evolution_c4 hL hβ θ,
    mark_variance_evolution_c5 hL hβ θ, mark_variance_evolution_c6 hL hβ θ, ?_⟩
  exact mark_variance_evolution_c7_of_inputs
    (fun L hL β hβ θ => mark_variance_contact_identity hL hβ θ)
    (fun L hL β hβ θ => mark_variance_normalization_of_contact_identity hL hβ θ)
    (fun L β θ V V' hV hVeq hG hχ hG0 hχ0 =>
      mark_variance_time_derivative_of_unnormalized (L := L) (β := β)
        θ V V' hV hVeq hG hχ hG0 hχ0)
    (fun L hL β hβ θ =>
      mark_variance_H_term_bound_of_inputs
        (fun L β hβ A m hm => exterior_same_end_deletion_identity hβ A m hm)
        (fun L hL β hβ θ => fourier_attachment_fixed_set_derivative hL hβ θ) hL hβ θ)
    (fun L hL β hβ θ =>
      mark_variance_Y_term_bound_of_inputs
        (fun L hL β hβ θ => fourier_attachment_fixed_set_derivative hL hβ θ) hL hβ θ)
    (fun L hL β hβ θ => fourier_residual_unnormalized_derivative_c9 hL hβ θ)
    (fun L hL β hβ => g_forcing_identity hL hβ)
    (fun L hL β hβ θ => mark_variance_evolution_c3 hL hβ θ)
    (fun L hL β hβ θ => mark_variance_evolution_c4 hL hβ θ)
    (fun L hL β hβ θ => mark_variance_evolution_c5 hL hβ θ)
    hL hβ θ

end Z6
