module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.VarianceEvolutionContDiffOn
import Z6.Proofs.VarianceFinitenessC2
import Z6.Proofs.NearBracketFiniteness
import Z6.Proofs.LossBracketFiniteness
import Z6.Proofs.ContactProductIntegrability
import Z6.Proofs.SecondAttachmentVarianceEvolutionC8
import Z6.Proofs.SecondAttachmentMeansAndVariance
import Z6.Proofs.SecondAttachmentCrossBrackets
import Z6.Proofs.SecondAttachmentFixedSetIntegrability
import Z6.Proofs.SecondAttachmentFixedSetDerivative
import Z6.Proofs.SecondAttachmentCenteringSquareLoss
import Z6.Proofs.SecondAttachmentUnnormalizedDerivative
import Z6.Proofs.SecondAttachmentTimeDerivative
import Z6.Proofs.SecondAttachmentHTermBound
import Z6.Proofs.SecondAttachmentYTermBound
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.ExteriorSameEndDeletionIdentity
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.VolumeForcingIdentity

/-! # Second attachment variance evolution -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
    eta2 L β < ⊤ ∧ near < ⊤ ∧ far < ⊤ ∧ far₁ < ⊤ ∧ sq < ⊤ ∧
    (∀ f ∈ ({cross₁, quad, cross₂} : Set (Set Site → ℝ)),
      Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
        (percolationMeasure L β)) ∧
    timeDeriv L eta β + (3 + 2 * gRate L β + 2 * vRate L β) * eta β ≤
      2 * (1 + vRate L β / 3) * volumeBiasedReal L β cross₁ +
        3 * volumeBiasedReal L β quad + 4 * volumeBiasedReal L β cross₂ +
        2 * near.toReal + 4 * far.toReal + 4 * far₁.toReal + 2 * sq.toReal := by
  refine ⟨second_attachment_variance_evolution_c1 hL hβ, second_attachment_variance_evolution_c2 hL hβ,
    second_attachment_variance_evolution_c3 hL hβ, second_attachment_variance_evolution_c4 hL hβ,
    second_attachment_variance_evolution_c5 hL hβ, second_attachment_variance_evolution_c6 hL hβ,
    second_attachment_variance_evolution_c7 hL hβ, ?_⟩
  exact second_attachment_variance_evolution_c8_of_inputs
    (fun L hL β hβ => second_attachment_means_and_variance_of_inputs
      (fun L hL β hβ => marked_attachment_means hL hβ) hL hβ)
    (fun L hL β hβ => second_attachment_cross_brackets_of_residuals hL hβ)
    (fun L hL β hβ => second_attachment_fixed_set_integrability hL hβ)
    (fun L hL β hβ => second_attachment_fixed_set_hasDerivWithinAt hL hβ)
    (fun L hL β hβ => second_attachment_centering_and_square_loss hL hβ)
    (fun L hL β hβ => second_attachment_unnormalized_derivative_of_centering hL hβ)
    (fun L β => second_attachment_time_derivative_of_unnormalized (L := L) (β := β))
    (fun L hL β hβ => second_attachment_H_term_bound_of_inputs
      (fun L β hβ A m hm => exterior_same_end_deletion_identity hβ A m hm) hL hβ)
    (fun L hL β hβ => second_attachment_Y_term_bound hL hβ)
    (fun L hL β hβ θ f g hf hg hf2 hg2 => contactOperator_self_adjoint hL hβ θ f g hf hg hf2 hg2)
    (fun L hL β hβ => g_forcing_identity hL hβ)
    (fun L hL β hβ => volume_forcing_identity hL hβ)
    (fun L hL β hβ => second_attachment_variance_evolution_c3 hL hβ)
    (fun L hL β hβ => second_attachment_variance_evolution_c4 hL hβ)
    (fun L hL β hβ => second_attachment_variance_evolution_c5 hL hβ)
    (fun L hL β hβ => second_attachment_variance_evolution_c6 hL hβ)
    hL hβ

end Z6
