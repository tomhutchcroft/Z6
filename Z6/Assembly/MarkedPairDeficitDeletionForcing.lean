module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec2
public import Z6.Foundations.Brackets
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.Rerooting
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.DeletionLossAttachmentBounds
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.PivotalPairAllPowerTail
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.TruncatePairContactLossVolumeMarks
import Z6.Assembly.TwoRootAttachmentDeficitDeletionIdentity
import Z6.Assembly.UnmarkedFirstPairContactLossBound
import Z6.Assembly.UnmarkedMixedReturnGain
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.FixedVolumeMarkPairContactLossBound
import Z6.Proofs.MarkedPairDeficitDeletionForcing
import Z6.Proofs.MixedReturnVolumeMarkTruncation
import Z6.Proofs.PairSecondDeletionVolumeTruncation

/-! # `marked_pair_deficit_deletion_forcing` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-- In the signed deficit identity the outside A mark can be kept (j = 0 in the contact bounds).
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem marked_pair_deficit_deletion_forcing (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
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
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
            let B (A C : Finset Site) :=
              ∑' u : Site, ∑' v : Site, attachWeight L A u * attachWeight L A v *
                (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)
            let exterior (A : Finset Site) (ω : Bond → Bool) :=
              ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift (B A) C
            let outer := finLift (fun A =>
              (Z (A : Set Site)).toReal ^ i * ∫ ω, exterior A ω ∂percolationMeasure L β)
            let signed := clusterAverageReal L β outer / (G ^ 3 * χ ^ 4 * ζ ^ (s + p - 2))
            E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
            E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
            (∀ A : Finset Site,
              (∀ᵐ ω ∂percolationMeasure L β, Summable (fun C : clustersOff A ω =>
                (mergeRate L A C).toReal * finLift (B A) C)) ∧
              Integrable (exterior A) (percolationMeasure L β)) ∧
            Integrable (fun ω => outer (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
              (percolationMeasure L β) ∧
            signed ≤ (E (fun A C => mark i (s - 1) A C * Y A C * loss p A C)).toReal +
                (E (fun A C => mark i (p - 1) A C * Y A C * loss s A C)).toReal ∧
            signed ≤ 2 * C * lam ^ (1 + ca) := by
  exact
    have h_unmarked_mixed_return_gain := @Z6.unmarked_mixed_return_gain
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_deletion_loss_attachment_bounds := @Z6.deletion_loss_attachment_bounds
    have h_stopped_growth_lower_bound := @Z6.stopped_growth_lower_bound
    have h_pivotal_pair_all_power_tail := @Z6.pivotal_pair_all_power_tail
    have h_attachment_row_marginal_and_loss_bounds := @Z6.attachment_row_marginal_and_loss_bounds
    have h_unmarked_first_pair_contact_loss_bound := @Z6.unmarked_first_pair_contact_loss_bound
    have h_truncate_pair_contact_loss_volume_marks := @Z6.truncate_pair_contact_loss_volume_marks
    have h_two_root_attachment_deficit_deletion_identity := @Z6.two_root_attachment_deficit_deletion_identity
    have h_exterior_deletion_loss_nonneg := @Z6.exterior_deletion_loss_nonneg
    have h_mixed_return_volume_mark_truncation := @Z6.mixed_return_volume_mark_truncation_of_inputs
        (@h_unmarked_mixed_return_gain) (@h_stopped_normalized_volume_moments)
        (@h_deletion_loss_attachment_bounds) (@h_stopped_growth_lower_bound)
    have h_pair_second_deletion_volume_truncation := @Z6.pair_second_deletion_volume_truncation_of_inputs
        (@h_mixed_return_volume_mark_truncation) (@h_pivotal_pair_all_power_tail)
        (@h_attachment_row_marginal_and_loss_bounds)
    have h_fixed_volume_mark_pair_contact_loss_bound := @Z6.fixed_volume_mark_pair_contact_loss_bound_of_inputs
        (@h_unmarked_first_pair_contact_loss_bound) (@h_truncate_pair_contact_loss_volume_marks)
        (@h_pair_second_deletion_volume_truncation)
    @Z6.marked_pair_deficit_deletion_forcing_of_inputs
        (@h_two_root_attachment_deficit_deletion_identity)
        (@h_fixed_volume_mark_pair_contact_loss_bound) (@h_exterior_deletion_loss_nonneg) Cb CopAbs
        δ M c₀ K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
