module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
import Z6.Assembly.CommonBoundaryMassBound
import Z6.Assembly.FixedRangeOperatorProfileLimit
import Z6.Assembly.StoppedCoarseOperatorProfile
import Z6.Assembly.WideBallOperatorProfile
import Z6.Assembly.WideBallOperatorTail
import Z6.Proofs.GlobalOperatorNormAndSquareIntegralOfInputs
import Z6.Proofs.MarkContractionAtThreeFifthsOfInputs
import Z6.Proofs.StoppedAttachmentOperatorApproximationOfInputs

/-! # `mark_contraction_at_three_fifths` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

/-- H2 supplies the threshold on the below-entry segment of the lookback.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. Here the tolerance is fixed small first: ∃ τe₀, then 0 < τ ≤ τe₀. -/
theorem mark_contraction_at_three_fifths (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ R > (0 : ℝ), ∃ a > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τ Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      R ≤ torusFreqNorm θ * corrLength L β → a * flowLambda L β ^ (3 / 5 : ℝ) ≤ phi L β θ →
          ‖markRayleigh L β θ‖ ≤ τ := by
  exact
    have h_stopped_coarse_operator_profile := @Z6.stopped_coarse_operator_profile
    have h_fixed_range_operator_profile_limit := @Z6.fixed_range_operator_profile_limit
    have h_wide_ball_operator_profile := @Z6.wide_ball_operator_profile
    have h_wide_ball_operator_tail := @Z6.wide_ball_operator_tail
    have h_common_boundary_mass_bound := @Z6.common_boundary_mass_bound
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral_of_inputs
        (@h_stopped_coarse_operator_profile)
    have h_stopped_attachment_operator_approximation := @Z6.stopped_attachment_operator_approximation_of_inputs
        (@h_stopped_coarse_operator_profile) (@h_fixed_range_operator_profile_limit)
        (@h_wide_ball_operator_profile) (@h_wide_ball_operator_tail)
        (@h_global_operator_norm_and_square_integral)
    @Z6.mark_contraction_at_three_fifths_of_inputs (@h_common_boundary_mass_bound)
        (@h_stopped_attachment_operator_approximation) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss
        rowDecay rowWindow rowPower rowWidth

end Z6
