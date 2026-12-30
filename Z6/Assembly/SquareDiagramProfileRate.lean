module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec8
public import Z6.Defs.EntryStanding
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.StoppedCoarseOperatorProfile
import Z6.Assembly.StoppedFourierSquareTail
import Z6.Assembly.WideBallOperatorProfile
import Z6.Proofs.SquareDiagramProfileRateV2
import Z6.Proofs.UnmarkedCycleAttachmentProfilesOfInputs

/-! # `square_diagram_profile_rate` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-- The stopped unmarked profile used in the square integral requires `EntryStanding` with τe fixed
before the entry constants, and every profileOrder supplies the order-zero entry data. -/
theorem square_diagram_profile_rate (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * flowLambda L β ^ (1 / 4000000 : ℝ) := by
  exact
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_wide_ball_operator_profile := @Z6.wide_ball_operator_profile
    have h_stopped_fourier_square_tail := @Z6.stopped_fourier_square_tail
    have h_stopped_coarse_operator_profile := @Z6.stopped_coarse_operator_profile
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles_of_inputs
        (@h_scalar_fourier_profile_comparison) (@h_wide_ball_operator_profile)
    @Z6.square_diagram_profile_rate_of_inputs_v2 (@h_stopped_fourier_square_tail)
        (@h_unmarked_cycle_attachment_profiles) (@h_stopped_coarse_operator_profile) Cb CopAbs δ M
        c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
