module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Assembly.StoppedCoarseOperatorProfile
import Z6.Assembly.WideBallOperatorProfile
import Z6.Assembly.WideBallOperatorTail
import Z6.Proofs.GlobalOperatorNormAndSquareIntegralOfInputs
import Z6.Proofs.UnmarkedRunFrequencyIntegralOfInputs

/-! # `unmarked_run_frequency_integral` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate
open Classical
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-- The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem unmarked_run_frequency_integral (q : ℕ) (hq : 352 ≤ q) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
          (sq (B v.val)) ^ (1 / 2 : ℝ)
        let lam := flowLambda L β
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ lam ^ (-1 / 128 : ℝ)}
        let ν := nuMeasure L β
        let h := fun θ => op θ ^ q
        (∫⁻ θ in ball, h θ ∂ν) ≤ ENNReal.ofReal (C * (1 + lam ^ ((q : ℝ) / 288 - 6 / 128))) ∧
        (∫⁻ θ in ballᶜ, h θ ∂ν) ≤ ENNReal.ofReal (C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288)) ∧
        C * G ^ (-(4 : ℤ)) * lam ^ (((q : ℝ) - 2) / 288) ≤ C' ∧
        (∫⁻ θ, h θ ∂ν) ≤ ENNReal.ofReal C' := by
  exact
    have h_stopped_coarse_operator_profile := @Z6.stopped_coarse_operator_profile
    have h_wide_ball_operator_profile := @Z6.wide_ball_operator_profile
    have h_wide_ball_operator_tail := @Z6.wide_ball_operator_tail
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral_of_inputs
        (@h_stopped_coarse_operator_profile)
    @Z6.unmarked_run_frequency_integral_of_inputs (@h_wide_ball_operator_profile)
        (@h_wide_ball_operator_tail) (@h_global_operator_norm_and_square_integral) q hq Cb CopAbs δ
        M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
