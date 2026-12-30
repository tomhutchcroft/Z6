module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.GlobalOperatorNormAndSquareIntegralAux
public import Z6.Proofs.GlobalOperatorNormAndSquareIntegral
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.StoppedFourierSquareSublevel
import Z6.Proofs.StoppedFourierSusceptibilityDifference
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.StoppedHistoryAvailability
/-! # Global operator norm and square integral -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
/-- Conditional form of `global_operator_norm_and_square_integral`. The premise
`h_stopped_coarse_operator_profile` is used at tolerance 1/32 to bound the square-diagram ratio. -/
theorem global_operator_norm_and_square_integral_of_inputs
    (h_stopped_coarse_operator_profile :
      ∀ (τ : ℝ) (hτ : 0 < τ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
        (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        open Classical in
        let err := F22.operatorProfileError L
        let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
        let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
        square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
        |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ k, op β k (B β) ≤ 33 / 32) ∧
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4) := by
  refine ⟨1, one_pos, ?_⟩
  intro τe hτe hτe1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨N, hN⟩ := h_stopped_coarse_operator_profile (1 / 32) (by norm_num)
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨No, hNo⟩ := Auxiliary2974.GlobalOperatorNormAndSquareIntegral.stopped_norm δ M c₀ K K' hc₀ hc₀₁
  refine ⟨(1 + 1 / 32) * continuumC4, by unfold continuumC4; positivity,
    max 1 (max N No), ?_⟩
  intro L hL T hS β hβ hentry hT
  have hL1 : 1 ≤ L := by omega
  have hβ0 := NNReal.coe_pos.mp (Auxiliary501.pos_of_entry hL1
    ((half_le_self (sq_nonneg (entryR L))).trans hentry) (NNReal.coe_nonneg β))
  obtain ⟨hH, _, _, _, ho, _, _, hc⟩ := hS
  obtain ⟨_, _, hratio, _⟩ := hN L (by omega) T hH ho (Auxiliary2974.GlobalOperatorNormAndSquareIntegral.cycle_zero hc) β hβ hentry hT
  refine ⟨fun k => hNo L (by omega) T hH β hβ hentry hT k, ?_⟩
  exact (Auxiliary2974.GlobalOperatorNormAndSquareIntegral.hs_le_square hL1 hβ).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (square_integral_bound hL1 hβ0 hβ hratio).2 (by positivity)))

end Z6
