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

/-! # Marked row trace and kernel split -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The row trace input supplies the first conjunct and the positive kernel split supplies the second. -/
theorem marked_row_trace_and_kernel_split_of_inputs
    (h_marked_attachment_row_trace_bound :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
          (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
          ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
          ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
            (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
            (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
              rowSplitConst rowEnvelopeConst : ℝ),
          ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
            EntryStanding L δ M c₀ K K' T
                Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let n := fun θ : UnitAddTorus (Fin 6) =>
            volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
              ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
            (∫⁻ θ, n θ ∂nuMeasure L β) ≤
              ENNReal.ofReal (C * flowLambda L β ^ (-1 / 1000 : ℝ) * flowG L β ^ (-3 / 2 : ℝ)))
    (h_marked_kernel_positive_norm_split :
      ∀ (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
          (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
          ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
          ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
            (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
            (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
              rowSplitConst rowEnvelopeConst : ℝ),
          ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
            EntryStanding L δ M c₀ K K' T
                Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
                rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
                rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
                rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∃ q₀ q₁ : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ q₀ x ∧ 0 ≤ q₁ x ∧
              markedKernel L β x = q₀ x + q₁ x) ∧
              scaledNorm L β 3 q₀ ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (-ε / 8)) ∧
              scaledNorm L β 2 q₁ ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (7 / 100 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      (let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal (C * flowLambda L β ^ (-1 / 1000 : ℝ) * flowG L β ^ (-3 / 2 : ℝ))) ∧
      ∃ q₀ q₁ : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ q₀ x ∧ 0 ≤ q₁ x ∧
        markedKernel L β x = q₀ x + q₁ x) ∧
        scaledNorm L β 3 q₀ ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (-ε / 8)) ∧
        scaledNorm L β 2 q₁ ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (7 / 100 : ℝ)) := by
  obtain ⟨τtrace, hτtrace, traceBound⟩ :=
    h_marked_attachment_row_trace_bound Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τsplit, hτsplit, splitBound⟩ :=
    h_marked_kernel_positive_norm_split ε hε Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τtrace τsplit, lt_min hτtrace hτsplit, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, Ltrace, htrace⟩ :=
    traceBound τe hτe (le_min_iff.mp hτle).1 Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
      Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₀, hC₀, C₁, hC₁, Lsplit, hsplit⟩ :=
    splitBound τe hτe (le_min_iff.mp hτle).2 Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
      Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨C, hC, C₀, hC₀, C₁, hC₁, max Ltrace Lsplit, ?_⟩
  intro L hL T hstanding β hβ hentry hT
  exact ⟨htrace L (max_le_iff.mp hL).1 T hstanding β hβ hentry hT,
    hsplit L (max_le_iff.mp hL).2 T hstanding β hβ hentry hT⟩

end Z6
