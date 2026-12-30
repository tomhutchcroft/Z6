module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.StoppedMarkedEnergyBarrier
import Z6.Assembly.StoppedScaleWindow

/-! # Stopped marked-energy barrier (conditional on the four energy inputs) -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The barrier starts in the bounded-energy and weak-norm window from H1. H2 supplies the preliminary
threshold below entry.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem stopped_marked_energy_barrier_of_inputs
    (h_marked_energy_multiplier_flow : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ E : ℝ × ℝ → ℝ, ContDiff ℝ 1 E →
      let q := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) => (markedKernelHat L b.toNNReal θ).re
      let e := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) =>
        E (torusFreqNorm θ * corrLength L b.toNNReal, b)
      let I := fun b : ℝ => ∫ θ, e b θ * q b θ ^ 2 ∂nuMeasure L b.toNNReal
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      DifferentiableAt ℝ I β ∧
      Integrable (fun θ => e β θ * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => timeDeriv L (fun a => e a θ) β * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * c θ) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * b θ) (nuMeasure L β) ∧
      timeDeriv L I β + (1 + 2 * vRate L β - 3 * uRate L β) * I β =
        (∫ θ, timeDeriv L (fun a => e a θ) β * q β θ ^ 2 ∂nuMeasure L β) +
        2 * (∫ θ, e β θ * q β θ * c θ ∂nuMeasure L β) +
        4 * (∫ θ, e β θ * q β θ * b θ ∂nuMeasure L β))
    (h_marked_energy_cutoff_reduction : ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
      let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
      let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
    Integrable (fun θ => e β θ * (markedKernelHat L β θ).re ^ 2) (nuMeasure L β) ∧
    Integrable (fun θ => timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2)
      (nuMeasure L β) ∧
    markedSquareIntegral L β ≤ C₀ + I β ∧
    |∫ θ, timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β| ≤
      C * flowLambda L β ^ (3 / 10 - 2 * ε) ∧
    ∀ θ : UnitAddTorus (Fin 6), R β ≤ torusFreqNorm θ * corrLength L β →
      (markedKernelHat L β θ).re ≤ C * flowLambda L β ^ (3 / 5 - ε))
    (h_marked_energy_centered_forcing : ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ) (Ce : ℝ) (hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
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
    ∀ (βe : ℝ≥0), βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
      let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
      let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
    let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
    let g := fun x : (Fin 6 → ℤ) => (∫ θ : UnitAddTorus (Fin 6),
      ((e β θ * (markedKernelHat L β θ).re : ℝ) : ℂ) * conj (mFourier x θ)).re
    let centered := fun A : Finset (Fin 6 → ℤ) => (attachRate L β 1 A - 1) *
      (corrLength L β ^ 6 * ((A.card : ℝ)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, g (x - y)) /
        zetaReal L β)
    let F := fun θ => e β θ * (markedKernelHat L β θ).re * c θ
    Integrable F (nuMeasure L β) ∧
    (∫ θ, F θ ∂nuMeasure L β) = volumeBiasedReal L β (finLift centered) ∧
    ∀ (A : ℝ), I β = A →
    (∀ b : ℝ≥0, βe ≤ b → b < β → I b < A) →
      |∫ θ, F θ ∂nuMeasure L β| ≤
        C * (Real.log (1 / flowLambda L β)) ^ 2 * flowLambda L β ^ (1 / 2 - 13 * (2 / 7 + 8 * δ) / 8) *
          Real.sqrt A * Real.sqrt (1 + A))
    (h_marked_energy_forcing : ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ) (Ce : ℝ) (hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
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
    ∀ (βe : ℝ≥0), βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
      let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
      let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
    let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
    let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
    ∀ (A : ℝ), I β = A →
    (∀ b : ℝ≥0, βe ≤ b → b < β → I b < A) →
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal (C * (flowG L β)⁻¹ ^ 2 * (Real.log (1 / flowLambda L β)) ^ 2 * (1 + A)) ∧
      Integrable (fun θ => e β θ * (markedKernelHat L β θ).re * b θ) (nuMeasure L β) ∧
      |4 * ∫ θ, e β θ * (markedKernelHat L β θ).re * b θ ∂nuMeasure L β| ≤
        C * (Real.log (1 / flowLambda L β)) * flowLambda L β ^ (3 / 10 - (2 / 7 + 8 * δ) - ε / 2) *
          Real.sqrt A * Real.sqrt (1 + A))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ Cᵢ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      markedSquareIntegral L β ≤ Cᵢ := by
  exact stopped_marked_energy_barrier_alt_of_inputs h_marked_energy_multiplier_flow
    h_marked_energy_cutoff_reduction h_marked_energy_centered_forcing
    h_marked_energy_forcing stopped_scale_window Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
