module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec8
public import Z6.Proofs.StoppedMarkedEnergyBarrierAux
public import Z6.Proofs.StoppedMarkedEnergyBarrierAux2
public import Z6.Proofs.StoppedMarkedEnergyBarrierAux3
public import Z6.Proofs.StoppedMarkedEnergyBarrierAux4
public import Z6.Proofs.StoppedMarkedEnergyBarrierAux5
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
public import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Stopped marked-energy barrier (conditional on the energy inputs)
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Conditional on the five listed inputs. -/
theorem stopped_marked_energy_barrier_alt_of_inputs
    (h_marked_energy_multiplier_flow : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (h_marked_energy_cutoff_reduction : ∀ (ε : ℝ) (_hε : 0 < ε) (_hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
    (_hη₀ : ∀ s ≤ 1, η s = 0) (_hη₁ : ∀ s ≥ 2, η s = 1) (_hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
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
    (h_marked_energy_centered_forcing : ∀ (ε : ℝ) (_hε : 0 < ε) (_hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
    (_hη₀ : ∀ s ≤ 1, η s = 0) (_hη₁ : ∀ s ≥ 2, η s = 1) (_hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ) (Ce : ℝ) (_hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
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
    (h_marked_energy_forcing : ∀ (ε : ℝ) (_hε : 0 < ε) (_hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
    (_hη₀ : ∀ s ≤ 1, η s = 0) (_hη₁ : ∀ s ≥ 2, η s = 1) (_hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ) (Ce : ℝ) (_hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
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
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun w A =>
            ∑' C : {C : Set Site // C ∈ clusters w ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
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
  obtain ⟨ε, hε, hεs, hεv⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 10 ∧ ε = 1 / 100 :=
    ⟨1 / 100, by norm_num, by norm_num, rfl⟩
  let η : ℝ → ℝ := fun s => Real.smoothTransition (s - 1)
  have hη : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hη₀ : ∀ s ≤ 1, η s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hη₁ : ∀ s ≥ 2, η s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨L₄, H4⟩ := h_marked_energy_multiplier_flow δ M c₀ K K' hc₀ hc₀1
  obtain ⟨τ₁, hτ₁, H1⟩ := h_marked_energy_cutoff_reduction ε hε hεs η hη hη₀ hη₁ hη01 Cb CopAbs
    δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, H2⟩ := h_marked_energy_centered_forcing ε hε hεs η hη hη₀ hη₁ hη01 Cb CopAbs
    Ct hCt δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₃, hτ₃, H3⟩ := h_marked_energy_forcing ε hε hεs η hη hη₀ hη₁ hη01 Cb CopAbs
    Ct hCt δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ (min τ₂ τ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃), ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C₀, hC₀, C₁, hC₁, L₁, hH1⟩ := H1 τe hτe (hτle.trans (min_le_left _ _)) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₂, hC₂, L₂, hH2⟩ := H2 τe hτe
    (hτle.trans ((min_le_right _ _).trans (min_le_left _ _))) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C₃, hC₃, L₃, hH3⟩ := H3 τe hτe
    (hτle.trans ((min_le_right _ _).trans (min_le_right _ _))) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hp0 : 0 < 3 / 10 - 2 * ε := by rw [hεv]; norm_num
  have hp1 : 0 < 1 / 2 - 13 * (2 / 7 + 8 * δ) / 8 := by
    have : δ ≤ 1e-8 := hδ
    norm_num at this ⊢
    linarith
  have hp2 : 0 < 3 / 10 - (2 / 7 + 8 * δ) - ε / 2 := by
    have : δ ≤ 1e-8 := hδ
    rw [hεv]
    norm_num at this ⊢
    linarith
  obtain ⟨x₁, hx₁, hs1⟩ := StoppedMarkedEnergyBarrierAuxAlt.aux26_small (8 * C₁) _ hp0
  obtain ⟨x₂, hx₂, hs2⟩ := StoppedMarkedEnergyBarrierAuxAlt.aux26_small (16 * C₂) _ hp1
  obtain ⟨x₃, hx₃, hs3⟩ := StoppedMarkedEnergyBarrierAuxAlt.aux26_small (16 * C₃) _ hp2
  obtain ⟨L₅, hL₅⟩ := StoppedMarkedEnergyBarrierAuxAlt.aux26_large Cb
    (min x₁ (min x₂ (min x₃ (1 / 120)))) c₀ (lt_min hx₁ (lt_min hx₂ (lt_min hx₃ (by norm_num))))
  refine ⟨C₀ + (max 1 CI + 1), by have := le_max_left 1 CI; linarith,
    max L₁ (max L₂ (max L₃ (max L₄ (max Lw L₅)))), ?_⟩
  intro L hL T hstand β hβc hs hT
  have hLa : L₁ ≤ L := by omega
  have hLb : L₂ ≤ L := by omega
  have hLc : L₃ ≤ L := by omega
  have hLd : L₄ ≤ L := by omega
  have hLe : Lw ≤ L := by omega
  have hLf : L₅ ≤ L := by omega
  obtain ⟨hL1, hCbR, hjX⟩ := hL₅ L hLf
  have hEH : EntryHistory L δ M c₀ K K' T := hstand.1
  have hEner : EntryBoundedEnergy Cb CI L := hstand.2.2.1
  obtain ⟨hwinA, hwinB, hwinC⟩ := hwin L hLe T hEH
  obtain ⟨b0, hb0h, hb0β, hb0t⟩ := Auxiliary269.exists_entry_time hL1 hβc hs
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβc
  have hS0 : 1 ≤ entryS0 L := Auxiliary269.one_le_entryS0 hL1
  have hTβ : entryS0 L ≤ T := hs.trans hT
  have hwindow : ∀ b : ℝ, b0 ≤ b → b ≤ β →
      ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b ∧ flowTime L b ≤ T := by
    intro b hb1 hb2
    have hbc : ENNReal.ofReal b < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hb2).trans_lt hβ'
    refine ⟨hbc, ?_, ?_⟩
    · rw [← hb0t]; exact Auxiliary269.flowTime_mono_real (by linarith) hb1 hbc
    · exact (Auxiliary269.flowTime_mono_real (by linarith) hb2 hβ').trans hT
  have hηC1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  let Iy : ℝ≥0 → ℝ := fun γ => ∫ θ, η (torusFreqNorm θ * corrLength L γ /
    flowLambda L γ ^ (-3 / 20 : ℝ)) ^ 2 * (markedKernelHat L γ θ).re ^ 2 ∂nuMeasure L γ
  let F : ℝ → ℝ := fun b => Iy b.toNNReal
  have hdiffAll : ∀ b : ℝ, b0 ≤ b → b ≤ β → DifferentiableAt ℝ F b := by
    intro b hb1 hb2
    obtain ⟨hbc, hbs, hbT⟩ := hwindow b hb1 hb2
    have hb0 : 0 < b := by linarith
    obtain ⟨E, hE, hev⟩ := StoppedMarkedEnergyBarrierAuxAlt.aux26_agree hL1 hηC1 hb0 hbc
    have hγc : (b.toNNReal : ℝ≥0∞) < criticalIntensity L := hbc
    have hsγ : entryS0 L ≤ flowTime L (b.toNNReal : ℝ) := by
      rwa [Real.coe_toNNReal b hb0.le]
    have hTγ : flowTime L (b.toNNReal : ℝ) ≤ T := by
      rwa [Real.coe_toNNReal b hb0.le]
    have hm := H4 L hLd T hEH b.toNNReal hγc hsγ hTγ E hE
    dsimp only at hm
    obtain ⟨hdiff, -⟩ := hm
    rw [Real.coe_toNNReal b hb0.le] at hdiff
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    simp only [F, Iy]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by simp only [hy θ])
  obtain ⟨hw0c, hw0s, hw0T⟩ := hwindow b0 le_rfl hb0β
  have hb00 : 0 < b0 := by linarith
  have hb0c' : (b0.toNNReal : ℝ≥0∞) < criticalIntensity L := hw0c
  have hb0coe : ((b0.toNNReal : ℝ≥0) : ℝ) = b0 := Real.coe_toNNReal b0 hb00.le
  have hb0t' : flowTime L (b0.toNNReal : ℝ) = entryS0 L := by rw [hb0coe]; exact hb0t
  have hR : entryS0 L = entryR L ^ 2 := by rw [entryS0_eq, entryR_eq]
  have hA1 : 1 ≤ max 1 CI + 1 := by have := le_max_left 1 CI; linarith
  have hF0 : F b0 < max 1 CI + 1 := by
    have hcut := hH1 L hLa T hstand b0.toNNReal hb0c' (by rw [hb0t']) (by rw [hb0t']; exact hTβ)
    dsimp only at hcut
    obtain ⟨hint, -⟩ := hcut
    have hR1 := one_le_entryR hL1
    obtain ⟨hint2, hCI⟩ := hEner b0.toNNReal hb0c' (by rw [hb0t', hR]; nlinarith)
      (by rw [hb0t'])
    have hle : F b0 ≤ ∫ θ, (markedKernelHat L b0.toNNReal θ).re ^ 2 ∂nuMeasure L b0.toNNReal :=
      integral_mono hint hint2 (fun θ => mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (hη01 _).1 (hη01 _).2))
    have hCI' : (∫ θ, (markedKernelHat L b0.toNNReal θ).re ^ 2 ∂nuMeasure L b0.toNNReal) ≤ CI :=
      hCI
    linarith [le_max_right 1 CI]
  have hmono : ∀ γ : ℝ≥0, (γ : ℝ) ≤ β → ∀ b₁ b₂ : ℝ≥0, b0.toNNReal ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ γ →
      flowTime L b₂ ≤ entryS0 L → flowS L b₂ ≤ flowS L b₁ := by
    intro γ hγ b₁ b₂ h1 h12 h2 ht2
    have hb1 : b0 ≤ (b₁ : ℝ) := Real.toNNReal_le_iff_le_coe.mp h1
    have hb12 : (b₁ : ℝ) ≤ b₂ := NNReal.coe_le_coe.mpr h12
    obtain ⟨c2, s2, T2⟩ := hwindow b₂ (hb1.trans hb12) ((NNReal.coe_le_coe.mpr h2).trans hγ)
    obtain ⟨c1, s1, T1⟩ := hwindow b₁ hb1 (hb12.trans ((NNReal.coe_le_coe.mpr h2).trans hγ))
    have hc2' : (b₂ : ℝ≥0∞) < criticalIntensity L := by simpa using c2
    exact ((hwinB b₂ hc2' s2 T2).2.2.1 b₁ h12 s1).2.2.1
  have hwcond : ∀ γ : ℝ≥0, (γ : ℝ) ≤ β → ∀ b : ℝ≥0, b0.toNNReal ≤ b → b ≤ γ →
      flowTime L b ≤ entryS0 L →
      1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ct / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L := by
    intro γ hγ b h1 h2 ht
    have hb1 : b0 ≤ (b : ℝ) := Real.toNNReal_le_iff_le_coe.mp h1
    obtain ⟨cb, sb, Tb⟩ := hwindow b hb1 ((NNReal.coe_le_coe.mpr h2).trans hγ)
    have cb' : (b : ℝ≥0∞) < criticalIntensity L := by simpa using cb
    have hs2 : entryS0 L / 2 ≤ flowTime L b := by linarith
    obtain ⟨-, hl1, hl2, hb12, -⟩ := hEH.2 b cb' hs2 ht
    exact ⟨hb12, (hEH.1.2.2.2 (b : ℝ) b.coe_nonneg cb hs2 Tb).2.2.2.2,
      (hwinC b cb' hs2 Tb).2.2.1, hl1, hl2⟩
  have key : ∀ γ : ℝ≥0, b0 ≤ (γ : ℝ) → (γ : ℝ) ≤ β → Iy γ = max 1 CI + 1 →
      (∀ b : ℝ≥0, b0 ≤ (b : ℝ) → b < γ → Iy b < max 1 CI + 1) → 0 ≤ deriv F γ → False := by
    intro γ hγ1 hγ2 hIA hbelow hder
    obtain ⟨hγc', hγs, hγT⟩ := hwindow γ hγ1 hγ2
    have hγc : (γ : ℝ≥0∞) < criticalIntensity L := by simpa using hγc'
    have hγ0 : 0 < (γ : ℝ) := by linarith
    obtain ⟨E, hE, hev⟩ := StoppedMarkedEnergyBarrierAuxAlt.aux26_agree hL1 hηC1 hγ0 hγc'
    have hm := H4 L hLd T hEH γ hγc hγs hγT E hE
    dsimp only at hm
    obtain ⟨hdiff, -, -, -, -, hid⟩ := hm
    have hEγ := hev.self_of_nhds
    have hIE : (fun b : ℝ => ∫ θ, E (torusFreqNorm θ * corrLength L b.toNNReal, b) *
        (markedKernelHat L b.toNNReal θ).re ^ 2 ∂nuMeasure L b.toNNReal) =ᶠ[𝓝 (γ : ℝ)] F := by
      filter_upwards [hev] with y hy
      simp only [F, Iy]
      exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by simp only [hy θ])
    have htdF : timeDeriv L (fun b : ℝ => ∫ θ, E (torusFreqNorm θ * corrLength L b.toNNReal, b) *
        (markedKernelHat L b.toNNReal θ).re ^ 2 ∂nuMeasure L b.toNNReal) γ = timeDeriv L F γ := by
      unfold timeDeriv
      rw [hIE.derivWithin_eq_of_nhds]
    have hθ : ∀ θ : UnitAddTorus (Fin 6),
        timeDeriv L (fun a : ℝ => E (torusFreqNorm θ * corrLength L a.toNNReal, a)) γ =
        timeDeriv L (fun a : ℝ => η (torusFreqNorm θ * corrLength L a.toNNReal /
          flowLambda L (a.toNNReal : ℝ) ^ (-3 / 20 : ℝ)) ^ 2) γ := by
      intro θ
      unfold timeDeriv
      have : (fun a : ℝ => E (torusFreqNorm θ * corrLength L a.toNNReal, a)) =ᶠ[𝓝 (γ : ℝ)]
          (fun a : ℝ => η (torusFreqNorm θ * corrLength L a.toNNReal /
            flowLambda L (a.toNNReal : ℝ) ^ (-3 / 20 : ℝ)) ^ 2) := by
        filter_upwards [hev] with y hy using hy θ
      rw [this.derivWithin_eq_of_nhds]
    have hEγ' : ∀ θ : UnitAddTorus (Fin 6), E (torusFreqNorm θ * corrLength L γ, (γ : ℝ)) =
        η (torusFreqNorm θ * corrLength L γ / flowLambda L γ ^ (-3 / 20 : ℝ)) ^ 2 := by
      intro θ
      have := hEγ θ
      simpa only [Real.toNNReal_coe] using this
    simp only [htdF, hθ, Real.toNNReal_coe, hEγ'] at hid
    have hcut := hH1 L hLa T hstand γ hγc hγs hγT
    dsimp only at hcut
    obtain ⟨-, -, -, hX1, -⟩ := hcut
    have hb0le : b0.toNNReal ≤ γ := Real.toNNReal_le_iff_le_coe.mpr hγ1
    have hf1 : entryS0 L / 4 ≤ flowTime L (b0.toNNReal : ℝ) := by rw [hb0t']; linarith
    have hf2 : flowTime L (b0.toNNReal : ℝ) ≤ entryS0 L := hb0t'.le
    have hbelow' : ∀ b : ℝ≥0, b0.toNNReal ≤ b → b < γ → Iy b < max 1 CI + 1 :=
      fun b hb hlt => hbelow b (Real.toNNReal_le_iff_le_coe.mp hb) hlt
    have hc2 := hH2 L hLb T hstand γ hγc hγs hγT b0.toNNReal hb0le hf1 hf2
      (hmono γ hγ2) (hwcond γ hγ2)
    dsimp only at hc2
    obtain ⟨-, -, hc2'⟩ := hc2
    have hX2 := hc2' _ hIA hbelow'
    have hd3 := hH3 L hLc T hstand γ hγc hγs hγT b0.toNNReal hb0le hf1 hf2
      (hmono γ hγ2) (hwcond γ hγ2)
    dsimp only at hd3
    obtain ⟨-, -, hX3⟩ := hd3 _ hIA hbelow'
    have hB := hwinB γ hγc hγs hγT
    have hlam_mono := (hB.2.2.1 b0.toNNReal hb0le hb0t'.ge).2.2.2
    have hlam_le : flowLambda L γ ≤ c₀⁻¹ * entryJ L :=
      hlam_mono.trans (hEH.2 b0.toNNReal hb0c' (by rw [hb0t']; linarith) hf2).2.2.1
    have hlam_pos := flowLambda_pos hL1 hγ0 hγc'
    have hlamX := hlam_le.trans hjX
    have hlx1 : flowLambda L γ ≤ x₁ := hlamX.trans (min_le_left _ _)
    have hlx2 : flowLambda L γ ≤ x₂ := hlamX.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hlx3 : flowLambda L γ ≤ x₃ :=
      hlamX.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hlx4 : flowLambda L γ ≤ 1 / 120 :=
      hlamX.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨hHa, hsa⟩ := hs1 _ hlam_pos hlx1
    obtain ⟨-, hsb⟩ := hs2 _ hlam_pos hlx2
    obtain ⟨-, hsc⟩ := hs3 _ hlam_pos hlx3
    have habs1 := StoppedMarkedEnergyBarrierAuxAlt.aux26_absorb hC₁.le
      (Real.rpow_nonneg hlam_pos.le (3 / 10 - 2 * ε)) hHa (by norm_num) hsa
    have habs2 := StoppedMarkedEnergyBarrierAuxAlt.aux26_absorb hC₂.le
      (Real.rpow_nonneg hlam_pos.le (1 / 2 - 13 * (2 / 7 + 8 * δ) / 8)) hHa (by norm_num) hsb
    have habs3 := StoppedMarkedEnergyBarrierAuxAlt.aux26_absorb hC₃.le
      (Real.rpow_nonneg hlam_pos.le (3 / 10 - (2 / 7 + 8 * δ) - ε / 2)) hHa (by norm_num) hsc
    have hAs := StoppedMarkedEnergyBarrierAuxAlt.aux26_sqrt_le hA1
    have hs0 : 0 ≤ Real.sqrt (max 1 CI + 1) * Real.sqrt (1 + (max 1 CI + 1)) := by positivity
    have hIA' : (∫ θ, η (torusFreqNorm θ * corrLength L γ / flowLambda L γ ^ (-3 / 20 : ℝ)) ^ 2 *
        (markedKernelHat L γ θ).re ^ 2 ∂nuMeasure L γ) = max 1 CI + 1 := hIA
    rw [hIA'] at hid
    have hden : 0 < derivWithin (flowTime L) (Set.Ici 0) (γ : ℝ) := by
      rw [derivWithin_flowTime hγ0.le hγc']
      exact mul_pos (Auxiliary243.flowG_pos hL1 hγc) (chiReal_pos hγc')
    have htd : 0 ≤ timeDeriv L F γ := by
      unfold timeDeriv
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hγ0)]
      exact div_nonneg hder hden.le
    refine StoppedMarkedEnergyBarrierAuxAlt.aux26_final hA1 htd hB.2.1 hlx4 hid ?_ hs0 hAs ?_ ?_
    · exact hX1.trans (by linarith [habs1.1])
    · refine hX2.trans ?_
      calc _ = (C₂ * Real.log (1 / flowLambda L γ) ^ 2 *
            flowLambda L γ ^ (1 / 2 - 13 * (2 / 7 + 8 * δ) / 8)) *
            (Real.sqrt (max 1 CI + 1) * Real.sqrt (1 + (max 1 CI + 1))) := by ring
        _ ≤ (1 / 16) * (Real.sqrt (max 1 CI + 1) * Real.sqrt (1 + (max 1 CI + 1))) :=
          mul_le_mul_of_nonneg_right habs2.2.2 hs0
        _ = _ := by ring
    · refine hX3.trans ?_
      calc _ = (C₃ * Real.log (1 / flowLambda L γ) *
            flowLambda L γ ^ (3 / 10 - (2 / 7 + 8 * δ) - ε / 2)) *
            (Real.sqrt (max 1 CI + 1) * Real.sqrt (1 + (max 1 CI + 1))) := by ring
        _ ≤ (1 / 16) * (Real.sqrt (max 1 CI + 1) * Real.sqrt (1 + (max 1 CI + 1))) :=
          mul_le_mul_of_nonneg_right habs3.2.1 hs0
        _ = _ := by ring
  have hFβ : F β < max 1 CI + 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hcont : ContinuousOn F (Set.Icc b0 β) := fun b hb =>
      (hdiffAll b hb.1 hb.2).continuousAt.continuousWithinAt
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
      StoppedMarkedEnergyBarrierAuxAlt.aux26_first_crossing hcont hF0 hcon hb0β
    have hcpos : 0 < c := by linarith
    have hder := StoppedMarkedEnergyBarrierAuxAlt.aux26_deriv_nonneg_crossing hc1
      (hdiffAll c hc1.le hc2) hc3 hc4
    have hcoe : ((c.toNNReal : ℝ≥0) : ℝ) = c := Real.coe_toNNReal c hcpos.le
    refine key c.toNNReal (by rw [hcoe]; exact hc1.le) (by rw [hcoe]; exact hc2) hc3 ?_
      (by rw [hcoe]; exact hder)
    intro b hb hlt
    have h1 : (b : ℝ) < c := by
      have := NNReal.coe_lt_coe.mpr hlt
      rwa [hcoe] at this
    have := hc4 b ⟨hb, h1⟩
    simp only [F, Real.toNNReal_coe] at this
    exact this
  have hcut := hH1 L hLa T hstand β hβc hs hT
  dsimp only at hcut
  obtain ⟨-, -, hmain, -⟩ := hcut
  have hmain' : markedSquareIntegral L β ≤ C₀ + Iy β := hmain
  have hIβ : Iy β < max 1 CI + 1 := by
    have := hFβ
    simp only [F, Real.toNNReal_coe] at this
    exact this
  linarith

end Z6
