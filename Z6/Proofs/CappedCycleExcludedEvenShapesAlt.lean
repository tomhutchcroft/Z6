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
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.CappedCycleExcludedEvenShapesAltAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
import Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ExplorationScore
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.FutureWiredSeedTupleDomination
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Assembly.NormalizedVolumeMomentEvolution
import Z6.Assembly.PhiBounds
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureSeedMomentRemainderPairs
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumePairMomentUpper
import Z6.Evolution.FutureVolumeTransport
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Evolution.Generator
import Z6.Evolution.StoppedCrudeVolumeMomentInduction
import Z6.Evolution.StoppedFutureVolumeMarks
import Z6.Evolution.StoppedLowNormalizedVolumeMoments
import Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Evolution.StoppedPairVolumeMomentBounds
import Z6.Evolution.StoppedRefinedPairVolumeMomentBound
import Z6.Evolution.StoppedTreeNormalizedVolumeBound
import Z6.Evolution.StoppedVolumeMomentFinalInduction
import Z6.Foundations.UniformIntegrability
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution

/-!
# Removing excluded even shapes in a capped alternating cycle (standing-entry form)
Use the sharp kernel bound at the opposite endpoint and the second moment of its attachment rate.
This lets us integrate the retained operator power on the whole torus.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

open Auxiliary1449 Auxiliary1283
open Auxiliary170 (Site Shape)

/-- The discarded measures are positive before Fourier transformation.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem capped_cycle_excluded_even_shapes_of_inputs
    (h_positive_two_contact_kernel_and_boundary : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let normal := fun (A C : Sh) => G ^ 2 * chiReal L β * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.val (z +ᵥ C.val) / (normal A C : ℂ)
        let B₀ := fun A C => ∑' z, term 0 (fun _ => 1) A C z
        let residualTerm := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
            (A C : Sh) (p : (Fin 6 → ℤ) × Sh) =>
          let C' := p.1 +ᵥ C.val
          let E := p.2.val
          let μ := percolationMeasure L β {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A.val ∪ C') ω}
          let wt := μ * mergeRate L A.val E * mergeRate L E C'
          let extra := Real.exp ((β : ℝ) * (mergeRate L E (A.val ∩ C')).toReal) - 1
          mFourier p.1 θ * f E * (wt.toReal : ℂ) * (extra : ℂ) / (normal A C : ℂ)
        let R := fun θ f A C => ∑' p, residualTerm θ f A C p
        let R₀ := R 0 (fun _ => 1)
        (∀ A C, (B₀ A C).im = 0 ∧ 0 ≤ (B₀ A C).re ∧ (B₀ A C).re ≤
            G⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val)) ∧
        (∑' (A : Sh) (C : Sh), prob A * prob C * ‖B₀ A C‖ₑ ^ 2) ≤ ENNReal.ofReal (C₀ / G) ∧
        (∀ A C, (R₀ A C).im = 0 ∧ 0 ≤ (R₀ A C).re ∧ R₀ A C = R₀ C A) ∧
        (∀ A : Sh, 0 < prob A →
          (∑' C, prob C * ENNReal.ofReal (R₀ A C).re) = boundaryOverlapWeight L β A.val) ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)) ∧
        ∀ (θ₁ θ₂ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (b d : ℝ≥0),
          (∀ A : Sh, ‖f A.val‖ ≤ b ∧ ‖g A.val‖ ≤ d) →
          IsCovariant (θ₁ - θ₂) f → IsCovariant θ₂ g →
          (∀ A C, Summable (term θ₂ f A C) ∧ Summable (residualTerm θ₂ f A C) ∧
            ‖R θ₂ f A C‖ ≤ b * (R₀ A C).re) ∧
          ∀ A : Sh,
            let error := fun C : Sh => ((prob C).toReal : ℂ) * R θ₂ f A C * g C.val
            Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.val =
              contactOperator L β (fun E => f E * contactOperator L β g E) A.val - ∑' C, error C)
    (h_wide_ball_operator_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let err := F22.operatorProfileError L
    ∀ k, torusFreqNorm k * corrLength L β ≤ 2 * (flowLambda L β) ^ (-(1 / 128 : ℝ)) →
      err β k ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_unmarked_run_frequency_integral : ∀ (q : ℕ) (hq : 352 ≤ q) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        (∫⁻ θ, h θ ∂ν) ≤ ENNReal.ofReal C')
    (h_wide_ball_operator_tail : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    ∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_global_operator_norm_and_square_integral : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (m : ℕ) [NeZero m] (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let lam := flowLambda L β
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let full := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k j)
          let cut := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (mark (k j) A).re
          let allowed := fun j A => if good A then cut a j A else 0
          (∑' A : Sh, if good A.val then 0 else prob A) ≤ ENNReal.ofReal (C₀ * lam ^ (59 / 100 : ℝ)) ∧
          mass (full a) (full b) test < ⊤ ∧
          ENNReal.ofReal (ordinaryMass a b test) - mass (cut a) (cut b) test ≤ ENNReal.ofReal (C₀ * lam) ∧
          mass (cut a) (cut b) test - mass allowed (cut b) test ≤
            ENNReal.ofReal (C₀ * lam ^ (1 / 100 : ℝ)) := by
  classical
  have _unused_profile := h_wide_ball_operator_profile
  have _unused_tail := h_wide_ball_operator_tail
  have h_future_volume_error_norms := future_volume_error_norms_of_inputs
    @future_volume_terminal_derivative @future_volume_semigroup_mean @future_volume_sprinkling
    @moment_generator
  have h_future_fourier_mark_transport := fun L hL s t => @future_fourier_mark_transport_of_inputs
    @future_volume_terminal_derivative @phi_time_derivative_rayleigh @future_volume_semigroup_mean
    @phi_bounds L hL s t
  have h_future_volume_transport := future_volume_transport_of_inputs
    @future_volume_semigroup_mean @future_volume_sprinkling @future_volume_terminal_derivative
    h_future_volume_error_norms h_future_fourier_mark_transport
  have h_future_distinct_seed_mean_mass := fun L hL s t => @future_distinct_seed_mean_mass_of_inputs
    @moment_generator L hL s t
  have h_future_seed_pair_mass_error := future_seed_pair_mass_error_of_inputs
    @future_wired_seed_tuple_domination h_future_distinct_seed_mean_mass h_future_volume_transport
    @moment_generator h_stopped_scale_window
  have h_future_wired_seed_pair_comparison := future_wired_seed_pair_comparison_of_inputs
    @future_wired_seed_tuple_domination h_future_distinct_seed_mean_mass h_future_seed_pair_mass_error
  have h_stopped_future_volume_marks := stopped_future_volume_marks_of_inputs
    h_stopped_scale_window h_future_volume_transport
  have h_future_volume_pair_moment_upper := future_volume_pair_moment_upper_of_inputs
    h_future_wired_seed_pair_comparison h_stopped_future_volume_marks
  have h_stopped_tree_normalized_volume_bound := stopped_tree_normalized_volume_bound_of_inputs
    @exploration_score h_stopped_scale_window
  have h_future_seed_volume_moment_bound := future_seed_volume_moment_bound_of_inputs
    @future_volume_exterior_formula @future_volume_sprinkling h_stopped_scale_window
    h_stopped_tree_normalized_volume_bound
  have h_future_seed_moment_remainder_pairs := future_seed_moment_remainder_pairs_of_inputs
    h_future_seed_volume_moment_bound @first_second_attach_rate_bounds @moment_generator
    h_stopped_scale_window
  have h_stopped_pair_volume_moment_bounds := stopped_pair_volume_moment_bounds_of_inputs
    h_future_volume_pair_moment_upper h_future_seed_volume_moment_bound
    h_future_seed_moment_remainder_pairs h_future_volume_transport h_stopped_scale_window
  have h_stopped_crude_volume_moment_induction := stopped_crude_volume_moment_induction_of_inputs
    @normalized_volume_moment_evolution h_stopped_pair_volume_moment_bounds h_stopped_scale_window
  have h_stopped_low_normalized_volume_moments := stopped_low_normalized_volume_moments_of_inputs
    @normalized_volume_moment_evolution @first_second_attach_rate_bounds h_stopped_scale_window
    @marked_attachment_means @moment_generator h_stopped_crude_volume_moment_induction
  have h_stopped_single_future_volume_mark_evolution := stopped_single_future_volume_mark_evolution_of_inputs.{0}
    @merger_generator_deriv h_future_volume_transport h_stopped_low_normalized_volume_moments
    h_stopped_scale_window h_stopped_future_volume_marks @box_truncation
    @subcritical_uniform_integrability
  have h_stopped_refined_pair_volume_moment_bound := stopped_refined_pair_volume_moment_bound_of_inputs
    h_stopped_single_future_volume_mark_evolution h_future_volume_pair_moment_upper
    h_future_seed_volume_moment_bound h_future_seed_moment_remainder_pairs @moment_generator
    h_stopped_scale_window
  have h_stopped_volume_moment_final_induction := stopped_volume_moment_final_induction_of_inputs
    h_stopped_refined_pair_volume_moment_bound @normalized_volume_moment_evolution
    h_stopped_low_normalized_volume_moments h_stopped_scale_window
  have h_stopped_normalized_volume_moments := stopped_normalized_volume_moments_of_inputs
    h_stopped_volume_moment_final_induction
  have h_alternating_volume_block_hilbert_schmidt := fun (a b c : ℕ) (_r : ℕ) (_hr : 18 ≤ _r)
      (_he : Even _r) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) =>
    volume_hs h_stopped_normalized_volume_moments a b c δ M c₀ K K' hc₀ hc₁
  by_cases hm : 704 ≤ m
  case neg =>
    refine ⟨1, one_pos, ?_⟩
    intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
      rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    refine ⟨1, zero_lt_one, 0, ?_⟩
    intro L _ T _ β _ _ _ Sh pr Z graph root half deg ord mass lam cap good mark a b J t n _ _ h
    omega
  obtain ⟨τ₁, hτ₁, H₁⟩ := h_positive_two_contact_kernel_and_boundary Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, H₂⟩ := h_unmarked_run_frequency_integral (m - 2) (by omega) Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₃, hτ₃, H₃⟩ := h_global_operator_norm_and_square_integral Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ (min τ₂ τ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃), ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hτ₁' : τe ≤ τ₁ := hτe'.trans (min_le_left _ _)
  have hτ₂' : τe ≤ τ₂ := hτe'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₃' : τe ≤ τ₃ := hτe'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hG := H₃ τe hτe hτ₃' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨P, hP, NB, hB⟩ := H₁ τe hτe hτ₁' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨_, _, U, hU, NI, hI⟩ := H₂ τe hτe hτ₂' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨_, _, NO, hO⟩ := id hG
  have h_even_cycle_trace_and_volume_truncation := aux23_trace_of_inputs
    h_alternating_volume_block_hilbert_schmidt h_stopped_normalized_volume_moments
    h_stopped_scale_window m δ M c₀ K K' hc₀ hc₁
    (fun L T => EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst)
    (fun _ _ h => h.1) hG
  obtain ⟨_, _, htr⟩ := h_even_cycle_trace_and_volume_truncation
  obtain ⟨c,hc,_,_,_,_,_,_,NW,hW⟩ := h_stopped_scale_window 0 1 le_rfl zero_lt_one
    δ M c₀ K K' hc₀ hc₁
  -- The constants in the truncation theorem are uniformized over the finite degree choices.
  let D := Fin m → Fin 3
  let val : D → Fin m → ℕ := fun d j => (d j).val
  choose V hV N hN using fun d : D × D =>
    htr (val d.1) (val d.2) (1/28800) 1 (by norm_num) zero_lt_one
  let B := P * (c⁻¹ ^ 2 * 4) * U / continuumC4
  let C₀ := max P (max (∑ d, V d) (m * B))
  have hPC : P ≤ C₀ := le_max_left ..
  have hBC : m * B ≤ C₀ := (le_max_right ..).trans (le_max_right ..)
  have hVC (d) : V d ≤ C₀ := (Finset.single_le_sum (f := V) (fun i _ => (hV i).le)
    (Finset.mem_univ d)).trans ((le_max_left ..).trans (le_max_right ..))
  refine ⟨C₀, hP.trans_le hPC, max 1 (max ⌈c₀⁻¹⌉₊ (max NB (max NI (max NO
    (max NW (Finset.univ.sup N)))))), ?_⟩
  intro L hL T H β hb hs ht Sh pr Z graph root half deg ord mass lam cap good mark
  have H0 : EntryHistory L δ M c₀ K K' T := H.1
  simp only [max_le_iff] at hL
  obtain ⟨hL1,hLc,hLB,hLI,hLO,hLW,hLN⟩ := hL
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [hs, Auxiliary269.one_le_entryS0 hL1]
  have hw := (hW L hLW T H0).2.2 β hb hhalf ht
  have hx : 0 < lam := (Auxiliary269.stopped_facts hL1 hb hw.1).2.1
  have hx1 : lam ≤ 1 := (Auxiliary242.lambda_le_one hL1 hLc H0 hb hs ht).2
  have hη : eta1 L β ≤ 1 := (Auxiliary154.eta_le H0 hb hhalf ht).trans (ENNReal.ofReal_le_one.mpr hx1)
  have hk := hB L hLB T H β hb hs ht
  have hd := hk.2.2.2.2
  have hp := prob_bad hb hx hP (hd.1.trans_le hd.2.1)
  have ho := (hO L hLO T H β hb hs ht).1
  have hi := (hI L hLI T H β hb hs ht).2.2.2
  have hmass (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :
      mass fe fo t = pairMass L β fe fo t := by
    dsimp only [mass, pairMass, Auxiliary170.raw]
    congr 2
    funext η A ℓ v
    refine Finset.prod_congr rfl fun i _ => ?_
    cases e : (ContactGraph.cycle m).odd i <;> simp [Auxiliary170.rowTest, pairMark, Auxiliary170.half, half, e]
  intro a b J t n hab hn _ hJ _ htest hout full cut allowed
  have hpr : (∑' A : Sh, if good A.val then 0 else pr A) ≤ ENNReal.ofReal (P * lam ^ (59/100 : ℝ)) := by
    refine le_trans (le_of_eq (tsum_congr ?_)) hp
    intro A
    by_cases h : good A.val
    · exact (ite_eq_left h).trans (ite_eq_left (show goodShape L β A.val from h)).symm
    · exact (ite_eq_right h).trans (ite_eq_right (show ¬goodShape L β A.val from h)).symm
  refine ⟨hpr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPC
    (Real.rpow_nonneg hx.le _))), ?_⟩
  let d : D × D := (fun j => ⟨a j, Nat.lt_succ_of_le (hab j).1⟩,
    fun j => ⟨b j, Nat.lt_succ_of_le (hab j).2⟩)
  have hdeg := counted hm a b t J hJ hn hout
  have htr' := (hN d L ((Finset.le_sup (f := N) (Finset.mem_univ d)).trans hLN)
    T H β hb hs ht t htest).2.2.2
  refine ⟨htr'.1, ?_, ?_⟩
  · have hcut (k : Fin m → ℕ) : cut k = fun j A =>
        if k j = 0 ∨ Z A ≤ lam ^ (-(1/28800 : ℝ)) then ENNReal.ofReal (Z A ^ k j) else 0 := by
      funext j A
      simp only [cut, mark, cap, neg_div]
      split_ifs <;> simp [← Complex.ofReal_pow]
    have hor : ENNReal.ofReal (ord a b t) ≤ mass (full a) (full b) t := by
      rw [hmass]
      exact ordinary_le hL1 hb hw.1 a b t
    refine (tsub_le_tsub_right hor _).trans ?_
    rw [hcut, hcut]
    refine (htr'.2.2 hdeg.1 hdeg.2).2.trans ?_
    rw [Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hVC d) hx.le)
  · have hallowed : allowed = fun j A => if goodShape L β A then cut a j A else 0 := by
      funext j A
      by_cases h : good A
      · exact (ite_eq_left h).trans (ite_eq_left (show goodShape L β A from h)).symm
      · exact (ite_eq_right h).trans (ite_eq_right (show ¬goodShape L β A from h)).symm
    rw [hmass, hmass, hallowed]
    exact global_exclusion hx hBC a b t htest (single_bound hL1 hb hw.1 hη hk.1
      (fun θ => op_finite θ (ho θ)) hx hx1 hc hP hU hw.2.2.2.1 hp (by omega) hi hn)

end Z6
