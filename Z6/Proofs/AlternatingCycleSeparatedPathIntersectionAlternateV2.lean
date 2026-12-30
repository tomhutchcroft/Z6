module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.External.Russo
public import Z6.Defs.Sec8
import Z6.Cycles.GraphCore
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMass
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAlternateV2Aux
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAltAux
import TauCeti.Analysis.Fourier.Monomial

/-!
# Separated path intersection on alternating cycles
cyc:intersection
The inputs are taken in their entry-standing form (`EntryStanding`). The marked part of the middle
block is bounded through the averaged endpoint conjunct of the middle-vertex estimate: its row is
the run row, and the averaged integral is finite by the squared-volume block bound, so that it
controls the trace.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6
open Auxiliary1294
open Auxiliary170 hiding prob
open Auxiliary1034 (prob)
open Auxiliary2976.AlternatingCycleSeparatedPathIntersection

set_option linter.unusedVariables false in
/-- cyc:intersection
An arc counts its complete two-contact blocks. The optional vertex is inserted into the labels
before taking the path union and is summed with its stated weight.

The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem alternating_cycle_separated_path_intersection_of_inputs_v2
    (h_alternating_volume_block_hilbert_schmidt : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (a b c : ℕ) (r : ℕ), 18 ≤ r → Even r →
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
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ b
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ b)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * a) * z C ^ (2 * b))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * a)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ a * block θ f test A C * (Z C : ℂ) ^ c‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C₀ * G ^ (-(3 : ℤ))))
    (h_long_alternating_run_row_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ n : ℕ, 448 ≤ n → ∃ Cn > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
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
        let χ := chiReal L β
        let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
            (normBlock A C : ℂ)
        let block := fun θ A C => ∑' z, term θ A C z
        let productTerm := fun θ (H : Sh → Sh → ℂ) A C S =>
          ((prob S).toReal : ℂ) * H A S * block θ S C
        let append := fun θ (H : Sh → Sh → ℂ) A C => ∑' S, productTerm θ H A C S
        let power := fun θ (j : ℕ) => (append θ)^[j] (block θ)
        let F := fun A => (∑' S, prob S * ‖power 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ θ j A C, Summable (productTerm θ (power θ j) A C)) ∧
        (∑' A, prob A * F A ^ 2) ≤ ENNReal.ofReal C ∧
        (∀ A, F A ≤ ENNReal.ofReal (C / G ^ 2)) ∧
        ∀ (A C' : Sh) (z : Fin 6 → ℤ),
          let invTerm := fun θ => power θ (n - 1) A C' * conj (mFourier z θ)
          Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L β ^ 6) *
              ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal Cn * F A * F C')
    (h_alternating_middle_path_vertex_estimates : ∀ (k : ℕ) (hk : 1 ≤ k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let G := flowG L β
        let χ := chiReal L β
        let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
        let plain : ContactMultiplier := fun η A b c =>
          (((∑' u : A, if onPath η b c u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)
        let marked : ContactMultiplier := fun η A b _ =>
          (((∑' v : A, ∑' u : A, if onPath η b v u then (1 : ℝ≥0∞) else 0).toReal : ℝ) : ℂ)
        let vol : ContactMultiplier := fun _ E _ _ => ((E.encard : ℝ≥0∞).toReal : ℂ)
        let translated := fun (f : ContactMultiplier) (A H : Finset (Fin 6 → ℤ))
            (z : Fin 6 → ℤ) => (markedContactKernel L β f A (z +ᵥ H)).re
        let gamma := fun f A H => ∑' z, translated f A H z
        let kernel := fun (A B : Finset (Fin 6 → ℤ)) =>
          gamma (fun _ _ _ _ => 1) A B /
            (G ^ 2 * χ * A.card * B.card)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let F := fun (A : Finset (Fin 6 → ℤ)) =>
          Real.sqrt (volumeBiasedReal L β fun D =>
            ‖(B^[47]) (finLift fun C => (kernel A C : ℂ)) D‖ ^ 2)
        let D := attachRate L β 1
        let D₂ := attachRate L β 2
        (∀ (A H : Finset (Fin 6 → ℤ)), A.Nonempty → H.Nonempty →
          Summable (translated plain A H) ∧ Summable (translated marked A H) ∧
          gamma plain A H ≤
            (G * χ) ^ 2 * A.card * H.card * D A * D H ∧
          gamma marked A H ≤
            (G * χ) ^ 2 * A.card * H.card * zetaReal L β * D A * D₂ H +
            χ * gamma vol A H) ∧
        (∀ insertMark : Bool,
          let multiplier := if insertMark then marked else plain
          let factor := if insertMark then zetaReal L β else 1
          volumeBiasedReal L β (finLift fun A =>
            volumeBiasedReal L β (finLift fun H =>
              F A * F H * gamma multiplier A H /
                (G ^ 2 * χ * A.card * H.card * factor))) ≤ C * χ))
    (h_stopped_normalized_volume_moments : ∀
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ : 0 < γ) (hγmax : γ ≤ 1 / 100) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        let arc := fun (i j : Fin g.n) => ((j.val + 2 * k) - i.val) % (2 * k)
        let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
        let hit := fun (η : Bond → Bool) (V B : Finset (Fin 6 → ℤ)) =>
          ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ B, onPath η x y z
        let labels := fun (i : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (p : Fin g.n) → Fin (a p) → Fin 6 → ℤ) =>
          insert (ℓ ((finRotate (2 * k)).symm i)).2
            (insert (ℓ i).1 (Finset.univ.image (v i)))
        ∀ (j l : Fin g.n), g.odd j = true → g.odd l = false →
          449 ≤ arc j l / 2 → 449 ≤ arc l j / 2 →
        (exposureIe L β g root a (fun η A ℓ v =>
          if hit (η j) (labels j ℓ v) (A l) then 1 else 0) ≤
          C * lam ^ (2 / 5 - 22 * γ)) ∧
        (exposureIe L β g root a (fun η A ℓ v =>
          ENNReal.ofReal (lam ^ (-γ) / zetaReal L β) *
            ∑ w ∈ A j, if hit (η j) (insert w (labels j ℓ v)) (A l) then 1 else 0) ≤
          C * lam ^ (2 / 5 - 22 * γ)) := by
  classical
  let : NeZero k := ⟨by omega⟩
  have _ := hγmax
  have _ := h_stopped_normalized_volume_moments
  by_cases hk' : 450 ≤ k
  case neg =>
    refine ⟨1, one_pos, ?_⟩
    intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
      rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    refine ⟨1,one_pos,0,?_⟩
    intro L _ T _ β _ _ _ lam g root a ha hn hn' arc onPath hit labels j l hj hl h h'
    have e : j = odd (half j) := (Auxiliary1034.site_parity j).resolve_left fun he => by rw [he] at hj; simp [g,ContactGraph.cycle,even] at hj
    have e' : l = even (half l) := (Auxiliary1034.site_parity l).resolve_right fun he => by rw [he] at hl; simp [g,ContactGraph.cycle,odd] at hl
    rw [e,e'] at h h'
    have := arcs (half j) (half l) h h'
    omega
  obtain ⟨c,hc,_,_,_,_,_,_,Lw,Hw⟩ := h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lj,Hj⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  obtain ⟨Q,hQ⟩ := exists_nat_ge ((2*(k:ℝ)+1)/γ)
  let q := Q+6
  obtain ⟨τA,hτA,HA⟩ := h_alternating_volume_block_hilbert_schmidt Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τB,hτB,HB⟩ := h_alternating_volume_block_hilbert_schmidt Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τC,hτC,HC⟩ := h_alternating_volume_block_hilbert_schmidt Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τD,hτD,HD⟩ := h_alternating_volume_block_hilbert_schmidt Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τR,hτR,HR⟩ := h_long_alternating_run_row_bounds Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τP,hτP,HP⟩ := h_alternating_middle_path_vertex_estimates k hk Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τA (min τB (min τC (min τD (min τR τP)))),
    lt_min hτA (lt_min hτB (lt_min hτC (lt_min hτD (lt_min hτR hτP)))), ?_⟩
  intro τe hτ hτe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have eA : τe ≤ τA := hτe.trans (min_le_left _ _)
  have eB : τe ≤ τB := hτe.trans ((min_le_right _ _).trans (min_le_left _ _))
  have eC : τe ≤ τC := hτe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have eD : τe ≤ τD := hτe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have eR : τe ≤ τR := hτe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have eP : τe ≤ τP := hτe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨A,hA,La,Ha⟩ := HA τe hτ eA 0 0 0 18 le_rfl (by decide) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨B,hB,Lb,Hb⟩ := HB τe hτ eB q 0 0 18 le_rfl (by decide) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C,hC,Lc,Hc⟩ := HC τe hτ eC 0 q 0 18 le_rfl (by decide) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨CD,hCD,Ld,Hd⟩ := HD τe hτ eD 0 2 0 18 le_rfl (by decide) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨R,hR,hRun⟩ := HR τe hτ eR Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cm,hCm,Lp,Hp⟩ := HP τe hτ eP Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  let J := {n : Fin (k+1) // 448 ≤ n.val}
  let j₀ : J := ⟨⟨448,by omega⟩,le_rfl⟩
  choose D hd N hs using (fun j : J => hRun j.val.val j.property)
  obtain ⟨D₀,hD⟩ := Finite.bddAbove_range D
  obtain ⟨Nr,hNr⟩ := Finite.bddAbove_range N
  have hd₀ := (hd j₀).trans_le (hD (Set.mem_range_self j₀))
  let E := Real.sqrt ((A+B+C)*c⁻¹^3)
  let Ct := E^(k-448)*(D₀ * R / continuumC4)
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  refine ⟨(1+Cm) * coeff c D₀ R + (↑(2*k : ℕ):ℝ)*Ct, by unfold coeff Ct E; positivity,
    1+Nr+Lw+Lp+Lj+La+Lb+Lc+Ld, ?_⟩
  intro L hL T H β hb hs₀ ht lam g root a ha hn hn' arc onPath hit labels j l hj hl h h'
  have hL' : 1 ≤ L := by omega
  have H0 := H.1
  obtain ⟨hhalf,hxx⟩ := Auxiliary269.lambda_le_of_stopped hL' H0 hb hs₀ ht
  obtain ⟨hχ,hx,hξ,he⟩ := Auxiliary269.stopped_facts hL' hb hhalf
  have hx1 := hxx.trans (Hj L (by omega) hL')
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hhalf' : entryS0 L / 2 ≤ flowTime L β := by
    have h0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
    linarith
  have hw := Hw L (by omega) T H0
  obtain ⟨_,_,_,hG,hV,_⟩ := hw.2.2 β hb hhalf' ht
  have hlower : (1/2:ℝ)^2 * (c*lam^(0.287:ℝ))^2 ≤ flowV L β := le_trans (by dsimp [lam]; gcongr) hV
  have runH (j : J) := hs j L (le_trans (hNr (Set.mem_range_self j)) (by omega)) T H β hb hs₀ ht
  have hrow : (∑' A, prob L β A * row L β A ^ 2) ≤ ENNReal.ofReal R := (runH j₀).2.2.1
  let S := D₀ / corrLength L β^6
  have hsp (n : ℕ) (h1 : 448 ≤ n+1) (h2 : n+1 ≤ k) : spatial L β n (ENNReal.ofReal S) := by
    let t : J := ⟨⟨n+1,by omega⟩,h1⟩
    have hr := runH t
    unfold S; rw [ENNReal.ofReal_div_of_pos (pow_pos hξ 6)]
    refine space_bound hL' hb hξ hr.1 hr.2.1 n D₀ fun A C z => ?_
    exact (hr.2.2.2.2 A C z).2.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hD (Set.mem_range_self t))) _) _)
  have hvol : Auxiliary1034.vol (m := 448) L β 0 0 ≤ ENNReal.ofReal (D₀ * R / continuumC4) := by
    refine (vol_bound hL' hb 447 (hsp _ le_rfl (by omega)) hrow).trans_eq ?_
    have hu : chiReal L β * flowLambda L β * zetaReal L β^(-(2:ℤ)) = continuumC4 / corrLength L β^6 := by
      rw [he, zpow_neg,zpow_ofNat]; field_simp
    unfold Auxiliary1294.unit; rw [hu, ← ENNReal.ofReal_mul (by unfold S; positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1; unfold S; field_simp
  have hG' : c * lam ≤ flowG L β := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hG
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (0.287:ℝ) ≤ 1)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have ht' (p : Fin (2*k)) :
      (ENNReal.ofReal (lam^(-γ)) ^ Q)⁻¹ * Auxiliary1034.normalizedMass L β (fun A => volumeMark L β q (A p)) ≤
        ENNReal.ofReal (Ct * lam) := by
    have hD' : 0 ≤ E * lam^(-2:ℝ) := mul_nonneg hE (Real.rpow_nonneg hx.le _)
    have bounds (u v : ℕ) (C' : ℝ) (hC' : 0 ≤ C') (hC'' : C' ≤ A+B+C)
        (h : ∀ θ, (∀ A P, Summable (Auxiliary1034.term L β θ v (fun _ => 1) A P)) ∧
          Auxiliary1034.energy L β (Auxiliary1034.kernel L β u v (fun _ => 1) θ) ≤ ENNReal.ofReal (C' * flowG L β ^ (-(3 : ℤ)))) :
        Auxiliary1034.Bounds L β u v (E * lam^(-2:ℝ)) :=
      ⟨(h 0).1,fun θ => (h θ).2.trans (ENNReal.ofReal_le_ofReal (energy_scale hC' hC'' hc hx hx1 hG'))⟩
    have h0 : Auxiliary1034.Bounds L β 0 0 (E * lam^(-2:ℝ)) := by
      apply bounds 0 0 A hA.le (by linarith); intro θ
      have m := (Ha L (by omega) T H β hb hs₀ ht).2 θ (fun _ => 1) (fun _ => le_rfl)
      exact ⟨fun A P => (m.1 A P).1, by simpa only [Auxiliary1034.energy,Auxiliary1034.kernel,Auxiliary1034.term,pow_zero,mul_one] using m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
    have h1 : Auxiliary1034.Bounds L β q 0 (E * lam^(-2:ℝ)) := by
      apply bounds q 0 B hB.le (by linarith); intro θ
      have m := (Hb L (by omega) T H β hb hs₀ ht).2 θ (fun _ => 1) (fun _ => le_rfl)
      exact ⟨fun A P => (m.1 A P).1, by simpa only [Auxiliary1034.energy,Auxiliary1034.kernel,Auxiliary1034.term,pow_zero,mul_one] using m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
    have h2 : Auxiliary1034.Bounds L β 0 q (E * lam^(-2:ℝ)) := by
      apply bounds 0 q C hC.le (by linarith); intro θ
      have m := (Hc L (by omega) T H β hb hs₀ ht).2 θ (fun _ => 1) (fun _ => le_rfl)
      exact ⟨fun A P => (m.1 A P).1, by simpa only [Auxiliary1034.energy,Auxiliary1034.kernel,Auxiliary1034.term,pow_zero,mul_one,one_mul] using m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
    refine (mul_le_mul_right ((bound_site_moment (k := 224) (by omega) hL' hb hD' h0 h1 h2 p).trans (mul_le_mul_right hvol _)) _).trans ?_
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hx.le _), ← ENNReal.ofReal_inv_of_pos (pow_pos (Real.rpow_pos_of_pos hx _) _),
      ← Real.rpow_mul_natCast hx.le, ← Real.rpow_neg hx.le, neg_mul, neg_neg, ← ENNReal.ofReal_mul (pow_nonneg hD' _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    refine ENNReal.ofReal_le_ofReal (tail_scale hx hx1 hE (by positivity) ?_)
    have hq := (div_le_iff₀ hγ).mp hQ
    have hle : ((k-(224+224):ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k _
    linarith
  obtain ⟨i,rfl⟩ : ∃ i : Fin k, j = odd i := ⟨half j, (Auxiliary1034.site_parity j).resolve_left fun eq => by rw [eq] at hj; simp [g,ContactGraph.cycle,even] at hj⟩
  obtain ⟨u,rfl⟩ : ∃ u : Fin k, l = even u := ⟨half l, (Auxiliary1034.site_parity l).resolve_right fun eq => by rw [eq] at hl; simp [g,ContactGraph.cycle,odd] at hl⟩
  obtain ⟨h₁,h₂⟩ := arcs i u h h'
  have hv : |vRate L β| ≤ 10 := by
    have hv' := (hw.2.1 β hb hs₀ ht).2.1
    linarith [abs_nonneg (gRate L β), abs_nonneg (uRate L β)]
  have hη : eta1 L β + eta2 L β ≤ 1 := by
    have hη' := (H0.1.2.2.2 β β.coe_nonneg (by simpa using hb) hhalf' ht).2.2.2.1
    simp only [Real.toNNReal_coe] at hη'
    exact le_self_add.trans (hη'.trans (ENNReal.ofReal_le_one.mpr hx1))
  let Z := ENNReal.ofReal (zetaReal L β)
  let b := lam ^ (-γ)
  let Λ := ENNReal.ofReal b
  have hb1 : 1 ≤ b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith)
  have hb0 := zero_lt_one.trans_le hb1
  have hΛ : 1 ≤ Λ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hb1
  -- the middle estimates and the averaged marked endpoint
  have hp := Hp L (by omega) T H β hb hs₀ ht
  have hpsum := (runH j₀).2.1
  have hrowfin : (∑' A : Auxiliary1208.Shape, Auxiliary1208.prob L β A * row L β A ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrow
  have hG0 : 0 < flowG L β := Auxiliary243.flowG_pos hL' hb
  have hmD := Hd L (by omega) T H β hb hs₀ ht
  have hwfin : (∑' A : Auxiliary1208.Shape, Auxiliary1208.prob L β A *
      (attachmentRow L β (fun _ C => ENNReal.ofReal (normalizedVolume L β C ^ 2)) A.val) ^ 2) ≠ ⊤ := by
    have h1 := first_fin (L := L) (β := β) hb (flowG L β) CD hG0 _ ((hmD.2 0 (fun _ => 1) (fun _ => le_rfl)).2.2.1.trans
      (hmD.2 0 (fun _ => 1) (fun _ => le_rfl)).2.2.2)
    simpa only [mul_zero, pow_zero, ENNReal.ofReal_one, mul_one] using h1
  have hbd := fun A H : Auxiliary1208.Shape => marked_of_HS hL' hb
    (fun A => attachmentRow L β (fun _ C => ENNReal.ofReal (normalizedVolume L β C ^ 2)) A.val)
    (fun A C => ((hmD.2 0 (fun _ => 1) (fun _ => le_rfl)).1 A C).1)
    (fun A C => hmD.1 A C) A H
  have havg := avg_marked (L := L) (β := β) hb
    (fun A : Finset (Fin 6 → ℤ) => Real.sqrt (volumeBiasedReal L β fun D =>
      ‖((markedBlock L β (fun _ _ _ _ => 1))^[47]) (finLift fun C : Finset (Fin 6 → ℤ) =>
        (((∑' z : Fin 6 → ℤ, (markedContactKernel L β (fun _ _ _ _ => 1) A (z +ᵥ C)).re) /
          (flowG L β ^ 2 * chiReal L β * A.card * C.card) : ℝ) : ℂ)) D‖ ^ 2))
    (fun A H : Finset (Fin 6 → ℤ) => ∑' s, Auxiliary1294.trans L β true A H s)
    (zetaReal L β * (flowG L β)⁻¹) Cm (fun _ => Real.sqrt_nonneg _)
    (fun A => fd_eq_row hb hpsum A)
    (fun A H => tsum_nonneg fun s => by rw [Auxiliary1294.trans, kr_eq hL' hb]; positivity)
    _ hwfin (fun A H => (hbd A H).2) hrowfin ((hp.2 true))
  let X := Λ * Z * ENNReal.ofReal (chiReal L β)
  have htrace := trace_est i u h₁ h₂ (middle L β Z (Λ*Z)) (middle_shift _ _) (ENNReal.ofReal R)
    (ENNReal.ofReal S) X (Λ * Z * ENNReal.ofReal (Cm * chiReal L β))
    (fun A C => Λ * Z * ymark L β A C) hsp hrow (rate_bound hL' hb hv hη hrow)
    (fun A C B => by
      obtain ⟨h₀,h₁,h₂,_⟩ := hp.1 A.val C.val A.property C.property
      exact middle_sum hL' hb _ A C B (fun t => by cases t; exact h₀; exact h₁) h₂)
    (scale_avg (Λ * Z) _ (fun A C => ymark L β A C) havg)
  have htrace' := htrace.trans (combine_alt (Λ * Z) (ENNReal.ofReal S) (ENNReal.ofReal R)
    (chiReal L β) Cm hCm.le)
  let p := 2/5-22*γ
  have hmain : 4 * Λ^6 * (Auxiliary1294.trace L β 0 (mid L β i u (middle L β Z (Λ*Z))) / Auxiliary1294.unit L β) ≤
      ENNReal.ofReal ((1+Cm) * coeff c D₀ R * lam ^ p) := by
    have hbase : 4 * Λ^6 * ((Λ * Z * ENNReal.ofReal (chiReal L β) * ENNReal.ofReal S ^ 2 *
          (ENNReal.ofReal R + 200) ^ 2 * ENNReal.ofReal R) / Auxiliary1294.unit L β) ≤
        ENNReal.ofReal (coeff c D₀ R * lam ^ p) := by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (scale hx hx1 hγ hz hξ hχ hc hd₀ hR he hlower))
      have hs : 0 < S := by unfold S; positivity
      have ef : ENNReal.ofReal (R+200) = ENNReal.ofReal R + 200 := by rw [ENNReal.ofReal_add hR.le (by norm_num)]; norm_num
      change _ ≤ ENNReal.ofReal (4 * b^6 * (b*zetaReal L β*chiReal L β*S^2*(R+200)^2*R / _))
      conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hb0.le, ENNReal.ofReal_pow hs.le,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ef, ENNReal.ofReal_ofNat]
    calc _ ≤ 4 * Λ^6 * (ENNReal.ofReal (1+Cm) * ((Λ * Z * ENNReal.ofReal (chiReal L β) *
          ENNReal.ofReal S ^ 2 * (ENNReal.ofReal R + 200) ^ 2 * ENNReal.ofReal R) / Auxiliary1294.unit L β)) := by
          refine mul_le_mul_right (le_trans (ENNReal.div_le_div_right htrace' _) ?_) _
          exact le_of_eq (mul_div_assoc _ _ _)
      _ = ENNReal.ofReal (1+Cm) * (4 * Λ^6 * ((Λ * Z * ENNReal.ofReal (chiReal L β) *
          ENNReal.ofReal S ^ 2 * (ENNReal.ofReal R + 200) ^ 2 * ENNReal.ofReal R) / Auxiliary1294.unit L β)) := by ring
      _ ≤ ENNReal.ofReal (1+Cm) * ENNReal.ofReal (coeff c D₀ R * lam ^ p) := mul_le_mul_right hbase _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hCt : 0 ≤ Ct := by unfold Ct; positivity
  have hp : lam ≤ lam ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1 (show p ≤ 1 by unfold p; linarith)
  have result (t : Bool) : exposureIe L β (G k) (even 0) a (event t a i u (Λ/Z)) ≤
      ((1+Cm) * coeff c D₀ R + (↑(2*k : ℕ):ℝ)*Ct) * lam ^ p := by
    have hlp : 0 < lam ^ p := Real.rpow_pos_of_pos hx _
    have hcoef : 0 < coeff c D₀ R := by unfold coeff; positivity
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    refine (estimate hL' hb hx a ha hn hn' i u t Q Λ hΛ ENNReal.ofReal_ne_top).trans ?_
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), Finset.mul_sum]
    refine add_le_add hmain ((Finset.sum_le_sum (fun p _ => ht' p)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc (↑(2*k : ℕ):ℝ) Ct, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hCt)) _
  have hpred := (finRotate _).symm_apply_eq.mpr (rotate_even i).symm
  simp only [labels, hpred, ENNReal.ofReal_div_of_pos hz]
  exact ⟨result false,result true⟩

end Z6
end
