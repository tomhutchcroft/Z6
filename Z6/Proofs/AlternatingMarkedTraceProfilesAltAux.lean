module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Evolution.StoppedGrowthLowerBound
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Assembly.PhiBounds
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux4
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux8
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux9
import Z6.Assembly.StoppedScaleWindow

/-!
# Alternating marked trace profiles

Combines the trace, cutoff, exterior, expansion, main-word and attachment estimates.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary2975.AlternatingMarkedTraceProfiles

theorem Auxiliary2986.core
    (h_even_cycle_trace_and_volume_truncation : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ D > (0 : ℝ), ∀ (a b : Fin m → ℕ) (ν P : ℝ), 0 < ν → 0 < P →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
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
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ test : Fin m → ℕ → ℝ≥0, (∀ j n, test j n ≤ 1) →
          let fe := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ a j)
          let fo := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ b j)
          let H := fun θ j (A C : Sh) => ((Z A : ℂ) ^ a j) *
            block θ (fun E => (Z E : ℂ) ^ b j) (test j) A C
          let cap := flowLambda L β ^ (-ν)
          let cut := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => if k j = 0 ∨ Z A ≤ cap
            then ENNReal.ofReal (Z A ^ k j) else 0
          let ordinary := Finset.univ.filter fun j => a j = 0 ∧ b j = 0 ∧ ∀ n, test j n = 1
          (∀ θ j A C, Summable (term θ (fun E => (Z E : ℂ) ^ b j) (test j) A C)) ∧
          (∀ θ, Summable (wordTerm (H θ))) ∧ Integrable (fun θ => tr (H θ)) (nuMeasure L β) ∧
          mass fe fo test < ⊤ ∧
          (ordinaryMass a b test : ℂ) = (∫ θ, tr (H θ) ∂nuMeasure L β) / (continuumC4 : ℂ) ∧
          ((Finset.univ.filter (fun j => 0 < a j)).card +
              (Finset.univ.filter (fun j => 0 < b j)).card ≤ 4 →
            2 ≤ ordinary.card →
            mass fe fo test ≤ ENNReal.ofReal (C * flowLambda L β ^ (-D)) ∧
            mass fe fo test - mass (cut a) (cut b) test ≤ ENNReal.ofReal (C * flowLambda L β ^ P)) )
    (h_capped_cycle_excluded_even_shapes : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
            ENNReal.ofReal (C₀ * lam ^ (1 / 100 : ℝ)) )
    (h_capped_alternating_trace_exterior : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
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
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let p := (Finset.univ.filter fun j => b j = 0 ∧ j ∉ J).card
          let H := fun θ j (A C : Sh) => if good A ∧ good C then mark (a j) A *
            block θ (mark (b j)) (test j) A C else 0
          let bound := C₀ * cap ^ n * flowG L β ^ (-(4 : ℤ)) * lam ^ (((p : ℝ) - 2) / 288)
          352 ≤ p ∧ (∀ θ, Summable (wordTerm (H θ))) ∧
          (∫⁻ θ in {θ | Ω < torusFreqNorm θ * corrLength L β},
            ‖tr (H θ)‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal bound ∧
          bound ≤ C₁ * lam ^ (1 / 100 : ℝ) )
    (h_wide_ball_trace_word_expansion : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        (∀ θ ∈ ball, ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => B v A - ((profilePsi (w θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A)
            ≤ ENNReal.ofReal ((C₀ * lam ^ (1 / 288 : ℝ)) ^ 2) * sq v) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
          let lead := fun θ j (A C : Sh) =>
            if j ∈ J then actual θ j A C else
              (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
          let choices := (Finset.univ \ J).powerset
          let H := fun θ j (A C : Sh) =>
            if good A ∧ good C then mark (a j) A * actual θ j A C else 0
          let word := fun θ (S : Finset (Fin m)) j (A C : Sh) =>
            if good A ∧ good C then mark (a j) A *
              (if j ∈ S then actual θ j A C - lead θ j A C else lead θ j A C) else 0
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧
            (∀ S ∈ choices, Summable (wordTerm (word θ S))) ∧
            tr (H θ) = ∑ S ∈ choices, tr (word θ S)) ∧
          (∑ S ∈ choices.erase ∅, ∫⁻ θ in ball, ‖tr (word θ S)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * lam ^ (1 / 576 - (n : ℝ) / 28800)) )
    (h_leading_marked_trace_word : ∀ (m : ℕ) (_inst : NeZero m) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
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
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let pF := ∑' A : Sh, if good A.val then 0 else prob A
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        let innerBall := {θ | torusFreqNorm θ * corrLength L β ≤ Ω₀}
        (∀ θ ∈ ball, (∑' A : Sh, if good A.val then 0 else prob A * ‖u θ A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C₀ * Ω) * pF ^ (1 / 2 : ℝ)) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
          let lead := fun θ j (A C : Sh) =>
            if j ∈ J then actual θ j A C else
              (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
          let H := fun θ j (A C : Sh) => mark (a j) A * lead θ j A C
          let HQ := fun θ j (A C : Sh) => if good A ∧ good C then H θ j A C else 0
          let main := fun θ => ∏ j, scalar θ (a j) *
            (if j ∈ J then me θ (test j) else
              if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
              else markRayleigh L β θ ^ 2 * scalar θ (b j))
          let model := fun z => profilePsi z ^ (2 * m) *
            (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
            ∏ j ∈ J, profile j z
          let h := 2 * m - n - 2 * J.card
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧ Summable (wordTerm (HQ θ)) ∧
            (∀ j ∈ J, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧ tr (H θ) = main θ) ∧
          (∫⁻ θ in ball, ‖tr (HQ θ) - main θ‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * lam ^ (59 / 200 - 7 / 128 - (n : ℝ) / 28800)) ∧
          (∫⁻ θ in innerBall, ‖main θ - (model (w θ) : ℂ)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * (ε + lam ^ (0.00002 : ℝ))) ∧
          (∀ θ ∈ ball \ innerBall, ‖main θ‖ ≤ C₀ * profilePsi (w θ) ^ h) ∧
          (∫⁻ θ in ball \ innerBall, ‖main θ‖ₑ ∂nuMeasure L β) +
              (∫⁻ z in {z | Ω₀ < ‖z‖}, ‖model z‖ₑ ∂omegaMeasure) ≤
            ENNReal.ofReal (C₀ * Ω₀ ^ (6 - 2 * (h : ℝ))) ∧
          (∀ θ ∈ innerBall, ∀ k : ℕ, k ≤ 2 →
            ‖scalar θ k - (∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * (Z A : ℂ) ^ k * u θ A)‖ ≤
              C₀ * lam ^ P) )
    (h_stopped_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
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
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ Φ β < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| +
       |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
       |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
    (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ)) ∧
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * d ^ (1 / 4000000 : ℝ) )
 (m : ℕ) [NeZero m] (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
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
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
          (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
            UnitAddTorus (Fin 6))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
        (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let model := fun z => profilePsi z ^ (2 * m) *
              (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
              ∏ j ∈ J, profile j z
            let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
            (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            Integrable model omegaMeasure ∧ I < ⊤ ∧
            |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
        (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
          (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
          let test := fun j => if j = l then f else fun _ => 1
          let bound := ENNReal.ofReal C₀ * ((∑' A, prob A * f A) + ENNReal.ofReal
            (flowLambda L β ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound) := by
  classical
  obtain ⟨τt, hτt, Ht⟩ := h_even_cycle_trace_and_volume_truncation
    m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τb, hτb, Hb⟩ := h_capped_cycle_excluded_even_shapes
    m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τx, hτx, Hx⟩ := h_capped_alternating_trace_exterior
    m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  -- A second, unmarked even trace controls exceptional exterior frequencies
  -- for both kinds of multiplier. Its threshold also precedes the entry data.
  obtain ⟨τu, hτu, Hu⟩ := h_capped_alternating_trace_exterior
    4096 inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τw, hτw, Hw⟩ := h_wide_ball_trace_word_expansion
    m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τm, hτm, Hm⟩ := h_leading_marked_trace_word
    m inferInstance 1 one_pos Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τp, hτp, Hp⟩ := h_stopped_cycle_attachment_profiles
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth

  refine ⟨min (min (min τt τb) (min τx τw)) (min (min τm τp) τu), by positivity, ?_⟩
  intro τe hτ hmax Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo
  simp only [le_min_iff] at hmax
  obtain ⟨⟨⟨ht₁, hb₁⟩, hx₁, hw₁⟩, ⟨hm₁, hp₁⟩, hu₁⟩ := hmax
  obtain ⟨_,_,trunc⟩ := Ht τe hτ ht₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨B,hB,Nb,hb⟩ := Hb τe hτ hb₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cx,hCx,Cx',hCx',Nx,hx⟩ := Hx τe hτ hx₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cu,hCu,Cu',hCu',Nu,hu⟩ := Hu τe hτ hu₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cw,hCw,Nw,hw⟩ := Hw τe hτ hw₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cm,hCm,Nm,hm⟩ := Hm τe hτ hm₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo
  obtain ⟨Cp,hCp,Np,hp⟩ := Hp τe hτ hp₁ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo
  let DegreePairs := (Fin m → Fin 3) × (Fin m → Fin 3)
  choose Ct hCt Nt htrace using fun ab : DegreePairs =>
    trunc (fun j => (ab.1 j).val) (fun j => (ab.2 j).val) 1 1 one_pos one_pos
  let Ntrace := Finset.univ.sup Nt
  obtain ⟨c,hc,_,_,_,_,_,_,Nc,hscale⟩ := stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  let V := max Cp Cw
  have hV : 0 < V := lt_max_of_lt_left hCp
  obtain ⟨Ns,hs⟩ := Auxiliary269.exists_entryJ_small hc₀ (pow_pos (inv_pos.mpr hV) 50000)
  let C := (1 + continuumC4⁻¹) * (1 + 2 * B + Cx' + Cw + 3 * Cm)
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  let X := Xcost c
  let F := Ccost c B Cw Cp
  let G := Hcost m c Cu Cp
  let D := max C (totalCost m X F G B Cm Cp)
  have hD : 0 < D := lt_max_of_lt_left (by dsimp [C]; positivity)
  have hDC : C ≤ D := le_max_left ..
  have hDT : totalCost m X F G B Cm Cp ≤ D := le_max_right ..
  refine ⟨D, hD,
    max (max Ntrace (max Nu Nc)) (max (max (max Nb Nx) (max Nw Nm)) (max (max Np Ns) (max 1 ⌈c₀⁻¹⌉₊))), ?_⟩
  intro L hL T H β hβ he ht
  simp only [ge_iff_le, max_le_iff] at hL
  have hL1 : 1 ≤ L := hL.2.2.2.1
  obtain ⟨hβhalf,hLamentry⟩ := Auxiliary269.lambda_le_of_stopped hL1 H.1 hβ he ht
  obtain ⟨hχ,hLam,hξ,hLamid⟩ := Auxiliary269.stopped_facts hL1 hβ hβhalf
  have hLam1 := (Auxiliary242.lambda_le_one hL1 hL.2.2.2.2 H.1 hβ he ht).2
  have hvsmall : V * flowLambda L β ^ (0.00002 : ℝ) ≤ 1 := by
    have hpow := Real.rpow_le_rpow hLam.le
      (hLamentry.trans (hs L hL.2.2.1.2 hL1)) (show (0:ℝ) ≤ 0.00002 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hV).le] at hpow
    norm_num only [Nat.cast_ofNat, show (50000 : ℝ) * 0.00002 = 1 by norm_num, Real.rpow_one] at hpow
    have hcc : flowLambda L β ^ (0.00002 : ℝ) ≤ V⁻¹ := by convert hpow using 1; norm_num
    calc
      _ ≤ V * V⁻¹ := mul_le_mul_of_nonneg_left hcc hV.le
      _ = _ := mul_inv_cancel₀ hV.ne'
  have hsmall : Cp * flowLambda L β ^ (0.00002 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left Cp Cw) (by positivity : 0 ≤ flowLambda L β ^ (0.00002:ℝ))).trans hvsmall
  have hwsmall : Cw * flowLambda L β ^ (1/288 : ℝ) ≤ 1 :=
    (mul_le_mul (le_max_right Cp Cw) (Real.rpow_le_rpow_of_exponent_ge hLam hLam1
      (by norm_num : (0.00002:ℝ) ≤ 1/288))
      (by positivity) hV.le).trans hvsmall
  have summableWords (a b : Fin m → ℕ) (hab : ∀ j, a j ≤ 2 ∧ b j ≤ 2)
      (t : Fin m → ℕ → ℝ≥0) (htest : ∀ j n, t j n ≤ 1) :
      (∀ j A C, Summable (Auxiliary170.term L β 0 (b j) (t j) A C)) ∧
      Summable (Auxiliary170.word L β a b t 0) := by
    let ab : DegreePairs := (fun j => ⟨a j, Nat.lt_succ_of_le (hab j).1⟩,
      fun j => ⟨b j, Nat.lt_succ_of_le (hab j).2⟩)
    have hN : Nt ab ≤ L :=
      (Finset.le_sup (f := Nt) (Finset.mem_univ ab)).trans hL.1.1
    have hh := htrace ab L hN T H β hβ he ht t htest
    exact ⟨hh.1 0, hh.2.1 0⟩
  have bad := hb L hL.2.1.1.1 T H β hβ he ht
  have exterior := hx L hL.2.1.1.2 T H β hβ he ht
  have wide := hw L hL.2.1.2.1 T H β hβ he ht
  have leading := hm L hL.2.1.2.2 T H β hβ he ht

  have hhigh := hu L hL.1.2.1 T H β hβ he ht
  have hG := ((hscale L hL.1.2.2 T H.1).2.2 β hβ
    (by linarith only [he,Auxiliary269.one_le_entryS0 hL1]) ht).2.2.2.1
  obtain ⟨hist,hg,hen,hweak,hop,hth,hrow,hcy⟩ := H
  have prof := hp L hL.2.2.1.1 T
    ⟨hist,hg,hen,hweak,hop,hth,hrow,hcy⟩ β hβ he ht
  have base := compare_at hL1 hβ hβhalf hLam1 hB hCx' hCw hCm hsmall summableWords bad exterior wide leading prof

  have hβ₀ : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hβhalf)
  obtain ⟨hnear,hvol,hray,henergy⟩ := stopped_controls hL1 hβ₀ hβ hLam hLam1 hCp hsmall prof
  have hbad (hr : 1408 ≤ 2*m) : badProb L β ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)) :=
    (bad (fun _ => 0) (fun _ => 0) ∅ (fun _ _ => 1)
      (by simp) (by simp) (by simpa using hr) (by simp) (by simp) (by simp) (by simp)).1
  have hsetup (hr : 1408 ≤ 2*m) : Setup L β m X F G :=
    setup hc hB hCw hCp hCu hL1 hβ₀ hβ hξ hLam hLam1 hG hwsmall (hbad hr)
      (fun θ hθ => wide_op (by positivity) (wide.1 θ hθ)) hnear henergy
      (high_bridge (m:=4096) hL1 hβ hhigh (by decide))
  intro Sh prob Z graph root half degrees ordinaryMass mass w θw u tested me integrand volPoly Ω₀ moment err
  constructor
  · intro a b J test n hab hn hr hJ hsep htest hout ε profile hε hpJ happ model I
    obtain ⟨hi, hi', hI, happrox, hclip, hmul⟩ :=
      base a b J test hab hn hr hJ hsep htest hout ε profile hε hpJ happ
    have htol : 0 ≤ ε + tol L β := add_nonneg hε (Real.rpow_nonneg hLam.le _)
    refine ⟨hi, hi', hI, happrox.trans (mul_le_mul_of_nonneg_right hDC htol), ?_⟩
    intro l f hl hf hfz pf dom If
    obtain ⟨hint, hIf, hbound⟩ := hmul l f hl hf hfz
    refine ⟨hint, hIf, ?_, hbound⟩
    let e j := if j = l then f else moment (a j)
    let o j := moment (b j)
    have he' j A : e j A ≤ moment (a j) A := by
      unfold e; split_ifs with h
      · exact h ▸ hf A
      · exact le_rfl
    have hz (k : ℕ) A (s : Site) : moment k (s +ᵥ A) = moment k A := by
      simp only [moment, Z, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, Finset.card_vadd_finset]
    have hc := (hclip e o he' (fun _ _ => le_rfl)
      (fun j A s => by unfold e; split_ifs; exact hfz _ _; exact hz _ _ _) (fun j => hz (b j))).2
    let R : Rows m := ⟨a,b,J,test,hab,hn,hr,hJ,hsep,htest,hout⟩
    have hr' : 1408 ≤ 2*m := (Nat.le_add_left _ _).trans hr
    have hs' := hsetup hr'
    have hlead := leading.2 a b J test hab hn hr hJ hsep htest hout ε profile hε hpJ happ
    have herr := R.parent_error hs' hCm hε profile hpJ hlead.2.1 hlead.2.2.1
    exact (R.conclusion hs' hB hCm hCp hLamid (hbad hr') hnear hvol hlead.2.2.2.2.2
      hε profile hpJ herr l hl f hf hfz If.toReal hc).trans (mul_le_mul_of_nonneg_right hDT htol)
  · intro hr l f hf hfz test bound
    have hzero := base (fun _ => 0) (fun _ => 0) ∅ (fun _ _ => 1)
      (by simp) (by simp) (by simpa using hr) (by simp) (by simp) (by simp) (by simp)
      0 (fun _ _ => 1) le_rfl (by simp) (by simp)
    have hclip := hzero.2.2.2.2.1
    have he' j A : test j A ≤ moment 0 A := by
      simp only [test, moment, pow_zero, ENNReal.ofReal_one]
      split_ifs; exact hf A; exact le_rfl
    have hz j A (s : Site) : test j (s +ᵥ A) = test j A := by simp only [test]; split_ifs; exact hfz _ _; rfl
    have ho j A : (1 : ℝ≥0∞) ≤ moment ((fun _ : Fin m => 0) j) A := by simp [moment]
    have hEven := hclip test (fun _ _ => 1) he' ho hz (fun _ _ _ => rfl)
    have hOdd := hclip (fun _ _ => 1) test ho he' (fun _ _ _ => rfl) hz
    have hsingle := single_site (hsetup hr) hB hCm hCp hnear hray hr l f hf hD.le hDT
    constructor
    · exact hsingle test (fun _ _ => 1) ∅ (Finset.empty_subset _) he' ho hz (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (Or.inl ⟨by simp,by simp [test]⟩) _ hEven
    · exact hsingle (fun _ _ => 1) test {l} (Finset.Subset.refl _) ho he' (fun _ _ _ => rfl) hz
        (fun i hi A => by simp [test,show i ≠ l by simpa using hi])
        (Or.inr ⟨by simp,by simp [test]⟩) _ hOdd

end Z6
end
