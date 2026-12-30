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
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
import Z6.Proofs.CappedAlternatingTraceExteriorOfInputs

/-! # Exterior frequencies of the capped alternating trace (two inputs) -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- The frequency integral uses the capped word with the even projections inserted. An ordinary odd
position is unmarked and untested. -/
theorem capped_alternating_trace_exterior_of_inputs_v2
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
    (h_global_operator_norm_and_square_integral : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
    (m : ℕ) [NeZero m] (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
          bound ≤ C₁ * lam ^ (1 / 100 : ℝ)
  := capped_alternating_trace_exterior_of_inputs h_wide_ball_operator_tail h_global_operator_norm_and_square_integral m Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
