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
import Z6.Proofs.WideBallTraceWordExpansion

/-! # Wide-ball trace word expansion, conditional form -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6

set_option linter.unusedVariables false in
theorem wide_ball_trace_word_expansion_of_inputs
    (h_wide_ball_operator_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
    (h_compressed_two_frequency_marked_kernel : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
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
        let lam := flowLambda L β
        let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
        let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
        let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * lam ^ (-1 / 128 : ℝ)
        let u := normalizedMark L β
        let T := contactOperator L β
        let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
            ENNReal.ofReal (C₀ ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ₁ θ₂, near θ₁ → near θ₂ → ∀ (f : Set (Fin 6 → ℤ) → ℂ) (b : ℝ≥0),
          IsCovariant (θ₁ - θ₂) f → (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ b) →
          ∀ v ∈ clusterHilbert L β θ₂,
            let scalar := r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun A => f A * u θ₂ A)
            let actual := Q (markedBlock L β (fun _ E _ _ => f E) (Q v))
            let inner := clusterInner L β (Q (u θ₂)) v
            sq (fun A => actual A - scalar * Q (u θ₁) A * inner) ≤
              ENNReal.ofReal ((C₀ * b) ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v)
    (h_capped_alternating_trace_exterior : ∀ (m : ℕ) (inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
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
          bound ≤ C₁ * lam ^ (1 / 100 : ℝ))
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
            ENNReal.ofReal (C₀ * lam ^ (1 / 576 - (n : ℝ) / 28800)) :=
  wide_ball_trace_word_expansion_alt_of_inputs h_wide_ball_operator_profile
    h_compressed_two_frequency_marked_kernel h_capped_alternating_trace_exterior m Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
end
