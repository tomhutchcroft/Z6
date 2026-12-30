module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAlt

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
/-- The parameters are chosen before the later entry constants. -/
theorem path_error_majorants_after_truncation_choice_of_inputs_v2
    (h_capped_deficit_path_exterior_root_bounds : ∀ (n : ℕ) (_inst : NeZero n) (α : ℝ) (hα : 0 < α) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let capped (test : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω => finLift fun F =>
            ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
              ∑ b ∈ F, ∑ c ∈ F,
                if (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β then
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * test F b c else 0)
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let N := G ^ (n + 2) * χ ^ (n + 3)
        let capFactor := ENNReal.ofReal (lam ^ (-((n - 1 : ℕ) : ℝ) * α))
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let loss (m : ℕ) (A F : Set Site) := finLift
          (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
        let Space := EuclideanSpace ℝ (Fin 6)
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let phased (k : Space) (F : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B =>
            let del := (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B F x (-k)) /
              (G * χ * B.card : ℝ)
            ‖(B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
              phasedDeletionIncrement L β F B v k‖) (clusterOff F ω u)
        let H (k : Space) (F : Finset Site) (b c : Site) :=
          G * χ * F18.contactSum L F b c (fun u v =>
            ∫ ω, phased k F u v ω + phased (-k) F v u ω ∂μ)
        let K (F : Finset Site) (b c : Site) :=
          G * χ * F18.rootErrors L β F b c
            (fun B y => |(B.card : ℝ) * contactResidual L β 1 B F *
              momentDeletionIncrement L β F B 2 y|)
            (fun B x => |2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B F *
              momentDeletionIncrement L β F B 1 x| +
              |ζ * B.card * contactResidual L β 2 B F * momentDeletionIncrement L β F B 1 x|)
        let D₁ (A : Set Site) := finLift (fun A' => ENNReal.ofReal |attachRate L β 1 A' - 1|) A
        let D₂ (A : Set Site) :=
          let D := attachRate L β 2
          finLift (fun A' => ENNReal.ofReal |D A' - volumeBiasedReal L β (finLift D)|) A
        let Htest (k : Space) (A F : Set Site) :=
          (‖markResidual L β (θ k) F‖ₑ + loss 1 F A) * loss 1 A F
        let Ktest (A F : Set Site) :=
          (D₁ F + loss 1 F A) * loss 2 A F +
          2 * Z F * (D₁ F + loss 1 F A) * loss 1 A F +
          (D₂ F + loss 2 F A) * loss 1 A F
        (∀ F B : Finset Site, Disjoint F B → F.Nonempty →
          (∑' v : Site, attachWeight L F v * momentDeletionIncrement L β F B 1 v) =
            G * χ * F.card * contactLoss L β 1 F B) ∧
        capped (fun F b c => ENNReal.ofReal (K F b c)) / ENNReal.ofReal (N * ζ) ≤
          capFactor * pair Ktest ∧
        capped (fun F b c => ENNReal.ofReal ((F.card : ℝ) * H 0 F b c)) / ENNReal.ofReal (N * ζ) ≤
          2 * capFactor * pair (fun F B => Z F * Htest 0 F B) ∧
        ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 →
          capped (fun F b c => ENNReal.ofReal (H k F b c)) / ENNReal.ofReal N ≤
            2 * capFactor * pair (Htest k))
    (h_capped_deficit_path_domain_change_bounds : ∀ (n : ℕ) (_inst : NeZero n) (α : ℝ) (hα : 0 < α) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let capped (test : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω => finLift fun F =>
            ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
              ∑ b ∈ F, ∑ c ∈ F,
                if (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β then
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * test F b c else 0)
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let N := G ^ (n + 2) * χ ^ (n + 3)
        let capFactor := ENNReal.ofReal (lam ^ (-((n - 1 : ℕ) : ℝ) * α))
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let loss (m : ℕ) (A F : Set Site) := finLift
          (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let ratio (A F : Set Site) := (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞)
        let unmarkedTest (A F : Set Site) := 2 * Y A F * loss 1 A F + ratio A F * loss 1 A F ^ 2
        let secondTest (A F : Set Site) := Y A F * loss 2 A F +
          Y A F * Z F * loss 1 A F + ratio A F * loss 1 A F * loss 2 A F
        let scalar (m : ℕ+) (F : Finset Site) (b c : Site) :=
          ∫⁻ ω, ∑' B : clustersOff F ω, mergeRate L F B *
            finLift (fun B' => ENNReal.ofReal
              |clockDeficit L β F 1 m b c - clockDeficit L β (F ∪ B') 1 m b c|) B
              ∂μ
        let phased (k : EuclideanSpace ℝ (Fin 6)) (F : Finset Site) (b c : Site) :=
          ∫⁻ ω, ∑' B : clustersOff F ω, mergeRate L F B * finLift (fun B' =>
            ‖clockLabelledG L β F b c (F16.latticePhase k) -
              clockLabelledG L β (F ∪ B') b c (F16.latticePhase k)‖ₑ) B ∂μ
        capped (scalar 1) / ENNReal.ofReal N ≤ ENNReal.ofReal C * capFactor * pair unmarkedTest ∧
        capped (scalar 2) / ENNReal.ofReal (N * ζ) ≤ ENNReal.ofReal C * capFactor * pair secondTest ∧
        capped (fun F b c => (F.card : ℝ≥0∞) * scalar 1 F b c) / ENNReal.ofReal (N * ζ) ≤
          ENNReal.ofReal C * capFactor * pair (fun A F => Z A * unmarkedTest A F) ∧
        ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * corrLength L β ≤ 1 →
          capped (phased k) / ENNReal.ofReal N ≤ ENNReal.ofReal C * capFactor * pair unmarkedTest)
    (h_marked_path_root_residual_after_closing : ∀ (n : ℕ) (_inst : NeZero n) (α : ℝ) (hα : 0 < α) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let N := G ^ (n + 2) * χ ^ (n + 3)
        let capFactor := ENNReal.ofReal (lam ^ (-((n - 1 : ℕ) : ℝ) * α))
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let loss (m : ℕ) (A F : Set Site) := finLift
          (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let test (A F : Set Site) :=
          Z F * (finLift (fun A' => ENNReal.ofReal |attachRate L β 1 A' - 1|) A + loss 1 A F)
        let mark (i : Fin n) :=
          rootBracket L β fun ω K =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              let U := pathUnion A.val
              pathWeight L A.val * ENNReal.ofReal (G * χ * (A.val i).card *
                |contactResidual L β 1 (A.val i) (otherClustersUnion A.val i)|) *
                ENNReal.ofReal (pathEndDeficit L β (A.val 0) (A.val (Fin.rev 0)) U 1 1)
        let weight (ω : Bond → Bool) (y : Fin 2 → Site) :=
          (ENNReal.ofReal (clockScale L β ^ (n - 1)))⁻¹ *
            ((pivotalDist ω (y 0) (y 1)).choose (n - 1) : ℝ≥0∞)
        (∀ i, mark i / ENNReal.ofReal (N * ζ) ≤
          two (fun ω A F _ _ _ y => weight ω y * test A F)) ∧
        two (fun ω A F _ _ _ y =>
          if (pivotalDist ω (y 0) (y 1) : ℝ) ≤ lam ^ (-α) * clockScale L β
          then weight ω y * test A F else 0) ≤ capFactor * pair (fun A F => Y A F * test A F))
    (h_deficit_path_exterior_root_pivotal_tail : ∀ (n : ℕ) (_inst : NeZero n) (α : ℝ) (hα : 0 < α) (s : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let N := G ^ (n + 2) * χ ^ (n + 3)
        let tail (test : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω => finLift fun F =>
            ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
              ∑ b ∈ F, ∑ c ∈ F,
                if lam ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * test F b c else 0)
        let h (m : ℕ) (F : Finset Site) (b c : Site) :=
          ∫⁻ ω, ∑' B : clustersOff F ω, (B.val.encard : ℝ≥0∞) ^ m *
            (∑' x : B.val, ENNReal.ofReal (interaction L (b - x.val))) *
            (∑' y : B.val, ENNReal.ofReal (interaction L (c - y.val))) ∂μ
        let Space := EuclideanSpace ℝ (Fin 6)
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let phased (k : Space) (F : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B =>
            let del := (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B F x (-k)) /
              (G * χ * B.card : ℝ)
            ‖(B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
              phasedDeletionIncrement L β F B v k‖) (clusterOff F ω u)
        let H (k : Space) (F : Finset Site) (b c : Site) :=
          G * χ * F18.contactSum L F b c (fun u v =>
            ∫ ω, phased k F u v ω + phased (-k) F v u ω ∂μ)
        let K (F : Finset Site) (b c : Site) :=
          G * χ * F18.rootErrors L β F b c
            (fun B y => |(B.card : ℝ) * contactResidual L β 1 B F *
              momentDeletionIncrement L β F B 2 y|)
            (fun B x => |2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B F *
              momentDeletionIncrement L β F B 1 x| +
              |ζ * B.card * contactResidual L β 2 B F * momentDeletionIncrement L β F B 1 x|)
        let bound := C * N * G⁻¹ * lam ^ ((s + 2 : ℕ) * α + (1 / 2 : ℝ))
        (∀ (ω : Bond → Bool) (b : Site) (c : cluster ω b),
          let Z := normalizedVolume L β (cluster ω b)
          let ratio := (pivotalDist ω b c : ℝ) / clockScale L β
          (lam ^ (-α) < ratio → Z⁻¹ ≤ lam ^ (2 * α) * scaledPivotalRatio L β ω b c ^ 2) ∧
          (if lam ^ (-α) < ratio then (1 : ℝ) else 0) ≤ lam ^ ((s : ℝ) * α) * ratio ^ s) ∧
        (∀ (F : Finset Site) (b c : Site), b ∈ F → c ∈ F →
          ENNReal.ofReal (K F b c) ≤ ENNReal.ofReal (C * χ) *
              (h 3 F b c + ENNReal.ofReal ζ * h 2 F b c) ∧
          ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 → ENNReal.ofReal (H k F b c) ≤
            ENNReal.ofReal (C * χ) * h 2 F b c) ∧
        tail (fun F b c => ENNReal.ofReal (K F b c)) ≤ ENNReal.ofReal (bound * ζ) ∧
        tail (fun F b c => ENNReal.ofReal ((F.card : ℝ) * H 0 F b c)) ≤ ENNReal.ofReal (bound * ζ) ∧
        ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 →
          tail (fun F b c => ENNReal.ofReal (H k F b c)) ≤ ENNReal.ofReal bound)
    (h_collapsed_path_domain_change_tail_bounds : ∀ (n : ℕ) (_inst : NeZero n) (α : ℝ) (hα : 0 < α) (s : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let norm := G ^ (n + 2) * χ ^ (n + 3)
        let row (F : Finset Site) (f : Finset Site → ℝ≥0∞) :=
          ∫⁻ ω, ∑' C : clustersOff F ω, mergeRate L F C.val * finLift f C.val ∂percolationMeasure L β
        let l (F C : Finset Site) (b : Site) :=
          ∑' v, ENNReal.ofReal (interaction L (v - b) * momentDeletionIncrement L β F C 1 v)
        let W (b : Site) (C : Finset Site) := ∑ v ∈ C, ENNReal.ofReal (interaction L (v - b))
        let D (p : ℕ+) (F : Finset Site) (b c : Site) :=
          row F fun C => ENNReal.ofReal |clockDeficit L β F 1 p b c -
            clockDeficit L β (F ∪ C) 1 p b c|
        let tail (f : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β fun ω => finLift fun F =>
            ∑ b ∈ F, ∑ c ∈ F,
              if lam ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
                ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * f F b c
              else 0
        (∀ F : Finset Site, ∀ b ∈ F, ∀ c ∈ F,
          (∀ A : Finset Site, l F A b ≤ ENNReal.ofReal χ) ∧
          row F (fun A => l F A b) = row F (fun A => W b A * A.card) ∧
          D 1 F b c ≤ ENNReal.ofReal (2 * χ) * row F (fun A => A.card * (W b A + W c A)) ∧
          D 2 F b c ≤ ENNReal.ofReal (2 * χ * ζ) *
            row F (fun A => A.card * ENNReal.ofReal (1 + normalizedVolume L β A) * (W b A + W c A))) ∧
        tail (D 1) ≤ ENNReal.ofReal (C * norm * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)) ∧
        tail (D 2) ≤ ENNReal.ofReal (C * norm * ζ * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)) ∧
        tail (fun F b c => F.card * D 1 F b c) ≤
          ENNReal.ofReal (C * norm * ζ * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)))
    (h_marked_path_domain_change_cap_and_tails : ∀ (n : ℕ) (_inst : NeZero n) (α γ q : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hq : 0 < q) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let norm := G ^ (n + 2) * χ ^ (n + 3) * ζ
        let loss := fun (U : Shape) (b c : Site) (C : Shape) =>
          clockDeficit L β U 1 1 b c - clockDeficit L β (U ∪ C) 1 1 b c
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C.val * f A C.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let pairTest := pair fun A C => mergeRate L A C / ENNReal.ofReal (G * χ) *
          finLift (fun F => finLift (fun S => ENNReal.ofReal (contactLoss L β 1 F S)) C) A
        let collapse (seed : (Bond → Bool) → Site → Site → Prop) (exterior : Shape → Prop) :=
          rootBracket L β fun ω => finLift fun F =>
            ∑ b ∈ F, ∑ c ∈ F,
              if seed ω b c then
                ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
                ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) *
                ∫⁻ η, ∑' C : clustersOff F η,
                  mergeRate L F C.val * finLift (fun A =>
                    if exterior A then ENNReal.ofReal ((A.card : ℝ) * loss F b c A) else 0) C.val
                  ∂percolationMeasure L β
              else 0
        let good := fun (ω : Bond → Bool) (b c : Site) =>
          (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β
        let small := fun C : Shape => (C.card : ℝ) ≤ lam ^ (-γ) * ζ
        (∀ U C : Shape, Disjoint U C → ∀ b ∈ U, ∀ c ∈ U, 0 ≤ loss U b c C) ∧
        collapse good small ≤
          ENNReal.ofReal (C * norm * lam ^ (-((n - 1 : ℕ) : ℝ) * α - γ)) * pairTest ∧
        collapse good (fun A => ¬ small A) ≤ ENNReal.ofReal (C * norm * lam ^ q) ∧
        collapse (fun ω b c => ¬ good ω b c) (fun _ => True) ≤
          ENNReal.ofReal (C * norm * lam ^ q) ∧
        ∀ i : Fin n,
          let actual := rootBracket L β fun ω => finLift fun F =>
            ∑' A : {A : Fin n → Shape // (fun l => (A l : Set Site)) ∈ cycleTuples n ω F},
              let U := pathUnion A.val
              pathWeight L A.val *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                  ∫⁻ η, ∑' B : clustersOff U η, mergeRate L (A.val i) B.val *
                    finLift (fun C => ENNReal.ofReal ((C.card : ℝ) * loss U b c C)) B.val
                    ∂percolationMeasure L β
          actual ≤ collapse good small + collapse good (fun A => ¬ small A) +
            collapse (fun ω b c => ¬ good ω b c) (fun _ => True))
    (h_two_end_deficit_and_path_chord_bounds : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (n : ℕ) [NeZero n],
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let ζ := zetaReal L β
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Md (m : ℕ+) (A F : Set Site) :=
          ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let chord (m : ℕ+) (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
          rootBracket L β fun ω K =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              pathWeight L A.val * mark A.val *
                ENNReal.ofReal (pathEndDeficit L β (A.val 0) (A.val (Fin.rev 0))
                  (pathUnion A.val) 1 m) *
                ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), mergeRate L (A.val j) (A.val l)
        let unit := C * G * χ * cycleUnitU L β (n + 1) * lam ^ c
        pair (fun A F => Y A F * (Md 1 A F + Md 2 A F + (Z A + Z F) * Md 1 A F)) ≤
          ENNReal.ofReal (C * lam ^ (1 + c)) ∧
        chord 1 (fun _ => 1) ≤ ENNReal.ofReal unit ∧
        chord 2 (fun _ => 1) ≤ ENNReal.ofReal (unit * ζ) ∧
        ∀ i : Fin n, chord 1 (fun A => (A i).card) ≤ ENNReal.ofReal (unit * ζ))
    (h_finite_deficit_path_pair_test_sum : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let loss (m : ℕ) (A F : Set Site) :=
          finLift (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
        let test (q : Fin 3) (k : EuclideanSpace ℝ (Fin 6)) (A : Set Site) :=
          let θ : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
          if q = 0 then finLift (fun A' => ENNReal.ofReal |attachRate L β 1 A' - 1|) A
          else if q = 1 then
            let D := attachRate L β 2
            finLift (fun A' => ENNReal.ofReal |D A' - volumeBiasedReal L β (finLift D)|) A
          else ‖markResidual L β θ A‖ₑ
        let Tsum (k : EuclideanSpace ℝ (Fin 6)) :=
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i.val + j.val ≤ 2),
            ∑ p : Fin 2, ∑ p' : Fin 2, ∑ q : Fin 3,
              pair (fun A F => Z A ^ i.val * Z F ^ j.val *
                (Y A F * (test q k A + loss (p.val + 1) A F) +
                (test q k F + loss (p.val + 1) F A) * loss (p'.val + 1) A F +
                (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞) *
                  loss (p.val + 1) A F * loss (p'.val + 1) A F))
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        (⨆ k : {k : EuclideanSpace ℝ (Fin 6) // ‖k‖ * corrLength L β ≤ 1}, Tsum k.val) ≤
          ENNReal.ofReal (C * lam ^ (1 + ca)))
    (n : ℕ) [NeZero n] (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Weight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let unit := G * χ * cycleUnitU L β (n + 1)
        let norm := G ^ (n + 2) * χ ^ (n + 3)
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        let α := ca / (8 * n)
        let γ := ca / 4
        let path (w : Weight) (f : Tuple → Site → Site → ℝ≥0∞) :=
          rootBracket L β fun ω => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n ω F},
              pathWeight L A.val *
              ∑ b ∈ A.val 0, ∑ d ∈ A.val (Fin.rev 0),
                (w ω A.val b d : ℝ≥0∞) *
                ∑' u : {u : Site // u ∉ pathUnion A.val}, ∑' v : {v : Site // v ∉ pathUnion A.val},
                  ENNReal.ofReal (interaction L (u.val - b) * interaction L (v.val - d)) * f A.val u v
        let off (U : Shape) (f : Shape → ℝ≥0∞) :=
          ∫⁻ ω, ∑' B : clustersOff U ω, mergeRate L U B.val * finLift f B.val ∂percolationMeasure L β
        let root (U : Shape) (u : Site) (f : Shape → ℝ≥0∞) :=
          ∫⁻ ω, finLift f (clusterOff U ω u) ∂percolationMeasure L β
        let chords (A : Tuple) :=
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), mergeRate L (A i) (A j)
        let root₁ (U B : Shape) := |(offAttachMoment L β U B 1).toReal - G * χ * B.card|
        let root₂ (U B : Shape) :=
          |(offAttachMoment L β U B 2).toReal - G * χ * ζ * (1 + vRate L β / 3) * B.card|
        let q₁ (U : Shape) := offDeficit L β U 1 1
        let q₂ (U : Shape) := offDeficit L β U 1 2
        let ink (U B : Shape) (m : ℕ+) (v : Site) := momentDeletionIncrement L β U B m v
        let d (k : EuclideanSpace ℝ (Fin 6)) (U : Shape) (u v : Site) :=
          ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let r (k : EuclideanSpace ℝ (Fin 6)) :=
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let phaseRoot (k : EuclideanSpace ℝ (Fin 6)) (U B : Shape) (v : Site) :=
          let a := ∑' x, (attachWeight L B x : ℂ) * ∑' y,
            F16.latticePhase (-k) y * ((twoPointOff L β (U ∪ B) x y).toReal : ℂ)
          ‖a - (G * χ : ℝ) * r k * fourierVolume (-k) B‖ *
            ‖phasedDeletionIncrement L β U B v k‖
        unit = lam * norm ∧
        lam ^ (1 + ca - ((n - 1 : ℕ) : ℝ) * α - γ) ≤ lam ^ (1 + ca / 2) ∧
        ∀ w : Weight, (∀ ω A b d, w ω A b d ≤ 1) →
          (∀ A b d, Measurable (fun ω => w ω A b d)) → (n ≠ 1 → w = fun _ _ _ _ => 1) →
        ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * corrLength L β ≤ 1 →
        ∀ i : Fin n,
          let EH := path w fun A u v =>
            let U := pathUnion A
            root U u (fun B => ENNReal.ofReal (phaseRoot k U B v)) +
            root U v (fun B => ENNReal.ofReal (phaseRoot (-k) U B u)) +
            chords A * ENNReal.ofReal ‖d k U u v‖ +
            off U (fun B => ENNReal.ofReal ‖d k U u v - d k (U ∪ B) u v‖)
          let EA := path w fun A u v =>
            let U := pathUnion A
            ((A i).card : ℝ≥0∞) *
              (root U u (fun B => ENNReal.ofReal (root₁ U B * ink U B 1 v)) +
              root U v (fun B => ENNReal.ofReal (root₁ U B * ink U B 1 u)) +
              chords A * ENNReal.ofReal (q₁ U u v) +
              off U (fun B => ENNReal.ofReal |q₁ U u v - q₁ (U ∪ B) u v|)) +
            ENNReal.ofReal (root₁ (otherClustersUnion A i) (A i) * q₁ U u v) +
            (∫⁻ ω, ∑' B : clustersOff U ω, mergeRate L (A i) B.val * finLift (fun S =>
              ENNReal.ofReal ((S.card : ℝ) * |q₁ U u v - q₁ (U ∪ S) u v|)) B.val
              ∂percolationMeasure L β)
          let EK := path w fun A u v =>
            let U := pathUnion A
            root U u (fun B => ENNReal.ofReal (root₁ U B * ink U B 2 v)) +
            root U v (fun B => ENNReal.ofReal ((2 * B.card * root₁ U B + root₂ U B) * ink U B 1 u)) +
            chords A * ENNReal.ofReal (q₂ U u v) +
            off U (fun B => ENNReal.ofReal |q₂ U u v - q₂ (U ∪ B) u v|)
          EH / ENNReal.ofReal unit + EA / ENNReal.ofReal (unit * ζ) +
            EK / ENNReal.ofReal (unit * ζ) ≤ ENNReal.ofReal (C * lam ^ c) := by
  exact path_error_majorants_after_truncation_choice_alt_of_inputs
    h_capped_deficit_path_exterior_root_bounds h_capped_deficit_path_domain_change_bounds
    h_marked_path_root_residual_after_closing h_deficit_path_exterior_root_pivotal_tail
    h_collapsed_path_domain_change_tail_bounds h_marked_path_domain_change_cap_and_tails
    h_two_end_deficit_and_path_chord_bounds h_finite_deficit_path_pair_test_sum
    n Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
