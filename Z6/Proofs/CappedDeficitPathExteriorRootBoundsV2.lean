module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Assembly.FlowGFlowVBounds

/-!
# Capped exterior root errors for deficit paths

The switching hypothesis bounds the coefficient after the path has been collapsed. Exterior deletion
gives the moment sums and the phased attachment hypothesis bounds the complex subtraction. The
hierarchy and the finite pair-test bound are also hypotheses, but the estimates here apply directly
to the displayed errors and do not use them.
-/

public section

open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

theorem capped_deficit_path_exterior_root_bounds_of_inputs_v2
    (h_deficit_path_switching_weight_below_pivotal_cap : ∀ (α : ℝ) (_hα : 0 < α) (n : ℕ) (_inst : NeZero n)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let lam := flowLambda L β
            0 < lam ∧ G ^ (n + 2) * χ ^ (n + 3) = G * χ * cycleUnitU L β (n + 1) / lam ∧
            ∀ (ω : Bond → Bool) (b c : Site), c ∈ cluster ω b →
              (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β →
              switchingFactor L β ^ (n - 1) * ((pivotalDist ω b c).choose (n - 1) : ℝ) ≤
                (G * χ * lam ^ (-α)) ^ (n - 1))
    (_h_finite_deficit_path_pair_test_sum : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
    (_h_exact_positive_deficit_path_hierarchy : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (n : ℕ) (_inst : NeZero n),
        let Site := Fin 6 → ℤ
        let Space := EuclideanSpace ℝ (Fin 6)
        let μ := percolationMeasure L β
        let gx := flowG L β * chiReal L β
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let del (k : Space) (B U : Finset Site) :=
          (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
            (gx * B.card : ℝ)
        let rh (k : Space) (U : Finset Site) (u v : Site) := fun ω =>
          finLift (fun B => (B.card : ℂ) * (markResidual L β (θ (-k)) B - del k B U) *
            phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
        let Res (k : Space) (A : Fin n → Finset Site) :=
          let U := pathUnion A
          (gx : ℂ) * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
            (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
              (∫ ω, rh k U u v ω + rh (-k) U v u ω ∂μ)
        let F (A : Fin n → Finset Site) (U : Finset Site) (k : Space) :=
          phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
        let chordRates (A : Fin n → Finset Site) :=
          ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
        let Ch (k : Space) (A : Fin n → Finset Site) := F A (pathUnion A) k * (chordRates A : ℂ)
        let DD (k : Space) (A : Fin n → Finset Site) :=
          let U := pathUnion A
          ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
            finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
        let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
        let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
        let integH (f : (Fin n → Finset Site) → ℂ) :=
          Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
        let ζ := zetaReal L β
        let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
          pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
        let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
          let U := pathUnion A
          finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
            momentDeletionIncrement L β U B m v) (clusterOff U ω u)
        let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
          let U := pathUnion A
          finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
            ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
            (clusterOff U ω v)
        let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
          let U := pathUnion A
          gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
            attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
        let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
          let U := pathUnion A
          ∫ ω, ∑' Y : clustersOff U ω,
            let weight := match i with
              | none => (mergeRate L U Y).toReal
              | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
            weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
        let rmk (i : Fin n) (A : Fin n → Finset Site) :=
          gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
        let EA (i : Fin n) (A : Fin n → Finset Site) :=
          (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
            chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
        let EK (A : Fin n → Finset Site) :=
          endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
            chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
        (∀ k : Space, integH (Res k) ∧ integH (Ch k) ∧ integH (DD k) ∧
          HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
            ((2 * gx : ℝ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
              ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) k + phasedCycleSum L β (n + 2) 1 k +
              brH (Res k) - brH (Ch k) + brH (DD k)) (Ici 0) (β : ℝ)) ∧
        let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
        let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
        let integ (f : (Fin n → Finset Site) → ℝ) :=
          Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
        let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
        (∀ i : Fin n, Cthree i.succ.succ < ⊤ ∧ integ (EA i) ∧
          HasDerivWithinAt (fun b : ℝ => markedPathDeficit L b.toNNReal n i)
            (3 * gx * markedPathDeficit L β n i +
              ((i.val : ℝ) + 2) * markedPathDeficit L β (n + 1) i.succ +
              ((n : ℝ) - i.val + 1) * markedPathDeficit L β (n + 1) i.castSucc +
              (Cthree i.succ.succ).toReal + br (EA i)) (Ici 0) (β : ℝ)) ∧
        Cthree 1 < ⊤ ∧ integ EK ∧
        HasDerivWithinAt (fun b : ℝ => secondMomentPathDeficit L b.toNNReal n)
          (3 * gx * secondMomentPathDeficit L β n +
            ((n : ℝ) + 2) * secondMomentPathDeficit L β (n + 1) +
            2 * markedPathDeficit L β (n + 1) (Fin.last n) + (Cthree 1).toReal +
            gx * ζ * (1 + vRate L β / 3) * pathDeficit L β n + br EK) (Ici 0) (β : ℝ))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (A C : Finset (Fin 6 → ℤ)) (_hAC : Disjoint A C) (m : ℕ) (_hm : 1 ≤ m),
        let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ C) m x)
        let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
        let Lm := ℓ.toReal / normalizer
        let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
        (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
        ℓ < ⊤ ∧
        Summable (fun x => attachWeight L A x *
          ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
        ℓ.toReal = ∑' x, attachWeight L A x *
          ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
        0 ≤ ℓ.toReal ∧
        mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
        (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (h_phased_attachment_deletion_loss_bound : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (B U : Finset (Fin 6 → ℤ)) (_hBU : Disjoint B U) (_hB : B.Nonempty),
        let f (k : EuclideanSpace ℝ (Fin 6)) :=
          fun x => (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)
        let unit := flowG L β * chiReal L β * B.card
        let loss := fun k => (∑' x, f k x) / (unit : ℂ)
        let μ := percolationMeasure L β
        (∀ x y, twoPointOff L β (B ∪ U) x y ≤ twoPointOff L β B x y ∧
          twoPointOff L β B x y - twoPointOff L β (B ∪ U) x y =
            μ {ω | y ∈ clusterOff B ω x ∧ y ∉ clusterOff (B ∪ U) ω x}) ∧
        0 < unit ∧ (∀ k, Summable (f k) ∧ ‖loss k‖ ≤ contactLoss L β 1 B U ∧
          (unit : ℂ) * loss k = ∑' x, f k x) ∧
        loss 0 = (contactLoss L β 1 B U : ℂ))
    (n : ℕ) [NeZero n] (α : ℝ) (hα : 0 < α) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :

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
            2 * capFactor * pair (Htest k) := by
  clear _h_finite_deficit_path_pair_test_sum
  obtain ⟨L₀, hs⟩ := h_deficit_path_switching_weight_below_pivotal_cap α hα n
    inferInstance δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨1, one_pos, ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨max 1 L₀, ?_⟩
  intro L hL T hhS β hb hstart hend
  have hh := hhS.1
  obtain ⟨hL, hL₀⟩ := max_le_iff.mp hL
  obtain ⟨hl, _, hw⟩ := hs L hL₀ T hh β hb hstart hend
  have hsw : Auxiliary1304.Switch L β n α := hw
  have hg := (flowG_flowV_bounds hL hb).1
  have hgx : 0 < Auxiliary1304.gx L β := mul_pos hg (Auxiliary214.chiReal_pos' hb)
  have hz := Auxiliary214.zetaReal_pos' hb
  have hm : Auxiliary1304.Moments L β := by
    intro F B hd m
    have h := h_exterior_deletion_loss_nonneg L hL β hb F B hd m m.pos
    exact ⟨h.1, h.2.2.1⟩
  have hp : Auxiliary1304.PhaseBound L β := by
    intro B F hd hn k
    exact ((h_phased_attachment_deletion_loss_bound L hL β hb B F hd hn).2.2.1 k).2.1
  have hd : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine ⟨fun F B _ hn => Auxiliary1304.first (B := B) hgx hn, ?_, ?_, ?_⟩
  · have h := Auxiliary1304.normalize hb hg hl hsw ENNReal.one_ne_top hz
      (Auxiliary1304.scalar hL hb hgx hz hm)
    rw [one_mul] at h
    exact h
  · exact Auxiliary1304.normalize hb hg hl hsw hd hz (Auxiliary1304.marked hz
      (test := Auxiliary541.errH L β 0) (Auxiliary1304.fourier hb hgx hz hm hp 0))
  · intro k _
    have h := Auxiliary1304.normalize hb hg hl hsw hd zero_lt_one (Auxiliary1304.fourier hb hgx hz hm hp k)
    rw [mul_one] at h
    exact h

end Z6
