module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux2
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Foundations.FlowVariables

/-!
# Uniform deficit path errors via stopped volume moments

The positive tests at unit weight dominate all path estimates. The scalar clock comparison also
needs a normalized moment of order fixed before the stopping constants. We use the stopped bound
at exactly that order.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

-- The residuals are written out in the statement, so the hierarchy hypothesis is not needed to
-- identify them.
set_option linter.unusedVariables false in
theorem uniform_deficit_path_error_reduction_via_moments_of_inputs
    (h_path_error_majorants_after_truncation_choice : ∀ (n : ℕ) (_ : NeZero n) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
            EK / ENNReal.ofReal (unit * ζ) ≤ ENNReal.ofReal (C * lam ^ c))
    (h_exact_positive_deficit_path_hierarchy : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_ : NeZero n),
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
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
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
    (rankMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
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
        let Space := EuclideanSpace ℝ (Fin 6)
        let G := flowG L β
        let χ := chiReal L β
        let gx := G * χ
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let lam := flowLambda L β
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e =>
          ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let d (k : Space) (U : Finset Site) (u v : Site) :=
          ∑' z : Site, ∑' y : Site, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let q (m : ℕ+) (U : Finset Site) (u v : Site) := (offDeficit L β U 1 m u v : ℂ)
        let rH (k : Space) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B =>
            let del := (∑' x : Site, (attachWeight L B x : ℂ) *
              phasedDeletionIncrement L β B U x (-k)) / (gx * B.card : ℝ)
            (B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
              phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
        let r (p m : ℕ+) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B => (((B.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 B U *
            momentDeletionIncrement L β U B m v : ℝ) : ℂ)) (clusterOff U ω u)
        let r₂ (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B => ((ζ * B.card * contactResidual L β 2 B U *
            momentDeletionIncrement L β U B 1 v : ℝ) : ℂ)) (clusterOff U ω u)
        let change (take : ℂ → ℂ) (U : Finset Site) (f : Finset Site → ℂ)
            (rate : Set Site → ℝ) :=
          ∫ ω, ∑' Y : clustersOff U ω, (rate Y.val : ℂ) *
            finLift (fun B => take (f (U ∪ B) - f U)) Y ∂μ
        let normTerm : ℂ → ℂ := fun z => (‖z‖ : ℂ)
        let bound := C * lam ^ c
        0 < gx ∧ 0 < ζ ∧
        clockRhoH L β / (gx * cycleUnitU L β 2) +
          clockRhoM L β / (gx * cycleUnitU L β 2 * ζ) ≤ bound ∧
        ∀ (n : ℕ) [NeZero n], n ≤ rankMax →
          let internal (U : Finset Site) (ω : Bond → Bool) := fun e : Bond =>
            if ∀ x ∈ e.val, x ∈ U then ω e else false
          let kernel (i : Fin n) (k : Space) (take : ℂ → ℂ) (chord : Bool)
              (w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0)
              (ω : Bond → Bool) (A : Fin n → Finset Site) : ℂ × ℂ × ℂ :=
            let U := pathUnion A
            let a := (A i).card
            let W (Y : Set Site) := (mergeRate L U Y).toReal
            let Wmk (Y : Set Site) := (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal
            let cut := if chord then
                ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
              else 0
            let rule (u v : Site) : ℂ × ℂ × ℂ :=
              let first := (gx : ℂ) * (∫ η, take (rH k U u v η) + take (rH (-k) U v u η) ∂μ) +
                change take U (fun D => d k D u v) W - (cut : ℂ) * d k U u v
              let marked := (a : ℂ) * ((gx : ℂ) *
                (∫ η, take (r 1 1 U u v η) + take (r 1 1 U v u η) ∂μ) +
                change take U (fun D => q 1 D u v) W - (cut : ℂ) * q 1 U u v) +
                (gx * a : ℝ) * take ((contactResidual L β 1 (A i) (otherClustersUnion A i) : ℂ) * q 1 U u v) +
                change take U (fun D => q 1 D u v) Wmk
              let second := (gx : ℂ) * (∫ η, take (r 1 2 U u v η) + 2 * take (r 2 1 U v u η) +
                take (r₂ U v u η) ∂μ) + change take U (fun D => q 2 D u v) W -
                (cut : ℂ) * q 2 U u v
              (first, marked, second)
            ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0),
            ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
              (interaction L (u.val - b) * interaction L (v.val - c) * (w (internal U ω) U b c u v : ℝ)) •
                rule u v
          let terms (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) (ω : Bond → Bool) :=
            fun A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)} =>
              (pathWeight L A.val).toReal • kern ω A.val
          let integrand (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
            fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ • ∑' A, terms kern ω A
          let normalized (e : ℂ × ℂ × ℂ) :=
            let unit := gx * cycleUnitU L β (n + 1)
            ‖e.1‖ / unit + ‖e.2.1‖ / (unit * ζ) + ‖e.2.2‖ / (unit * ζ)
          let estimate (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
            (∀ᵐ ω ∂μ, Summable (terms kern ω)) ∧ Integrable (integrand kern) μ ∧
              normalized (∫ ω, integrand kern ω ∂μ) ≤ bound
          0 < cycleUnitU L β (n + 1) ∧
          ∀ (k : Space) (i : Fin n), ‖k‖ * corrLength L β ≤ 1 →
            estimate (kernel i k id true (fun _ _ _ _ _ _ => 1)) ∧
            estimate (kernel i k normTerm false (fun _ _ _ _ _ _ => 1)) ∧
            (n = 1 →
              ∀ w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0,
                (∀ F b c u v, Measurable fun ω => w ω F b c u v) →
                (∀ ω F b c u v, w ω F b c u v ≤ 1) →
                estimate (kernel i k id false w) ∧ estimate (kernel i k normTerm false w)) := by
  classical
  
  obtain ⟨c, hc, Q, htest⟩ := Auxiliary1100.uniform_projection rankMax Cb CopAbs δ c₀ K K' hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth (by
      intro n hn
      obtain ⟨e, he, hs⟩ := h_path_error_majorants_after_truncation_choice n hn Cb CopAbs
        δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
      refine ⟨e, he, fun M => ?_⟩
      obtain ⟨τ, hτ, ha⟩ := hs M
      refine ⟨τ, hτ, ?_⟩
      intro t hp hle K₁ o r m u R a rad th cut I W O P D A d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈
      obtain ⟨C, hC, N, hN⟩ := ha t hp hle K₁ o r m u R a rad th cut I W O P D A
        d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈
      exact ⟨C, hC, N, fun L hL T hE β hb hlo hhi =>
        (hN L hL T hE β hb hlo hhi).2.2 (fun _ _ _ _ => 1)
          (fun _ _ _ _ => le_rfl) (fun _ _ _ => measurable_const) (fun _ => rfl)⟩)
  refine ⟨c, hc, fun M => ?_⟩
  obtain ⟨g, hg, τ, hτ, ha⟩ := htest M
  obtain ⟨Z, hZ, Nz, hNz⟩ := h_stopped_normalized_volume_moments (Q + 2) δ M c₀ K K' hc₀ hc₀₁
  refine ⟨τ, hτ, ?_⟩
  intro t hp hle K₁ o r m u R a rad th cut I W O P D A d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈
  obtain ⟨C, hC, N, hN⟩ := ha t hp hle K₁ o r m u R a rad th cut I W O P D A
    d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈
  refine ⟨13 * C + 4 * (Z / g ^ 2), by positivity, max N Nz, ?_⟩
  intro L hL T hE β hb hlo hhi
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hL
  obtain ⟨hx, hz, hclock, hr⟩ := hN L h₁ T hE β hb hlo hhi
  have hzQ : Auxiliary1100.momentRatio L β Q ≤ Z :=
    (hNz L h₂ T hE.1 β hb hlo hhi _ (by omega : 1 ≤ Q + 2) le_rfl).2.1
  have hd := Auxiliary274.flowLambda_nonneg L β (chiReal_pos (by simpa using hb))
  have hfac : C ≤ 13 * C + 4 * (Z / g ^ 2) := by
    linarith [show 0 < Z / g ^ 2 by positivity]
  refine ⟨hx, hz, hclock.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd _)),
    hr _ (mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hd _))⟩
  gcongr

end Z6
