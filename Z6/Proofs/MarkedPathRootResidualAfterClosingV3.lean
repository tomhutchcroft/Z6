module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import all Z6.Proofs.MarkedPathRootResidualAfterClosingAux
import Z6.Proofs.ContinuationOneLoopForcingsAtFixedTolerance

/-! # The marked path root residual after closing -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The marked cluster is retained. In the closing two-contact measure, F is the complementary chain
joined to the common cluster carrying the two exterior volume labels. The cutoff counts the
pivotal bonds between the contact ends in F. -/
theorem marked_path_root_residual_after_closing_of_inputs_v3
    (h_exterior_deficits_nonneg_and_domain_order :
      ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (U U' : Finset (Fin 6 → ℤ)) (_hUU' : U ⊆ U'),
      let μ := percolationMeasure L β
      (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
        let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
          ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
        offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
        0 ≤ offDeficit L β U' p q u v ∧
        offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
        offDeficit L β U p q u v ≤ common.toReal) ∧
      ∀ u z v y : Fin 6 → ℤ,
        0 ≤ vertexDeficit L β U' u z v y ∧
        vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
        vertexDeficit L β U u z v y ≤
          (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
            y ∈ clusterOff U ω u}).toReal)
    (h_switching_lemma :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let j : ℝ := entryJ L
      let aβ : ℝ := j / (Real.exp (β * j) - 1)
      (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
        ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β ∧
            ENNReal.ofReal (j ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (aβ ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
      (∀ x : Fin 6 → ℤ,
        ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
          (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
            ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
      ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
          chiReal L β = flowG L β * chiReal L β / aβ)
    (_h_finite_deficit_path_pair_test_sum :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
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
    (_h_exact_positive_deficit_path_hierarchy :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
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
    (h_exterior_deletion_loss_nonneg :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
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
    (n : ℕ) [NeZero n] (α : ℝ) (_hα : 0 < α) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let _μ := percolationMeasure L β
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
          then weight ω y * test A F else 0) ≤ capFactor * pair (fun A F => Y A F * test A F) := by
  classical
  -- The comparison is local to the two contact measures. It precedes the
  -- pair-test summation and does not require the differentiated hierarchy.
  refine ⟨1, one_pos, ?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨1, ?_⟩
  intro L hL T hS β hb hentry hstop
  have H := hS.1
  have hbR := Auxiliary764.beta_pos_of_stopped hL H hb hentry hstop
  have hb0 : 0 < β := NNReal.coe_pos.mp hbR
  have hG := Auxiliary49.flowG_pos_of_mean_one hb (Auxiliary154.attach_mean hL hb)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hs := Auxiliary710.clockScale_pos hL hb0 hb
  have hlam := flowLambda_pos hL hbR (by simpa using hb)
  have hd : Auxiliary1302.MomentBound L β := by
    intro U u v
    have h := (h_exterior_deficits_nonneg_and_domain_order L β hb U U
      (Finset.Subset.refl U)).1 1 1 u v
    exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩
  have hsum : Auxiliary1302.LossSummable L β := by
    intro A C
    have h := (h_exterior_deletion_loss_nonneg L hL β hb A (C \ A)
      Finset.disjoint_sdiff 1 le_rfl).2.2.1
    simpa only [Finset.union_sdiff_self_eq_union] using h
  have hsw : Auxiliary556.Switch L β := by
    intro R hR f hf
    exact ((h_switching_lemma L hL β hb0 hb).1 R hR f hf).2
  constructor
  · cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ d =>
      intro i
      exact Auxiliary1302.marked_le hL hb0 hb hG hχ hζ hsw hd hsum d i
  · exact Auxiliary1302.cutoff hG hχ hs hlam n α

end Z6
