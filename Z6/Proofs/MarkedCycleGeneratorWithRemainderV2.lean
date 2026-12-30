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
import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments

/-!
# Marked cycle generator with remainder

The contraction tolerance `τe₀` is the minimum of the finitely many tolerances of the hypotheses
over the ranks `2 ≤ r ≤ R`; every exponent is the absolute `(1/250)/8/16`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
/-- Splitting the labelled three-mark list counts each allocation of its labels, including the two
allocations separating a doubled mark. The exact equations are subcritical identities. The error
estimates use the stopped history.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in the
continuation. The exponent is chosen before `M`, `τe₀` and the later constants, so it does not
depend on them. -/
theorem marked_cycle_generator_with_remainder_of_inputs_v2
    (h_marked_cycle_exact_merger_expansion :
      let C := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
        (cycleSum L β r a).toReal
      let remainderWeight := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ)
          (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) =>
        ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
          (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
          (cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ)))).toReal *
            (∏ j, ((A.val j).card : ℝ) ^ a j) *
            (flowG L β * chiReal L β *
              (∑ j,
                ((a j : ℝ) * contactResidual L β 1 (A.val j) (otherClustersUnion A.val j) +
                if a j = 2 then
                  zetaReal L β / (A.val j).card *
                    contactResidual L β 2 (A.val j) (otherClustersUnion A.val j)
                else 0)) -
              ∑ j : Fin r, ∑ l : Fin r, if j < l then (mergeRate L (A.val j) (A.val l)).toReal else 0)
      let E := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
        rootBracketReal L β (remainderWeight L β r a)
      let splitSum := fun (L : ℕ) (β : ℝ≥0) (r d : ℕ) (m : Fin d → Fin r) =>
        ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
          C L β (r + 1) (markVector (List.ofFn fun v =>
            if m v < j then (m v).castSucc
            else if j < m v then (m v).succ
            else if v ∈ S then j.succ else j.castSucc))
      let squaredVolume := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
        if ∃ j, a j = 2 then
          flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
            C L β r (fun j => if 0 < a j then 1 else 0)
        else 0
      let integrable := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
        Integrable (fun ω =>
          remainderWeight L β r a ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β)
      (      ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        ∀ (r : ℕ) [NeZero r], 2 ≤ r →
        (∀ i : Fin r, i ≠ 0 →
          let a := markVector [0, i]
          (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
          HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
            (2 * flowG L β * chiReal L β * C L β r a +
              ((i.val : ℝ) + 1) * C L β (r + 1) (markVector [0, i.succ]) +
              ((r : ℝ) - i.val + 1) * C L β (r + 1) (markVector [0, i.castSucc]) +
              E L β r a) (Ici 0) (β : ℝ)) ∧
        (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          let a := markVector (List.ofFn m)
          (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
          HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
            (3 * flowG L β * chiReal L β * C L β r a +
              splitSum L β r 3 m + squaredVolume L β r a + E L β r a) (Ici 0) (β : ℝ))))
    (h_cycle_generator_root_residual_bound : ∀ (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r) (m : ℕ) (hm : m = 1 ∨ m = 2) (Cb CopAbs : ℝ) (δ c₀ : ℝ)
      (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ = (1 / 250 : ℝ) / 8 ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let Z := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
          let ζ := zetaReal L β
          let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / aβ
          let twoContact := fun (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) =>
            (rootBracket L β fun ω A =>
              ∑' B : {B : clusters ω // (B : Set (Fin 6 → ℤ)) ≠ A},
                (A.encard : ℝ≥0∞) *
                ∑' v : (B : Set (Fin 6 → ℤ)),
                  ∑' x : A, ∑' y : (B : Set (Fin 6 → ℤ)),
                    ∑' x' : A, ∑' y' : (B : Set (Fin 6 → ℤ)),
                      ENNReal.ofReal (interaction L ((y : Fin 6 → ℤ) - x)) *
                      ENNReal.ofReal (interaction L ((y' : Fin 6 → ℤ) - x')) * F ω A B y y' v) /
              ENNReal.ofReal (G ^ 2 * χ ^ 3)
          let poly := fun (ω : Bond → Bool) (y y' v : Fin 6 → ℤ) =>
            (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / nχ) ^ (r - 2)
          ∀ (i : Fin r), i ≠ 0 →
          ∀ extra : Option (Fin r),
          let a := extra.elim (markVector [0, i]) (fun l => markVector [0, i, l])
          let Fsum := fun (f : (Fin r → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
            rootBracket L β fun ω K =>
              ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
                (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
                cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ))) *
                  (∏ l, ((A.val l).card : ℝ≥0∞) ^ a l) * f A.val
          let norm := cycleUnitU L β r * (if extra.isSome then ζ else 1)
          let bracket := fun (B H : Set (Fin 6 → ℤ)) =>
            finLift (fun A => finLift (fun C =>
              |attachRate L β m A - volumeBiasedReal L β (finLift (attachRate L β m))| +
                contactLoss L β m A C) H) B
          let mass := Fsum (fun A => ENNReal.ofReal
            (bracket (A 0) (otherClustersUnion A 0)))
          let bound := twoContact (fun ω A H y y' v =>
            ENNReal.ofReal (poly ω y y' v * bracket A H *
              (if extra.isSome then Z A + Z H else 1)))
          mass < ⊤ ∧ bound < ⊤ ∧
          mass.toReal / norm ≤ lam⁻¹ * bound.toReal ∧
          lam⁻¹ * bound.toReal ≤ C * lam ^ (κ₀ / 4))
    (h_cycle_generator_chord_bound : ∀ (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
      (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ κ₀ c : ℝ, 0 < κ₀ ∧ 0 < c ∧ κ₀ = (1 / 250 : ℝ) / 8 ∧ c = κ₀ / 16 ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let Z := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
          let ζ := zetaReal L β
          let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / aβ
          let twoContact := fun (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) =>
            (rootBracket L β fun ω A =>
              ∑' B : {B : clusters ω // (B : Set (Fin 6 → ℤ)) ≠ A},
                (A.encard : ℝ≥0∞) *
                ∑' v : (B : Set (Fin 6 → ℤ)),
                  ∑' x : A, ∑' y : (B : Set (Fin 6 → ℤ)),
                    ∑' x' : A, ∑' y' : (B : Set (Fin 6 → ℤ)),
                      ENNReal.ofReal (interaction L ((y : Fin 6 → ℤ) - x)) *
                      ENNReal.ofReal (interaction L ((y' : Fin 6 → ℤ) - x')) * F ω A B y y' v) /
              ENNReal.ofReal (G ^ 2 * χ ^ 3)
          let poly := fun (ω : Bond → Bool) (y y' v : Fin 6 → ℤ) =>
            (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / nχ) ^ (r - 2)
          ∀ (i : Fin r), i ≠ 0 →
          ∀ extra : Option (Fin r),
          let a := extra.elim (markVector [0, i]) (fun l => markVector [0, i, l])
          let Fsum := fun (f : (Fin r → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
            rootBracket L β fun ω K =>
              ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
                (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
                cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ))) *
                  (∏ l, ((A.val l).card : ℝ≥0∞) ^ a l) * f A.val
          let norm := cycleUnitU L β r * (if extra.isSome then ζ else 1)
          let Y := fun A H : Set (Fin 6 → ℤ) => mergeRate L A H / ENNReal.ofReal (G * χ)
          let pairY2 := (rootBracket L β fun ω A =>
            ∑' H : {H : clusters ω // (H : Set (Fin 6 → ℤ)) ≠ A},
            (A.encard : ℝ≥0∞) * ((H : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A H * Y A H ^ 2) / ENNReal.ofReal (G * χ ^ 2)
          let moment := twoContact (fun ω A H y y' v =>
            ENNReal.ofReal (poly ω y y' v * (if extra.isSome then Z A + Z H else 1)) * Y A H)
          let α := κ₀ / (16 * (r : ℝ))
          ∀ (j l : Fin r), j ≠ l →
            let chord := Fsum (fun A => mergeRate L (A j) (A l))
            pairY2 < ⊤ ∧ moment < ⊤ ∧ chord < ⊤ ∧
            chord.toReal / (G * χ * norm) ≤ C * lam⁻¹ * moment.toReal ∧
            lam⁻¹ * moment.toReal ≤ C * lam ^ (-(r : ℝ) * α - 1) * pairY2.toReal + C * lam ∧
            chord.toReal / (G * χ * norm) ≤ C * lam ^ c)
    (R : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    let C := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      (cycleSum L β r a).toReal
    let remainderWeight := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ)
        (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) =>
      ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
        (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
        (cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ)))).toReal *
          (∏ j, ((A.val j).card : ℝ) ^ a j) *
          (flowG L β * chiReal L β *
            (∑ j,
              ((a j : ℝ) * contactResidual L β 1 (A.val j) (otherClustersUnion A.val j) +
              if a j = 2 then
                zetaReal L β / (A.val j).card *
                  contactResidual L β 2 (A.val j) (otherClustersUnion A.val j)
              else 0)) -
            ∑ j : Fin r, ∑ l : Fin r, if j < l then (mergeRate L (A.val j) (A.val l)).toReal else 0)
    let E := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      rootBracketReal L β (remainderWeight L β r a)
    let splitSum := fun (L : ℕ) (β : ℝ≥0) (r d : ℕ) (m : Fin d → Fin r) =>
      ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        C L β (r + 1) (markVector (List.ofFn fun v =>
          if m v < j then (m v).castSucc
          else if j < m v then (m v).succ
          else if v ∈ S then j.succ else j.castSucc))
    let squaredVolume := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      if ∃ j, a j = 2 then
        flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
          C L β r (fun j => if 0 < a j then 1 else 0)
      else 0
    let integrable := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      Integrable (fun ω =>
        remainderWeight L β r a ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β)
    (      ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
      (∀ i : Fin r, i ≠ 0 →
        let a := markVector [0, i]
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (2 * flowG L β * chiReal L β * C L β r a +
            ((i.val : ℝ) + 1) * C L β (r + 1) (markVector [0, i.succ]) +
            ((r : ℝ) - i.val + 1) * C L β (r + 1) (markVector [0, i.castSucc]) +
            E L β r a) (Ici 0) (β : ℝ)) ∧
      (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        let a := markVector (List.ofFn m)
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (3 * flowG L β * chiReal L β * C L β r a +
            splitSum L β r 3 m + squaredVolume L β r a + E L β r a) (Ici 0) (β : ℝ))) ∧
    ∃ Cerror : ℝ, 0 < Cerror ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
        ∀ i : Fin r, i ≠ 0 →
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |E L β r (markVector [0, i])| / (flowG L β * chiReal L β * cycleUnitU L β r) +
            |E L β r (markVector (List.ofFn m))| /
              (flowG L β * chiReal L β * cycleUnitU L β r * zetaReal L β) ≤
            Cerror * flowLambda L β ^ (2 * c) := by
  classical
  let I := {r : ℕ // r ∈ Finset.Icc 2 R}
  let rankFintype : Fintype I := Finset.fintypeCoeSort (Finset.Icc 2 R)
  have hrange (q : I) : 2 ≤ q.val ∧ q.val ≤ R := Finset.mem_Icc.mp q.property
  let rankNeZero (q : I) : NeZero q.val := ⟨by have := (hrange q).1; omega⟩
  have hκ : (0 : ℝ) < (1 / 250 : ℝ) / 8 := by norm_num
  refine ⟨((1 / 250 : ℝ) / 8) / 32, by positivity, ?_⟩
  intro M
  have hroot := fun q : I => h_cycle_generator_root_residual_bound q.val (rankNeZero q)
    (hrange q).1
  have hroot1 := fun q : I => hroot q 1 (Or.inl rfl) Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  have hroot2 := fun q : I => hroot q 2 (Or.inr rfl) Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  have hchord := fun q : I => h_cycle_generator_chord_bound q.val (rankNeZero q) (hrange q).1
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  choose κ1 hκ1p hκ1 hM1 using hroot1
  choose κ2 hκ2p hκ2 hM2 using hroot2
  choose κ3 c3 hκ3p hc3p hκ3 hc3 hM3 using hchord
  choose τ1 hτ1 h1 using fun q : I => hM1 q M
  choose τ2 hτ2 h2 using fun q : I => hM2 q M
  choose τ3 hτ3 h3 using fun q : I => hM3 q M
  let S : ℝ := ∑ q : I, ((τ1 q)⁻¹ + (τ2 q)⁻¹ + (τ3 q)⁻¹)
  have hS : 0 ≤ S := Finset.sum_nonneg fun q _ => by
    have := hτ1 q; have := hτ2 q; have := hτ3 q; positivity
  have hτbd (q : I) {t : I → ℝ} (ht : ∀ q, 0 < t q) (hle : (t q)⁻¹ ≤ S) :
      (1 + S)⁻¹ ≤ t q := by
    calc (1 + S)⁻¹ ≤ ((t q)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (ht q)) (by linarith)
      _ = t q := inv_inv _
  have hsum (q : I) : (τ1 q)⁻¹ + (τ2 q)⁻¹ + (τ3 q)⁻¹ ≤ S :=
    Finset.single_le_sum (f := fun q : I => (τ1 q)⁻¹ + (τ2 q)⁻¹ + (τ3 q)⁻¹)
      (fun q _ => by have := hτ1 q; have := hτ2 q; have := hτ3 q; positivity)
      (Finset.mem_univ q)
  have hinv (q : I) : 0 ≤ (τ1 q)⁻¹ ∧ 0 ≤ (τ2 q)⁻¹ ∧ 0 ≤ (τ3 q)⁻¹ :=
    ⟨(inv_pos.mpr (hτ1 q)).le, (inv_pos.mpr (hτ2 q)).le, (inv_pos.mpr (hτ3 q)).le⟩
  refine ⟨(1 + S)⁻¹, inv_pos.mpr (by linarith), ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  have hle1 (q : I) : τe ≤ τ1 q :=
    hτle.trans (hτbd q hτ1 (by have := hsum q; have := hinv q; linarith))
  have hle2 (q : I) : τe ≤ τ2 q :=
    hτle.trans (hτbd q hτ2 (by have := hsum q; have := hinv q; linarith))
  have hle3 (q : I) : τe ≤ τ3 q :=
    hτle.trans (hτbd q hτ3 (by have := hsum q; have := hinv q; linarith))
  have d1 := fun q : I => h1 q τe hτe (hle1 q) Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  have d2 := fun q : I => h2 q τe hτe (hle2 q) Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  have d3 := fun q : I => h3 q τe hτe (hle3 q) Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  choose C1 hC1 N1 hN1 using d1
  choose C2 hC2 N2 hN2 using d2
  choose C3 hC3 N3 hN3 using d3
  dsimp only
  refine ⟨?_, ?_⟩
  · intro L hL β hβ r inst hr _
    exact h_marked_cycle_exact_merger_expansion L hL β hβ r hr
  · let e : ℝ := ((1 / 250 : ℝ) / 8) / 16
    let C : ℝ := 1 + ∑ q : I, (C1 q + C2 q + C3 q)
    let Lmin := max (max 1 ⌈c₀⁻¹⌉₊) (Finset.univ.sup fun q : I => max (N1 q) (max (N2 q) (N3 q)))
    let J := 3 + (R : ℝ) + (R : ℝ) * R
    have hC : 0 < C := by
      have hsum' : 0 ≤ ∑ q : I, (C1 q + C2 q + C3 q) :=
        Finset.sum_nonneg fun q _ => by have := hC1 q; have := hC2 q; have := hC3 q; positivity
      dsimp [C]
      linarith
    have hJ : 0 < J := by dsimp [J]; positivity
    refine ⟨2 * J * C, by positivity, Lmin, ?_⟩
    intro L hL T H β hb hs hT r inst hr hrR i hi m hm
    let q : I := ⟨r, Finset.mem_Icc.mpr ⟨hr, hrR⟩⟩
    have hL₁ : 1 ≤ L := by omega
    have hLc : ⌈c₀⁻¹⌉₊ ≤ L := by omega
    obtain ⟨hLam, hLam₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc H.1 hb hs hT
    have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
    have hχ := chiReal_pos hb'
    have hG := Auxiliary243.flowG_pos hL₁ hb
    have hg := mul_pos hG hχ
    have hζ := zero_lt_one.trans_le (one_le_zetaReal hb')
    have hU : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
    have hLN : ∀ n ∈ [N1 q, N2 q, N3 q], n ≤ L := by
      have hq : (max (N1 q) (max (N2 q) (N3 q))) ≤ Finset.univ.sup fun q : I =>
          max (N1 q) (max (N2 q) (N3 q)) := Finset.le_sup (f := fun q : I =>
          max (N1 q) (max (N2 q) (N3 q))) (Finset.mem_univ q)
      have hq' : (max (N1 q) (max (N2 q) (N3 q))) ≤ L := hq.trans (by omega)
      intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> omega
    have hN₁ : N1 q ≤ L := hLN _ (by simp)
    have hN₂ : N2 q ≤ L := hLN _ (by simp)
    have hN₃ : N3 q ≤ L := hLN _ (by simp)
    have hD1 : C1 q ≤ C := by
      have hle : C1 q + C2 q + C3 q ≤ ∑ u : I, (C1 u + C2 u + C3 u) :=
        Finset.single_le_sum (f := fun u : I => C1 u + C2 u + C3 u)
          (fun u _ => by have := hC1 u; have := hC2 u; have := hC3 u; positivity)
          (Finset.mem_univ q)
      have := hC2 q; have := hC3 q
      dsimp [C]; linarith
    have hD2 : C2 q ≤ C := by
      have hle : C1 q + C2 q + C3 q ≤ ∑ u : I, (C1 u + C2 u + C3 u) :=
        Finset.single_le_sum (f := fun u : I => C1 u + C2 u + C3 u)
          (fun u _ => by have := hC1 u; have := hC2 u; have := hC3 u; positivity)
          (Finset.mem_univ q)
      have := hC1 q; have := hC3 q
      dsimp [C]; linarith
    have hD3 : C3 q ≤ C := by
      have hle : C1 q + C2 q + C3 q ≤ ∑ u : I, (C1 u + C2 u + C3 u) :=
        Finset.single_le_sum (f := fun u : I => C1 u + C2 u + C3 u)
          (fun u _ => by have := hC1 u; have := hC2 u; have := hC3 u; positivity)
          (Finset.mem_univ q)
      have := hC1 q; have := hC2 q
      dsimp [C]; linarith
    let B := C * flowLambda L β ^ e
    have hB : 0 ≤ B := by positivity
    have hn (extra : Option (Fin r)) : 0 < Auxiliary155.seedNorm L β r extra := by
      unfold Auxiliary155.seedNorm
      split <;> positivity
    have power {d x : ℝ} (hd : d ≤ C) (hx : e ≤ x) :
        d * flowLambda L β ^ x ≤ B :=
      mul_le_mul hd (Real.rpow_le_rpow_of_exponent_ge hLam hLam₁ hx) (by positivity) hC.le
    have hκ1' : κ1 q = (1 / 250 : ℝ) / 8 := hκ1 q
    have hκ2' : κ2 q = (1 / 250 : ℝ) / 8 := hκ2 q
    have hκ3' : κ3 q = (1 / 250 : ℝ) / 8 := hκ3 q
    have hcontrol : Auxiliary155.SeedControl L β r B := by
      constructor
      · intro i hi extra m hm
        rcases hm with rfl | rfl
        · have h := hN1 q L hN₁ T H β hb hs hT i hi extra
          dsimp only at h
          simp only [finLift_coe] at h
          simp only [Auxiliary155.mass_eq_rootBracket, Auxiliary155.residualTerm, Auxiliary155.markedWeight,
            Auxiliary155.residualBound, Auxiliary155.seedMarks]
          exact Auxiliary155.mass_le_of_div_le h.1 (hn extra)
            (h.2.2.1.trans (h.2.2.2.trans (power hD1 (by rw [hκ1']; dsimp [e]; linarith))))
        · have h := hN2 q L hN₂ T H β hb hs hT i hi extra
          dsimp only at h
          simp only [finLift_coe] at h
          simp only [Auxiliary155.mass_eq_rootBracket, Auxiliary155.residualTerm, Auxiliary155.markedWeight,
            Auxiliary155.residualBound, Auxiliary155.seedMarks]
          exact Auxiliary155.mass_le_of_div_le h.1 (hn extra)
            (h.2.2.1.trans (h.2.2.2.trans (power hD2 (by rw [hκ2']; dsimp [e]; linarith))))
      · intro i hi extra j k hjk
        have h := hN3 q L hN₃ T H β hb hs hT i hi extra j k hjk
        dsimp only at h
        simp only [Auxiliary155.mass_eq_rootBracket, Auxiliary155.chordTerm, Auxiliary155.markedWeight, Auxiliary155.seedMarks]
        exact Auxiliary155.mass_le_of_div_le h.2.2.1 (mul_pos hg (hn extra))
          (h.2.2.2.2.2.trans (power hD3 (by dsimp [e]; rw [hc3 q, hκ3'])))
    have hexact := h_marked_cycle_exact_merger_expansion L hL₁ β hb r hr
    have ht := Auxiliary155.signed_remainder_bound hb hg hU hζ hB hcontrol.1 hcontrol.2
      [0, i] (Or.inl rfl) ⟨0, by simp, i, by simp, Ne.symm hi⟩
      (by simpa only [Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal] using (hexact.1 i hi).2.1)
    have hm' := Auxiliary155.signed_remainder_bound hb hg hU hζ hB hcontrol.1 hcontrol.2
      (List.ofFn m) (Or.inr List.length_ofFn) (Auxiliary155.spread_of_image m hm)
      (by simpa only [Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal] using (hexact.2 m hm).2.1)
    simp only [Auxiliary155.cycleRemainder, Auxiliary155.signedTerm, Auxiliary155.markedWeight_toReal,
      Auxiliary155.markScale, List.length_cons, List.length_nil, List.length_ofFn,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, ite_false, ite_true, mul_one,
      Nat.cast_ofNat] at ht hm'
    calc
      _ ≤ ((2 : ℝ) + r + (r : ℝ) * r) * B + (3 + r + (r : ℝ) * r) * B := add_le_add ht hm'
      _ ≤ J * B + J * B := by
        have hr' : (r : ℝ) ≤ R := by exact_mod_cast hrR
        have hJ₃ : 3 + (r : ℝ) + (r : ℝ) * r ≤ J := by
          dsimp [J]
          gcongr
        have hJ₂ : (2 : ℝ) + r + (r : ℝ) * r ≤ J := by linarith only [hJ₃]
        exact add_le_add (mul_le_mul_of_nonneg_right hJ₂ hB) (mul_le_mul_of_nonneg_right hJ₃ hB)
      _ = 2 * J * C * flowLambda L β ^ (2 * (((1 / 250 : ℝ) / 8) / 32)) := by
        rw [show 2 * (((1 / 250 : ℝ) / 8) / 32) = e by dsimp [e]; ring]
        dsimp [B]
        ring

end Z6
