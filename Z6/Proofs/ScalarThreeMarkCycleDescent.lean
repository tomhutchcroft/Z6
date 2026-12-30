module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ScalarThreeMarkCycleDescentAux

/-!
# Scalar three-mark cycle descent

The comparison starts at entry, where H5 already gives the initial power bound.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
open Auxiliary411

private theorem aux36_minPos {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) :
    0 < Finset.univ.inf' Finset.univ_nonempty f ∧
      ∀ i, Finset.univ.inf' Finset.univ_nonempty f ≤ f i :=
  ⟨(Finset.lt_inf'_iff _).mpr fun i _ => hf i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩

/-- cyc:fixed-rank -/
theorem scalar_three_mark_cycle_descent_of_inputs
    (h_marked_cycle_generator_with_remainder :
      ∀ (R : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
              Cerror * flowLambda L β ^ (2 * c))
    (h_scalar_two_mark_cycle_descent :
      ∀ (R : ℕ) (_ : NeZero R) (_ : 2700 ≤ R) (_ : Even R) (r : ℕ) (_ : NeZero r) (_ : 2 ≤ r) (_ : r ≤ R)
      (ν P : ℝ) (_ : 0 < ν) (_ : 0 < P) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8)
      (_ : 0 < c₀) (_ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
          F20b.EarlyCycleSystem R ν ce 1 Ce L βe) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector [0, i])
          let e₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            timeDeriv L (fun b' => c₂ b' r i) b + ((r : ℝ) - 1) * c₂ b r i -
              (((i.val : ℝ) + 1) * c₂ b (r + 1) i.succ +
                ((r : ℝ) - i.val + 1) * c₂ b (r + 1) i.castSucc)
          let s := entryS0 L / 2
          let t := flowTime L β
          let h := t - s
          ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1) ∧
          (∀ i : Fin r, i ≠ 0 → |c₂ β r i - cycleConst r| ≤ C * lam ^ (c ce)) ∧
          (∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = s →
            Real.exp (-h / 2) * flowLambda L βs ^ (-ν) ≤ C * lam ^ P) ∧
          ∀ b : ℝ → ℝ≥0,
            (∀ u ∈ Icc s t, (b u : ℝ≥0∞) < criticalIntensity L ∧ flowTime L (b u) = u) →
          ∀ i : (l : ↥(Finset.Ico r R)) → Fin l.val,
            (∀ l, (i l).val ≠ 0) →
          let μ := Measure.pi (fun l : ↥(Finset.Ico r R) => ProbabilityTheory.expMeasure ((l.val : ℝ) - 1))
          let τ := fun (z : ↥(Finset.Ico r R) → ℝ) (l : ℕ) =>
            ∑ j : ↥(Finset.Ico r R), if j.val < l then z j else 0
          let Q := fun l => ∏ j ∈ Finset.Ico r l, ((j : ℝ) + 2) / ((j : ℝ) - 1)
          let source := fun (z : ↥(Finset.Ico r R) → ℝ) =>
            ∑ l : ↥(Finset.Ico r R),
              letI : NeZero l.val := ⟨by have := (Finset.mem_Ico.mp l.property).1; omega⟩
              if τ z l ≤ h then Q l *
                ∫ u in τ z l..min h (τ z (l + 1)), |e₂ (b (t - u)) l (i l)|
              else 0
          let initial := fun (z : ↥(Finset.Ico r R) → ℝ) =>
            ∑ l : ↥(Finset.Ico r R),
              letI : NeZero l.val := ⟨by have := (Finset.mem_Ico.mp l.property).1; omega⟩
              if τ z l ≤ h ∧ h < τ z (l + 1) then Q l * |c₂ (b s) l (i l) - cycleConst l| else 0
          Integrable source μ ∧ Integrable initial μ ∧
          (∫ z, source z ∂μ) ≤ C * lam ^ (c ce) ∧
          (∫ z, initial z ∂μ) ≤ C * Real.exp (-h / 2) * flowLambda L (b s) ^ (-ν))
    (h_scalar_cycle_top_rank_values :
      ∀ (R : ℕ) (_ : NeZero R) (_ : 2700 ≤ R) (_ : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
      (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c : ℝ, 0 < c ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector [0, i])
          let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
          let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
            if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
          (∀ i : Fin R, i ≠ 0 → |c₂ β R i - cycleConst R| ≤ C * lam ^ c) ∧
          (∀ m : Fin 3 → Fin R, 2 ≤ (Finset.univ.image m).card →
            |c₃ β R m - target R m| ≤ C * lam ^ c) ∧
          |c₂ β R 0 - (cycleConst (R - 1) + 2 * cycleConst R)| ≤ C * lam ^ c)
    (h_scalar_cycle_hierarchy_on_entry_history :
      ∀ (R : ℕ) (_ : NeZero R) (_ : 2700 ≤ R) (_ : Even R) (ν : ℝ) (_ : 0 < ν) (Cb CopAbs : ℝ)
      (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
          F20b.EarlyCycleSystem R ν ce 1 Ce L βe) → entryS0 L ≤ T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β < entryS0 L →
          let lam := flowLambda L β
          let θ := fun r : ℕ =>
            (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
          let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector [0, i])
          let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
          let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
            if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
          let e₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            timeDeriv L (fun b' => c₂ b' r i) b + ((r : ℝ) - 1) * c₂ b r i -
              (((i.val : ℝ) + 1) * c₂ b (r + 1) i.succ +
                ((r : ℝ) - i.val + 1) * c₂ b (r + 1) i.castSucc)
          let e₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
            let a := markVector (List.ofFn m)
            let source := if Function.Injective m then 0 else
              normalizedCycleSum L b.toNNReal r (fun j => if 0 < a j then 1 else 0)
            let split := ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
              c₃ b (r + 1) (fun v => if m v < j then (m v).castSucc
                else if j < m v then (m v).succ
                else if v ∈ S then j.succ else j.castSucc)
            timeDeriv L (fun b' => c₃ b' r m) b + (r : ℝ) * c₃ b r m - (split + source)
          (∀ i : Fin R, i ≠ 0 → |c₂ β R i - cycleConst R| ≤ C * lam ^ (c ce)) ∧
          (∀ m : Fin 3 → Fin R, 2 ≤ (Finset.univ.image m).card →
            |c₃ β R m - target R m| ≤ C * lam ^ (c ce)) ∧
          |c₂ β R 0 - (cycleConst (R - 1) + 2 * cycleConst R)| ≤ C * lam ^ (c ce) ∧
          ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
            |θ r| ≤ C * lam ∧
            ∀ i : Fin r, i ≠ 0 →
            ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
              DifferentiableAt ℝ (fun b => c₂ b r i) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => c₃ b r m) (β : ℝ) ∧
              |e₂ β r i| + |e₃ β r m| ≤ C * lam ^ (c ce) ∧
              c₂ β r i + c₃ β r m ≤ C * lam ^ (-ν))
    (h_finite_positive_rank_hierarchy :
      ∀ (n₀ N : ℕ) (d : ℕ → ℕ) (a b : ℝ)
      (p : (l : ℕ) → Fin (d l) → Fin (d (l + 1)) → ℝ)
      (f S : (l : ℕ) → Fin (d l) → ℝ → ℝ)
      (s t : ℝ) (_ : s ≤ t)
      (_ : ∀ l ∈ Finset.Icc n₀ N, 0 < (l : ℝ) + a ∧ 0 < (l : ℝ) + b)
      (_ : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l),
        (∀ j, 0 ≤ p l i j) ∧ ∑ j, p l i j = 1)
      (_ : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), ContinuousOn (f l i) (Icc s t))
      (_ : ∀ i : Fin (d N), IntegrableOn (f N i) (Icc s t))
      (_ : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), IntervalIntegrable (S l i) volume s t)
      (_ : ∀ l ∈ Finset.Ico n₀ N, ∀ (i : Fin (d l)) (u : ℝ), u ∈ Ioo s t →
        HasDerivAt (f l i)
          (((l : ℝ) + b) * (∑ j, p l i j * f (l + 1) j u) +
            S l i u - ((l : ℝ) + a) * f l i u) u)
      (n : ℕ) (hn : n ∈ Finset.Icc n₀ N) (i : Fin (d n)),
      let Q := fun l r : ℕ =>
        ∏ v ∈ Finset.Ico l r, ((v : ℝ) + b) / ((v : ℝ) + a)
      let w := fun l : ℕ => (Q n₀ l)⁻¹
      let x := fun (l : ℕ) (j : Fin (d l)) (u : ℝ) => f l j u / w l
      let μ := Measure.pi (fun l : ↥(Finset.Ico n N) => ProbabilityTheory.expMeasure ((l : ℝ) + a))
      let τ := fun (z : ↥(Finset.Ico n N) → ℝ) (r : ℕ) =>
        ∑ l : ↥(Finset.Ico n N), if l.val < r then z l else 0
      let h := t - s
      let weight := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r)) =>
        if j ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hn).2⟩⟩ = i then
          ∏ l : ↥(Finset.Ico n N),
            p l (j ⟨l, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Ico.mp l.property).1, (Finset.mem_Ico.mp l.property).2.le⟩⟩)
              (j ⟨l + 1, Finset.mem_Icc.mpr
                ⟨(Finset.mem_Ico.mp l.property).1.trans (Nat.le_succ l), (Finset.mem_Ico.mp l.property).2⟩⟩)
        else 0
      let boundary := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
          (z : ↥(Finset.Ico n N) → ℝ) =>
        if τ z N ≤ h then
          x N (j ⟨N, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).2, le_rfl⟩⟩) (t - τ z N)
        else 0
      let initial := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
          (z : ↥(Finset.Ico n N) → ℝ) =>
        ∑ l : ↥(Finset.Icc n N),
          if l.val < N ∧ τ z l ≤ h ∧ h < τ z (l + 1) then x l (j l) s else 0
      let source := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
          (z : ↥(Finset.Ico n N) → ℝ) =>
        ∑ l : ↥(Finset.Icc n N),
          if l.val < N ∧ τ z l ≤ h then
            ∫ u in τ z l..min (τ z (l + 1)) h, S l (j l) (t - u) / w l
          else 0
      w n₀ = 1 ∧
      (∀ l ∈ Finset.Icc n₀ N, 0 < w l) ∧
      (∀ l ∈ Finset.Ico n₀ N, w (l + 1) = w l * ((l : ℝ) + a) / ((l : ℝ) + b)) ∧
      (∀ r ∈ Finset.Icc n N, w n / w r = Q n r) ∧
      (∀ j, Integrable (boundary j) μ ∧ Integrable (initial j) μ ∧ Integrable (source j) μ) ∧
      x n i t =
        (∑ j, weight j * ∫ z, boundary j z ∂μ) +
        (∑ j, weight j * ∫ z, initial j z ∂μ) +
        (∑ j, weight j * ∫ z, source j z ∂μ) ∧
      (∀ (B I : ℝ) (D : ℕ → ℝ), 0 ≤ B → 0 ≤ I →
        (∀ l ∈ Finset.Ico n N, 0 ≤ D l) →
        (∀ j u, u ∈ Icc s t → |f N j u| ≤ B) →
        (∀ l ∈ Finset.Ico n N, ∀ j, |f l j s| ≤ I * w l) →
        (∀ l ∈ Finset.Ico n N, ∀ j, ∀ᵐ u ∂(volume.restrict (Icc s t)), |S l j u| ≤ D l) →
        |f n i t| ≤ Q n N * B + w n * I +
          ∑ l ∈ Finset.Ico n N, Q n l * D l / ((l : ℝ) + a)) ∧
      ∀ q : ℝ, 0 < q → q < (n : ℝ) + a →
        Integrable (fun z => Real.exp (q * τ z N)) μ ∧
        (∫ z, Real.exp (q * τ z N) ∂μ) =
          ∏ l ∈ Finset.Ico n N, ((l : ℝ) + a) / ((l : ℝ) + a - q))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (_ : 0 ≤ W) (_ : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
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
    (h_fixed_rank_crude_cycle_bound :
      ∀ (r : ℕ) (_ : NeZero r) (_ : 2 ≤ r) (ν : ℝ) (_ : 0 < ν)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
            (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
            cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
            normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
              C * flowLambda L β ^ (-ν))
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (hReven : Even R) (r : ℕ) [NeZero r] (hr : 2 ≤ r) (hrR : r ≤ R)
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        let e₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          let a := markVector (List.ofFn m)
          let source := if Function.Injective m then 0 else
            normalizedCycleSum L b.toNNReal r (fun j => if 0 < a j then 1 else 0)
          let split := ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
            c₃ b (r + 1) (fun v => if m v < j then (m v).castSucc
              else if j < m v then (m v).succ
              else if v ∈ S then j.succ else j.castSucc)
          timeDeriv L (fun b' => c₃ b' r m) b + (r : ℝ) * c₃ b r m - (split + source)
        (r : ℝ) * cycleConst (r + 1) = ((r : ℝ) + 3) * cycleConst (r + 2) ∧
        (r : ℝ) * threeMarkConstDoubled r =
          ((r : ℝ) + 2) * threeMarkConstDoubled (r + 1) + 2 * cycleConst (r + 2) + cycleConst r ∧
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          DifferentiableAt ℝ (fun b => c₃ b r m) (β : ℝ) ∧
          |e₃ β r m| ≤ C * lam ^ (c ce) ∧
          |c₃ β r m - target r m| ≤ C * lam ^ (c ce) := by
  -- The scalar barrier replaces the path representation. H5 at entry and the
  -- provisional derivative bounds suffice without extending the time interval.
  have _ := h_finite_positive_rank_hierarchy
  have _ := h_stopped_scale_window
  have _ := h_scalar_cycle_hierarchy_on_entry_history
  let I := ↥(Finset.Icc 2 R)
  have range (k : I) : 2 ≤ k.val ∧ k.val ≤ R := Finset.mem_Icc.mp k.property
  have : Nonempty I := ⟨⟨r, Finset.mem_Icc.mpr ⟨hr,hrR⟩⟩⟩
  have nz (k : I) : NeZero k.val := ⟨by have := (range k).1; omega⟩
  obtain ⟨g,hg,gen⟩ := h_marked_cycle_generator_with_remainder R
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t,ht,top⟩ := h_scalar_cycle_top_rank_values R inferInstance hR hReven
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  choose e he two using fun k : I => h_scalar_two_mark_cycle_descent R inferInstance hR hReven
    k.val (nz k) (range k).1 (range k).2 (1/2) 1 (by norm_num) zero_lt_one
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  let q := fun ce => Finset.univ.inf' Finset.univ_nonempty (fun k => e k ce)
  let c := fun ce => min (1/11) (min ce (min t (min (2*g) (q ce))))
  have hc (ce : ℝ) (hce : 0 < ce) : 0 < c ce := by
    have hq : 0 < q ce := (aux36_minPos _ (fun k => he k ce hce)).1
    unfold c
    positivity
  refine ⟨c,hc,?_⟩
  intro M
  obtain ⟨u,hu,gen⟩ := gen M
  obtain ⟨v,hv,top⟩ := top M
  choose w hw two using fun k => two k M
  obtain ⟨hw0,hwle⟩ := aux36_minPos w hw
  refine ⟨min u (min v (Finset.univ.inf' Finset.univ_nonempty w)), by positivity, ?_⟩
  intro τ hτ hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst horder ce Ce hce hCe
  simp only [le_min_iff] at hτle
  have G := gen τ hτ hτle.1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨A,hA,Ng,rem⟩ := G.2
  obtain ⟨Ct,hCt,Nt,top⟩ := top τ hτ hτle.2.1
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst horder
  choose Ck _ Nk two using fun k => two k τ hτ (hτle.2.2.trans (hwle k))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst horder ce Ce hce hCe
  choose Bk hBk Nb crude using fun k => h_fixed_rank_crude_cycle_bound
    k.val (nz k) (range k).1 (1/2) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨C₂,hC₂⟩ := Finite.exists_le Ck
  obtain ⟨B,hB⟩ := Finite.exists_le Bk
  obtain ⟨N,hN⟩ := Finite.exists_le (fun k => max (Nk k) (Nb k))
  have hB0 : 0 < B := (hBk (Classical.arbitrary I)).trans_le (hB _)
  let D := max Ct (max C₂ (max (Ce * (c₀⁻¹) ^ ce) (A + cost R * B + cost R * B)))
  have hDt : Ct ≤ D := le_max_left _ _
  have hD₂ : C₂ ≤ D := le_max_of_le_right (le_max_left _ _)
  have hDi : Ce * (c₀⁻¹) ^ ce ≤ D :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hDg : A + cost R * B + cost R * B ≤ D :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hD := hCt.trans_le hDt
  refine ⟨gain R r * D, mul_pos (zero_lt_one.trans_le (gain_ge R r)) hD,
    max 1 (max ⌈c₀⁻¹⌉₊ (max Ng (max Nt N))), ?_⟩
  intro L hL T H E β hβ hs hT
  simp only [max_le_iff] at hL
  obtain ⟨hL,hLc,hLg,hLt,hLN⟩ := hL
  have hp : c ce ≤ 1/11 ∧ c ce ≤ ce ∧ c ce ≤ t ∧ c ce ≤ 2*g ∧ c ce ≤ q ce := by
    simpa only [c,le_min_iff] using (show c ce ≤ c ce from le_rfl)
  have reg (b) (hb : Post L T b) := regular hL hLc H.1 hb.1 hb.2.1 hb.2.2
  have data : Data L R T (c ce) D := by
    refine ⟨hL,hD,hc ce hce,hp.1,reg,?_,?_,?_,?_⟩
    · intro b hb m hm
      exact ((top L hLt T H b hb.1 hb.2.1 hb.2.2).2.1 m hm).trans
        ((reg b hb).weaken hD.le hDt hp.2.2.1)
    · intro b hb hbe
      have he := E b hb.1 (by rw [hbe]; linarith [Auxiliary269.one_le_entryS0 hL]) hbe.le
      exact initial hL H.1 hc₀ hce hCe hp.2.1 hDi hb (reg b hb) hbe he
    · intro b hb l _ hl hlR i hi
      let k : I := ⟨l,Finset.mem_Icc.mpr ⟨hl,hlR⟩⟩
      have hlk := (max_le_iff.mp ((hN k).trans hLN)).1
      have h := (two k L hlk T H E b hb.1 hb.2.1 hb.2.2).2.1 i hi
      have hq : q ce ≤ e k ce := Finset.inf'_le _ (Finset.mem_univ k)
      refine le_trans ?_ ((reg b hb).weaken hD.le ((hC₂ k).trans hD₂) (hp.2.2.2.2.trans hq))
      simpa only [Real.toNNReal_coe] using h
    intro b hb l _ hl hlR m hm
    let k : I := ⟨l,Finset.mem_Icc.mpr ⟨hl,hlR⟩⟩
    have hlk := (max_le_iff.mp ((hN k).trans hLN)).2
    have h := reg b hb
    have hd := ((G.1 L hL b hb.1 l hl hlR).2 m hm).2.2
    let i : Fin l := ⟨1,hl⟩
    have hi : i ≠ 0 := by simp [i,Fin.ext_iff]
    have he := rem L hLg T H b hb.1 hb.2.1 hb.2.2 l hl hlR i hi m hm
    have hc' := crude k L hlk T H.1 b hb.1 hb.2.1 hb.2.2
    have hg' := h.g
    have hχ := chiReal_pos h.sub
    have hd' := h.lam
    have hu' : 0 < cycleUnitU L b l := by unfold cycleUnitU; positivity
    have he' := (le_add_of_nonneg_left (div_nonneg (abs_nonneg _)
      (mul_nonneg (mul_nonneg hg'.le hχ.le) hu'.le))).trans he
    have he'' := he'.trans (h.weaken hA.le le_rfl hp.2.2.2.1)
    have hp' : c ce ≤ 1/2 := hp.1.trans (by norm_num)
    have hcr (j : Fin l) (a : Fin l → ℕ) hj ha hk := (hc' j a hj ha hk).2.2.trans
      (mul_le_mul_of_nonneg_right (hB k) (Real.rpow_nonneg hd'.le _))
    obtain ⟨hf,herr⟩ := equation hl hlR m hm h hB0 hp' _ hd he'' hcr
    exact ⟨hf,herr.trans (h.weaken hD.le hDg le_rfl)⟩
  exact ⟨(recurrence hr).1, (recurrence hr).2, data.finish hr hrR β ⟨hβ,hs,hT⟩⟩

end Z6
