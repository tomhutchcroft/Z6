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
import Z6.Proofs.ScalarTwoMarkCycleDescentAux

/-!
# Descent of the normalized two-mark cycles

The entry hierarchy covers the half-entry interval. The normalized hierarchy and top-rank values
cover the post-entry interval. The stopped scale window supplies their common exponential bound.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary410

set_option linter.unusedVariables false in
theorem scalar_two_mark_cycle_descent_of_inputs
    (h_scalar_two_mark_cycle_normalized_hierarchy :
      ∀ (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
      (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c : ℝ, 0 < c ∧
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
          let θ := fun r : ℕ =>
            (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
          let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector [0, i])
          let e₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            timeDeriv L (fun b' => c₂ b' r i) b + ((r : ℝ) - 1) * c₂ b r i -
              (((i.val : ℝ) + 1) * c₂ b (r + 1) i.succ +
                ((r : ℝ) - i.val + 1) * c₂ b (r + 1) i.castSucc)
          |θ r| ≤ C * lam ∧
          (∀ i : Fin r, i ≠ 0 →
            DifferentiableAt ℝ (fun b => c₂ b r i) (β : ℝ) ∧ |e₂ β r i| ≤ C * lam ^ c) ∧
          ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1))
    (h_scalar_cycle_top_rank_values :
      ∀ (R : ℕ) (_ : NeZero R) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      ∀ (R : ℕ) (_ : NeZero R) (hR : 2700 ≤ R) (hReven : Even R) (ν : ℝ) (hν : 0 < ν) (Cb CopAbs : ℝ)
      (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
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
      (s t : ℝ) (hst : s ≤ t)
      (hpos : ∀ l ∈ Finset.Icc n₀ N, 0 < (l : ℝ) + a ∧ 0 < (l : ℝ) + b)
      (hp : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l),
        (∀ j, 0 ≤ p l i j) ∧ ∑ j, p l i j = 1)
      (hf : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), ContinuousOn (f l i) (Icc s t))
      (htop : ∀ i : Fin (d N), IntegrableOn (f N i) (Icc s t))
      (hS : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), IntervalIntegrable (S l i) volume s t)
      (hode : ∀ l ∈ Finset.Ico n₀ N, ∀ (i : Fin (d l)) (u : ℝ), u ∈ Ioo s t →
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
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (h_fixed_rank_crude_cycle_bound :
      ∀ (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
            (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
            cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
            normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
              C * flowLambda L β ^ (-ν))
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (hReven : Even R) (r : ℕ) [NeZero r] (hr : 2 ≤ r) (hrR : r ≤ R)
    (ν P : ℝ) (hν : 0 < ν) (hP : 0 < P) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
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
        (∫ z, initial z ∂μ) ≤ C * Real.exp (-h / 2) * flowLambda L (b s) ^ (-ν) := by
  
  clear h_finite_positive_rank_hierarchy h_fixed_rank_crude_cycle_bound
  let I := ↥(Finset.Icc 2 R)
  have hI (k : I) : 2 ≤ k.val ∧ k.val ≤ R := Finset.mem_Icc.mp k.property
  have : Nonempty I := ⟨⟨r, Finset.mem_Icc.mpr ⟨hr,hrR⟩⟩⟩
  have hn (k : I) : NeZero k.val := ⟨by have := (hI k).1; omega⟩
  choose e he0 he using fun k : I => h_scalar_two_mark_cycle_normalized_hierarchy
    k.val (hn k) (hI k).1 Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨et, het0, het⟩ := h_scalar_cycle_top_rank_values R inferInstance hR hReven
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨ea, hea0, hea⟩ := h_scalar_cycle_hierarchy_on_entry_history R inferInstance hR hReven
    ν hν Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨em,hem,hem'⟩ := minPos he0
  let c := fun ce => min 1 (min P (min et (min em (ea ce))))
  have hc (ce : ℝ) (hce : 0 < ce) : 0 < c ce := by
    have := hea0 ce hce
    unfold c
    positivity
  refine ⟨c,hc,?_⟩
  intro M
  choose τ hτ0 hτ using fun k => he k M
  obtain ⟨τm,hτm,hτm'⟩ := minPos hτ0
  obtain ⟨τt,hτt,hτt'⟩ := het M
  obtain ⟨τa,hτa,hτa'⟩ := hea M
  refine ⟨min τm (min τt τa), by positivity, ?_⟩
  intro u hu hu'
  rw [le_min_iff, le_min_iff] at hu'
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hProfileOrder ce Ce hce hCe
  choose Ck _ N hk using fun k => hτ k u hu (hu'.1.trans (hτm' k))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Ct,_,Nt,ht⟩ := hτt' u hu hu'.2.1
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hProfileOrder
  obtain ⟨Ca,hCa,Na,ha⟩ := hτa' u hu hu'.2.2
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst ce Ce hce hCe
  obtain ⟨_,_,_,_,_,_,_,_,Nw,hw⟩ := h_stopped_scale_window (window P ν) 1
    (by unfold window; positivity) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cm,hCm⟩ := Finite.exists_le Ck
  obtain ⟨Nm,hNm⟩ := Finite.exists_le N
  let D := max Ca (max Ct Cm)
  have hDa : Ca ≤ D := le_max_left _ _
  have hDt : Ct ≤ D := le_max_of_le_right (le_max_left _ _)
  have hDk (k) : Ck k ≤ D := le_max_of_le_right (le_max_of_le_right (hCm k))
  have hD := hCa.trans_le hDa
  have hF : 0 < loss c₀ ν := by unfold loss; positivity
  refine ⟨finalC r R D (loss c₀ ν), hF.trans_le (le_max_left _ _),
    max 1 (max ⌈c₀⁻¹⌉₊ (max Nt (max Na (max Nw Nm)))), ?_⟩
  intro L hL T H E β hβ hs hT
  simp only [max_le_iff] at hL
  obtain ⟨hL,hLc,hLt,hLa,hLw,hLm⟩ := hL
  have hp := hc ce hce
  have hp' : c ce ≤ 1 ∧ c ce ≤ P ∧ c ce ≤ et ∧ c ce ≤ em ∧ c ce ≤ ea ce := by
    simpa only [c, le_min_iff] using (show c ce ≤ c ce from le_rfl)
  have post (k) := hk k L ((hNm k).trans hLm) T H
  have early := ha L hLa T H E (hs.trans hT)
  have win := (hw L hLw T H.1).2.1 β hβ hs hT
  refine finish hr hrR hL hLc H.1 hc₀ hν hP hp hp'.1 hp'.2.1 hD hβ hs hT ?_ ?_ ?_ ?_ ?_
  · obtain ⟨x,_,hx,he⟩ := win.2.2.2.2
    rw [he] at hx
    exact le_sub_comm.mp hx
  · exact fun x hx hw' => (win.2.2.2.1 x hx hw').1
  · intro l hl hlR
    let k : I := ⟨l, Finset.mem_Icc.mpr ⟨hl,hlR⟩⟩
    exact (post k β hβ hs hT).2.2
  · intro x hx hxt
    have hxT := hxt.2.trans hT
    obtain ⟨hd,hd1⟩ := scale hL hLc H.1 hx hxt.1 hxT
    rcases lt_or_ge (flowTime L x) (entryS0 L) with h|h
    · have a := early x hx hxt.1 h
      have le := weaken hd hd1 hD.le hDa hp'.2.2.2.2
      refine ⟨fun i hi => (a.1 i hi).trans le, ?_⟩
      intro l _ hl hlR i hi
      obtain ⟨m,hm⟩ := marks i hi
      obtain ⟨hf,_,he',_⟩ := (a.2.2.2 l hl hlR).2 i hi m hm
      exact ⟨hf,(le_add_of_nonneg_right (abs_nonneg _)).trans (he'.trans le)⟩
    · have top := (ht L hLt T H x hx h hxT).1
      refine ⟨fun i hi => (top i hi).trans (weaken hd hd1 hD.le hDt hp'.2.2.1), ?_⟩
      intro l _ hl hlR i hi
      let k : I := ⟨l, Finset.mem_Icc.mpr ⟨hl,hlR⟩⟩
      obtain ⟨hf,he'⟩ := (post k x hx h hxT).2.1 i hi
      exact ⟨hf, he'.trans (weaken hd hd1 hD.le (hDk k) (hp'.2.2.2.1.trans (hem' k)))⟩
  · intro x hx he' l _ hl hlR i hi
    have hlt : flowTime L x < entryS0 L := by rw [he']; linarith [Auxiliary269.one_le_entryS0 hL]
    obtain ⟨hd,hd1⟩ := scale hL hLc H.1 hx he'.ge (hlt.le.trans (hs.trans hT))
    obtain ⟨m,hm⟩ := marks i hi
    have ha' := ((early x hx he'.ge hlt).2.2.2 l hl hlR).2 i hi m hm
    exact initial_bound hl hx hd hd1 hν (m := m) (ha'.2.2.2.trans
      (mul_le_mul_of_nonneg_right hDa (Real.rpow_nonneg hd.le _)))

end Z6
