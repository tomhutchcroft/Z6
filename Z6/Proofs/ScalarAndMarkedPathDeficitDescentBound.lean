module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Foundations.RootedLaw
import Z6.Proofs.ScalarAndMarkedPathDeficitDescentBoundAux
import Z6.Proofs.ScalarTwoMarkCycleDescentAux
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings

/-!
# Scalar and marked path deficit descent

This conditional uses the integrating-factor comparison from
ScalarAndMarkedPathDeficitDescentBoundAux. The stationary equations center the two residuals. H5
controls the interval before entry, the source and boundary bounds apply from entry onward, and
the stopped window controls the local power.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary658

set_option linter.unusedVariables false in
/-- Conditional form of the two pointwise bounds. -/
theorem scalar_and_marked_path_deficit_descent_bound_of_inputs
    (h_finite_rank_path_descent_source_bounds : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℕ → ℝ → ℝ, (∀ (N' : ℕ) (ce : ℝ), 2701 ≤ N' → Odd N' → 0 < ce → 0 < c N' ce) ∧
    ∀ M : ℝ, ∀ (N : ℕ) [NeZero N], 2701 ≤ N → Odd N →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce → ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem (N + 3) (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let h (b : ℝ) (n : ℕ) [NeZero n] := normalizedPathDeficit L b.toNNReal n
        let hK (b : ℝ) (n : ℕ) [NeZero n] := normalizedSecondMomentPathDeficit L b.toNNReal n
        let hA (b : ℝ) (n : ℕ) [NeZero n] (i : Fin n) :=
          normalizedMarkedPathDeficit L b.toNNReal n i
        let hξ (b : ℝ) (n : ℕ) [NeZero n] := spatialPathDeficitCoeff L b.toNNReal n
        ∀ (n : ℕ) [NeZero n], n < N →
          let next := (n : ℝ) + 2
          let k₂ := cycleConst (n + 2)
          let k₃ := threeMarkConstDoubled (n + 2)
          let σ := spatialCycleConst (n + 2) 1
          let c₂ := normalizedCycleSum L β (n + 2) (markVector [0, 1])
          let c₃ (i : Fin (n + 2)) := normalizedCycleSum L β (n + 2) (markVector [0, 1, i])
          let eH := timeDeriv L (fun b => h b n) β + n * h β n -
            (next * h β (n + 1) + k₂)
          let eK := timeDeriv L (fun b => hK b n) β + ((n : ℝ) + 1) * hK β n -
            (next * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) + k₃ + h β n)
          let eξ := timeDeriv L (fun b => hξ b n) β + ((n : ℝ) + 1) * hξ β n -
            (next * hξ β (n + 1) + σ + 2 * h β n)
          DifferentiableAt ℝ (fun b => h b n) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => hK b n) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => hξ b n) (β : ℝ) ∧
          ∀ i : Fin n,
            let eA := timeDeriv L (fun b => hA b n i) β + ((n : ℝ) + 1) * hA β n i -
              (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
                ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + threeMarkConstDistinct (n + 2))
            DifferentiableAt ℝ (fun b => hA b n i) (β : ℝ) ∧
            |eH| + |eK| + |eξ| + |eA| ≤ C * lam ^ (c N ce) ∧
            |c₂ - k₂| + |c₃ 1 - k₃| + |c₃ i.succ.succ - threeMarkConstDistinct (n + 2)| +
              |spatialCycleCoeff L β (n + 2) 1 - σ| ≤ C * lam ^ (c N ce))
    (h_large_odd_rank_path_boundary_bound : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ d : ℕ → ℝ → ℝ, (∀ (N' : ℕ) (ce : ℝ), 2701 ≤ N' → Odd N' → 0 < ce → 0 < d N' ce) ∧
    ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ (N : ℕ) [NeZero N], 2701 ≤ N → Odd N →
    ∀ R : ℕ, N + 1 ≤ R → 2700 ≤ R → Even R →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let D := CM * (N : ℝ) ^ (-(3 : ℤ)) + C * flowLambda L β ^ d N ce
        normalizedPathDeficit L β N ∈ Set.Icc 0 D ∧
        normalizedSecondMomentPathDeficit L β N ∈ Set.Icc 0 D ∧
        spatialPathDeficitCoeff L β N ∈ Set.Icc 0 D ∧
        ∀ i : Fin N, normalizedMarkedPathDeficit L β N i ∈ Set.Icc 0 D)
    (h_finite_positive_rank_hierarchy : ∀
    (n₀ N : ℕ) (d : ℕ → ℕ) (a b : ℝ)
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
    (h_path_descent_stationary_identities : ∀ (n : ℕ) (hn : 1 ≤ n),
    let k := cycleConst
    let σ := fun r : ℕ => 2 * k (r + 1) + ((r : ℝ) + 2) * spatialConst (r + 3)
    (n : ℝ) * k (n + 1) = ((n : ℝ) + 2) * k (n + 2) + k (n + 2) ∧
    ((n : ℝ) + 1) * k (n + 2) = ((n : ℝ) + 3) * k (n + 3) + k (n + 3) ∧
    ((n : ℝ) + 1) * (k (n + 1) + 2 * k (n + 2)) =
      ((n : ℝ) + 2) * (k (n + 2) + 2 * k (n + 3)) + 2 * k (n + 3) +
        (k (n + 2) + 2 * k (n + 3)) + k (n + 1) ∧
    ((n : ℝ) + 1) * σ n =
      ((n : ℝ) + 2) * σ (n + 1) + spatialCycleConst (n + 2) 1 + 2 * k (n + 1))
    (h_initial_normalized_path_deficit_polynomial_bound : ∀
    (N : ℕ) (Cboundary ν ce Ce : ℝ) (hν : 0 < ν) (hce : 0 < ce) (hCe : 0 < Ce)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
        F20b.EarlyLossSystem Cboundary (N + 2) ν ce 1 Ce L βs →
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
          |normalizedPathDeficit L βs n| + |normalizedSecondMomentPathDeficit L βs n| +
            |spatialPathDeficitCoeff L βs n| + |normalizedMarkedPathDeficit L βs n i| ≤
            C * flowLambda L βs ^ (-A))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ d : ℕ → ℝ → ℝ, (∀ (N' : ℕ) (ce : ℝ), 2701 ≤ N' → Odd N' → 0 < ce → 0 < d N' ce) ∧
    ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ (N : ℕ) [NeZero N], 2701 ≤ N → Odd N →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
            ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Θ := C * flowLambda L β ^ d N ce +
          C * Real.exp (-(flowTime L β - flowTime L βs) / 2) * flowLambda L βs ^ (-C)
        let eH (n : ℕ) [NeZero n] := normalizedPathDeficit L β n - cycleConst (n + 1)
        let eA (n : ℕ) [NeZero n] (i : Fin n) :=
          normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)
        ∀ (n : ℕ) [NeZero n], n ≤ N →
          (∏ r ∈ Finset.Ico n N, ((r : ℝ) + 2) / (r : ℝ)) =
            (N : ℝ) * ((N : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) ∧
          (∏ r ∈ Finset.Ico n N, ((r : ℝ) + 3) / ((r : ℝ) + 1)) =
            ((N : ℝ) + 1) * ((N : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ∧
          |eH n| ≤ CM / ((N : ℝ) * n * ((n : ℝ) + 1)) + Θ ∧
          ∀ i : Fin n, |eA n i| ≤ CM / ((N : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) + Θ := by
  obtain ⟨c,hc,src⟩ := h_finite_rank_path_descent_source_bounds Cb CopAbs δ c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨d,hd,bd⟩ := h_large_odd_rank_path_boundary_bound Cb CopAbs δ c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  let power (N : ℕ) (ce : ℝ) := min (min (c N ce) (d N ce)) (min ce (1/2))
  have positive (N : ℕ) (ce : ℝ) (hN : 2701 ≤ N) (ho : Odd N) (he : 0 < ce) :
      0 < power N ce := lt_min (lt_min (hc N ce hN ho he) (hd N ce hN ho he))
        (lt_min he (by norm_num))
  refine ⟨power,positive,?_⟩
  intro M
  obtain ⟨B,hB,bdy⟩ := bd M
  let R := max Cboundary B
  have hR : 0 < R := hCboundary.trans_le (le_max_left _ _)
  refine ⟨leading R, by unfold leading; positivity, ?_⟩
  intro N instN hN ho
  have hev : Even (N+3) := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨k+2, by omega⟩
  obtain ⟨ts,hts,source⟩ := src M N hN ho
  obtain ⟨tb,htb,boundary⟩ := bdy N hN ho (N+3) (by omega) (by omega) hev
  refine ⟨min ts tb,lt_min hts htb,?_⟩
  intro τe hτ hτ' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile γ ce Ce hγ hce hCe
  obtain ⟨S,hS,LS,hs⟩ := source τe hτ (le_min_iff.mp hτ').1 Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hprofile ce Ce hce hCe
  obtain ⟨F,hF,LF,hf⟩ := boundary τe hτ (le_min_iff.mp hτ').2 Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hprofile ce Ce hce hCe
  obtain ⟨q,hq,I,hI,LI,hi⟩ := h_initial_normalized_path_deficit_polynomial_bound N
    Cboundary (1/2) ce Ce (by norm_num) hce hCe δ c₀ K K' hδ hc₀ hc₀₁ M
  obtain ⟨_,_,_,_,_,_,_,_,LW,hw⟩ := h_stopped_scale_window 2 1 (by norm_num) (by norm_num)
    δ M c₀ K K' hc₀ hc₀₁
  let p := power N ce
  have hp := positive N ce hN ho hce
  have hs' : p ≤ c N ce := (min_le_left _ _).trans (min_le_left _ _)
  have hf' : p ≤ d N ce := (min_le_left _ _).trans (min_le_right _ _)
  have he' : p ≤ ce := (min_le_right _ _).trans (min_le_left _ _)
  have hp' : p ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  let D := max (max S F) (earlyC Ce c₀ p)
  have hSD : S ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hFD : F ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD := hS.trans_le hSD
  refine ⟨finalC N D I q, hq.trans_le (le_max_left _ _),
    max (max (max LS LF) (max LI LW)) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T standing fixed βs hβs htime β hβ ht hT
  obtain ⟨⟨⟨hLS,hLF⟩,hLI,hLW⟩,hL1,hLc⟩ := by
    simpa only [max_le_iff] using hL
  have history := standing.1
  have hcycle (b : ℝ≥0) (hb : (b:ℝ≥0∞) < criticalIntensity L)
      (hu : entryS0 L / 8 ≤ flowTime L b) (hv : flowTime L b ≤ entryS0 L) :=
    (fixed.2.2.2.2 b hb hu hv).2.1
  have hsmall := Auxiliary572.entryFixedRank_antitone (show N+2 ≤ N+3 by omega) fixed
  have h0 := Auxiliary269.one_le_entryS0 hL1
  have loss := (hsmall.2.2.2.2 βs hβs (by linarith only [h0,htime])
    (by linarith only [h0,htime])).2.2
  have init := hi L hLI T history βs hβs htime loss
  have window := ((hw L hLW T history).2.1 β hβ ht hT).2.2.2.1
  have post (b : ℝ≥0) (hb : (b:ℝ≥0∞) < criticalIntensity L)
      (hu : entryS0 L ≤ flowTime L b) (hv : flowTime L b ≤ T) :
      Control L N b R (D * flowLambda L b ^ p) := by
    obtain ⟨hl,hl'⟩ := Auxiliary410.scale hL1 hLc history hb (by linarith only [hu,h0]) hv
    have hsource := hs L hLS T standing hcycle b hb hu hv
    obtain ⟨h,_,_,ha⟩ := hf L hLF T standing hcycle b hb hu hv
    have hbound := add_le_add
      (mul_le_mul_of_nonneg_right (show B ≤ R from le_max_right _ _)
        (by positivity : 0 ≤ (N:ℝ)^(-(3:ℤ))))
      (Auxiliary410.weaken hl hl' hD.le hFD hf')
    refine ⟨?_,?_,?_⟩
    · rw [H, Real.toNNReal_coe, abs_of_nonneg h.1]
      exact h.2.trans hbound
    · intro i
      rw [A, Real.toNNReal_coe, abs_of_nonneg (ha i).1]
      exact (ha i).2.trans hbound
    · intro n _ hn i
      have hh := hsource n hn
      have hm := hh.2.2.2 i
      have he := outer_two (hm.2.1.trans (Auxiliary410.weaken hl hl' hD.le hSD hs'))
      exact ⟨hh.1,hm.1,he⟩
  intro Θ eH eA n instn hn
  refine ⟨(products hn).1,(products hn).2,?_⟩
  refine Auxiliary658.finish hL1 hLc history hN ho (le_max_left _ _) hR.le hc₀ hp he' hp' hCe
    hD (le_max_right _ _) hI hq fixed hβs htime hβ ht hT (fun b hb hu => (window b hb hu).1)
    ?_ post ?_ hn
  · intro l _ hl i
    exact outer_two (init l (by omega) i)
  · intro l hl
    have h := h_path_descent_stationary_identities l hl
    exact ⟨h.1,h.2.1⟩

end Z6
