module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import Z6.Proofs.SecondMomentAndSpatialPathDeficitDescentBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings

/-!
# Second-moment and spatial path deficit descent

The loss hierarchy on the early and stopped windows, with the propagated boundary and the retained
scalar and marked sources.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary657

private theorem aux36_stationary_size {n : ℕ} (hn : 0 < n) :
    |cycleConst (n+1)| ≤ 20/(n:ℝ)^3 ∧ |cycleConst (n+2)| ≤ 20/(n:ℝ)^3 ∧
    |cycleConst (n+1) + 2*cycleConst (n+2)| ≤ 20/(n:ℝ)^3 ∧ |sigma n| ≤ 20/(n:ℝ)^3 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk₁ : 0 ≤ cycleConst (n+1) := by
    unfold cycleConst
    push_cast
    rw [add_sub_cancel_right]
    positivity
  have hk₂ : 0 ≤ cycleConst (n+2) := by
    unfold cycleConst
    push_cast
    rw [show (n:ℝ)+2-1 = (n:ℝ)+1 by ring]
    positivity
  have hc₁ : cycleConst (n+1) ≤ 6/(n:ℝ)^3 := by
    unfold cycleConst
    push_cast
    rw [add_sub_cancel_right]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ, pow_two]
    gcongr <;> linarith
  have hc₂ : cycleConst (n+2) ≤ 6/(n:ℝ)^3 := by
    unfold cycleConst
    push_cast
    rw [show (n:ℝ)+2-1 = (n:ℝ)+1 by ring]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ, pow_two]
    gcongr <;> linarith
  have hl : ((n:ℝ)+2) * spatialConst (n+3) = 6/(((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+4)) := by
    unfold spatialConst
    push_cast
    rw [show (n:ℝ)+3-2 = (n:ℝ)+1 by ring, show (n:ℝ)+3-1 = (n:ℝ)+2 by ring,
      show (n:ℝ)+3+1 = (n:ℝ)+4 by ring]
    field_simp
  have hl' : ((n:ℝ)+2) * spatialConst (n+3) ≤ 6/(n:ℝ)^3 := by
    rw [hl]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ, pow_two]
    gcongr <;> linarith
  have hl₀ : 0 ≤ ((n:ℝ)+2) * spatialConst (n+3) := by rw [hl]; positivity
  unfold sigma
  rw [abs_of_nonneg hk₁, abs_of_nonneg hk₂, abs_of_nonneg (by positivity),
    abs_of_nonneg (add_nonneg (by positivity) hl₀)]
  have hscale : 6/(n:ℝ)^3 ≤ 20/(n:ℝ)^3 := by gcongr; norm_num
  have hunit : 3 * (6/(n:ℝ)^3) ≤ 20/(n:ℝ)^3 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  constructor
  · exact hc₁.trans hscale
  constructor
  · exact hc₂.trans hscale
  constructor <;> linarith only [hc₁, hc₂, hl', hunit]

private theorem aux36_centered_point {L n : ℕ} [NeZero n] {β : ℝ≥0} {B O : ℝ}
    (h : |pathH L n β| ≤ B ∧ (∀ i, |pathA L n i β| ≤ B) ∧
      |pathK L n β| ≤ B ∧ |pathX L n β| ≤ B)
    (ho : 20/(n:ℝ)^3 ≤ O) : (paths L).Point n β (B+O) (B+O) (B+O) (B+O) := by
  obtain ⟨hH, hA, hK, hX⟩ := h
  obtain ⟨hoH, hoA, hoK, hoX⟩ := aux36_stationary_size (NeZero.pos n)
  refine ⟨(abs_sub _ _).trans (add_le_add hH (hoH.trans ho)),
    fun i => (abs_sub _ _).trans (add_le_add (hA i) (hoA.trans ho)), ?_,
    (abs_sub _ _).trans (add_le_add hX (hoX.trans ho))⟩
  change |pathK L n β - cycleConst (n+1) - 2*cycleConst (n+2)| ≤ _
  rw [sub_sub]
  exact (abs_sub _ _).trans (add_le_add hK (hoK.trans ho))

private theorem aux36_early_power {j lam c₀ e a : ℝ} (hj : 0 < j) (hj₁ : j ≤ 1)
    (hc : 0 < c₀) (hc₁ : c₀ ≤ 1) (hl : c₀*j ≤ lam)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (hea : e ≤ a) :
    j^a ≤ c₀⁻¹ * lam^e := by
  have hl₀ := (mul_pos hc hj).trans_le hl
  have h' : j ≤ c₀⁻¹ * lam := (le_inv_mul_iff₀ hc).mpr (by simpa [mul_comm] using hl)
  have hpow := Real.rpow_le_rpow hj.le h' he₀
  rw [Real.mul_rpow (by positivity) hl₀.le] at hpow
  exact (Real.rpow_le_rpow_of_exponent_ge hj hj₁ hea).trans
    (hpow.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le ((one_le_inv₀ hc).mpr hc₁) he₁) (by positivity)))

set_option linter.unusedVariables false in
theorem second_moment_and_spatial_path_deficit_descent_bound_of_inputs
    (h_scalar_and_marked_path_deficit_descent_bound : ∀ (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          ∀ i : Fin n, |eA n i| ≤ CM / ((N : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) + Θ)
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
    (h_finite_positive_rank_hierarchy : ∀ (n₀ N : ℕ) (d : ℕ → ℕ) (a b : ℝ)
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
    (h_initial_normalized_path_deficit_polynomial_bound : ∀ (N : ℕ) (Cboundary ν ce Ce : ℝ) (hν : 0 < ν) (hce : 0 < ce) (hCe : 0 < Ce)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
        F20b.EarlyLossSystem Cboundary (N + 2) ν ce 1 Ce L βs →
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
          |normalizedPathDeficit L βs n| + |normalizedSecondMomentPathDeficit L βs n| +
            |spatialPathDeficitCoeff L βs n| + |normalizedMarkedPathDeficit L βs n i| ≤
            C * flowLambda L βs ^ (-A))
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
        let eK (n : ℕ) [NeZero n] :=
          normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)
        let eξ (n : ℕ) [NeZero n] :=
          spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))
        ∀ (n : ℕ) [NeZero n], n ≤ N →
          (∀ r : ℕ, n ≤ r → r ≤ N →
            (∏ l ∈ Finset.Ico n r, ((l : ℝ) + 2) / ((l : ℝ) + 1)) =
              ((r : ℝ) + 1) / ((n : ℝ) + 1) ∧
            (((r : ℝ) + 1) / ((n : ℝ) + 1)) * (((r : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹) ∧
          CM / ((N : ℝ) * ((n : ℝ) + 1)) *
            (∑ r ∈ Finset.Ico n N, ((1 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) +
              2 / (((r : ℝ) + 2) * ((r : ℝ) + 3)))) ≤
            3 * CM / ((N : ℝ) * n * ((n : ℝ) + 1)) ∧
          |eK n| + |eξ n| ≤ CM / ((N : ℝ) * ((n : ℝ) + 1)) + C * Θ ∧
          ∀ i : Fin n, |eH n| + |eA n i| + |eK n| + |eξ n| ≤ CM / (N : ℝ) + C * Θ := by
  classical
  obtain ⟨da, hda, hscalar⟩ := h_scalar_and_marked_path_deficit_descent_bound
    Cboundary hCboundary Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨db, hdb, hboundary⟩ := h_large_odd_rank_path_boundary_bound
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨ds, hds, hsource⟩ := h_finite_rank_path_descent_source_bounds
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  let d (n : ℕ) (c : ℝ) := min (min c (1/2)) (min (ds n c) (min (db n c) (da n c)))
  refine ⟨d, fun n c hn ho hc => lt_min (lt_min hc (by norm_num))
    (lt_min (hds n c hn ho hc) (lt_min (hdb n c hn ho hc) (hda n c hn ho hc))), ?_⟩
  intro M
  obtain ⟨CMa, hCMa, hscalar⟩ := hscalar M
  obtain ⟨CMb, hCMb, hboundary⟩ := hboundary M
  let D := Cboundary + CMb + 20
  have hD : 0 < D := by dsimp [D]; positivity
  let CM := 22*D + 2*CMa
  have hCM : 0 < CM := by dsimp [CM]; positivity
  refine ⟨CM, hCM, ?_⟩
  intro N instN hN hOdd
  have heven : Even (N+1) := by simpa using hOdd.add_odd (show Odd 1 by decide)
  obtain ⟨τA, hτA, ha⟩ := hscalar N hN hOdd
  obtain ⟨τB, hτB, hb⟩ := hboundary N hN hOdd (N+1) le_rfl (by omega) heven
  obtain ⟨τS, hτS, hs⟩ := hsource M N hN hOdd
  refine ⟨min τA (min τB τS), lt_min hτA (lt_min hτB hτS), ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hProfile γ ce Ce hγ hce hCe
  obtain ⟨CA, hCA, LA, ha⟩ := ha τe hτe (hτ.trans (min_le_left _ _))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hProfile γ ce Ce hγ hce hCe
  obtain ⟨CB, hCB, LB, hb⟩ := hb τe hτe (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hProfile ce Ce hce hCe
  obtain ⟨CS, hCS, LS, hs⟩ := hs τe hτe (hτ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hProfile ce Ce hce hCe
  obtain ⟨A, hA, Cinit, hCinit, LI, hinit⟩ := h_initial_normalized_path_deficit_polynomial_bound
    N Cboundary (1/2) ce Ce (by norm_num) hce hCe δ c₀ K K' hδ hc₀ hc₀₁ M
  obtain ⟨LJ, hLJ⟩ := Auxiliary269.exists_entryJ_small hc₀ (η := 1/22) (by norm_num)
  let p := CS + CB + c₀⁻¹ * (2*Ce + 4*Ce^2 + Ce)
  have hp : 0 < p := by dsimp [p]; positivity
  have hW (n : ℕ) : 1 ≤ W N n :=
    one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hW₀ := hW 0
  let C := 32*W N 0 + 2 + p + Cinit + 20 + A + CA + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCscale : 32*W N 0 + 2 ≤ C := by dsimp [C]; linarith
  have hCp : p ≤ C := by dsimp [C]; linarith
  have hCi : Cinit + 20 ≤ C := by dsimp [C]; linarith
  have hCa : CA ≤ C := by dsimp [C]; linarith
  have hCAexp : A ≤ C := by dsimp [C]; linarith
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hd₀ : 0 < d N ce := lt_min (lt_min hce (by norm_num))
    (lt_min (hds N ce hN hOdd hce) (lt_min (hdb N ce hN hOdd hce) (hda N ce hN hOdd hce)))
  have hde : d N ce ≤ min ce (1/2) := min_le_left _ _
  have hd₁ : d N ce ≤ 1 := hde.trans ((min_le_right _ _).trans (by norm_num))
  have hdS : d N ce ≤ ds N ce := (min_le_right _ _).trans (min_le_left _ _)
  have hdB : d N ce ≤ db N ce := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdA : d N ce ≤ da N ce := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C, hC, max 1 (max LJ (max LI (max LA (max LB LS)))), ?_⟩
  intro L hL T standing fixed βs hβs htβs β hβ htβ hT
  have hL₁ : 1 ≤ L := by omega
  have hist := standing.1
  have ht₀ : 0 ≤ entryS0 L := (Auxiliary269.one_le_entryS0 hL₁).trans' (by norm_num)
  have hβsr : ENNReal.ofReal (βs : ℝ) < criticalIntensity L := by simpa using hβs
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβs₀ : 0 < (βs : ℝ) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le
      (hist.2 βs hβs htβs.ge (htβs.trans_le (by linarith))).2.2.2.1
  have hst : (βs : ℝ) ≤ β := Auxiliary774.le_of_flowTime_le hL₁ hβsr β.coe_nonneg
    (htβs.trans_le (by linarith))
  have hpre (x : ℝ) (hx : x ∈ Icc (βs : ℝ) β) : 0 < x := hβs₀.trans_le hx.1
  have hsub (x : ℝ) (hx : x ∈ Icc (βs : ℝ) β) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβr
  have hxcoe (x : ℝ) (hx : x ∈ Icc (βs : ℝ) β) : (x.toNNReal : ℝ) = x :=
    Real.coe_toNNReal x (hpre x hx).le
  have hsubNN (x : ℝ) (hx : x ∈ Icc (βs : ℝ) β) : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    simpa only [← ENNReal.ofReal_coe_nnreal, hxcoe x hx] using hsub x hx
  have htime (x : ℝ) (hx : x ∈ Icc (βs : ℝ) β) :
      entryS0 L / 2 ≤ flowTime L x ∧ flowTime L x ≤ T :=
    ⟨htβs.ge.trans (Auxiliary774.flowTime_le_of_le hL₁ βs.coe_nonneg hx.1 (hsub x hx)),
      (Auxiliary774.flowTime_le_of_le hL₁ (hpre x hx).le hx.2 hβr).trans hT⟩
  have hj := entryJ_pos hL₁
  have hJ := hLJ L (by omega) hL₁
  have hinv : 1 ≤ c₀⁻¹ := (one_le_inv₀ hc₀).mpr hc₀₁
  have hj₁ : entryJ L ≤ 1 := by
    have h := le_mul_of_one_le_left hj.le hinv
    linarith only [h, hJ]
  have hl (x : ℝ) (hx : x ∈ Icc (βs : ℝ) β) :
      0 < flowLambda L x ∧ flowLambda L x ≤ 1/22 ∧
      |timeDeriv L (flowLambda L) x / flowLambda L x^2 + 21/2| ≤ (1e-5:ℝ) := by
    have ht := htime x hx
    have hup : flowLambda L x ≤ c₀⁻¹ * entryJ L := by
      by_cases he : flowTime L x ≤ entryS0 L
      · simpa only [hxcoe x hx] using
          (hist.2 x.toNNReal (hsubNN x hx) (by simpa only [hxcoe x hx] using ht.1)
            (by simpa only [hxcoe x hx] using he)).2.2.1
      · simpa only [hxcoe x hx] using
          (Auxiliary269.lambda_le_of_stopped hL₁ hist (hsubNN x hx)
            (by simpa only [hxcoe x hx] using (le_of_not_ge he))
            (by simpa only [hxcoe x hx] using ht.2)).2
    exact ⟨flowLambda_pos hL₁ (hpre x hx) (hsub x hx), hup.trans hJ,
      ((hist.1.2.2.2 x (hpre x hx).le (hsub x hx) ht.1 ht.2).2.2.1).trans hist.1.2.1⟩
  have hpow₀ (x : ℝ) (hx : x ∈ Icc (βs:ℝ) β) : 0 ≤ flowLambda L x ^ d N ce :=
    Real.rpow_nonneg (hl x hx).1.le _
  have hlams := hl βs ⟨le_rfl, hst⟩
  have hlam := hl β ⟨hst, le_rfl⟩
  have hlams₁ : flowLambda L βs ≤ 1 := hlams.2.1.trans (by norm_num)
  let q := (Cinit + 20) * flowLambda L βs ^ (-A)
  have hq : 0 < q := mul_pos (by positivity) (Real.rpow_pos_of_pos hlams.1 _)
  let E := envelope L βs (d N ce) p q
  have hw : Window L βs β E := envelope_window hL₁ hβs₀ hβr hd₀ hd₁ hp.le hq.le hl
  have hEp (x : ℝ) : p * flowLambda L x ^ d N ce ≤ E x := by
    unfold E envelope
    exact le_add_of_nonneg_right (by positivity)
  have earlyCycles (βe : ℝ≥0) (hβe : (βe : ℝ≥0∞) < criticalIntensity L)
      (hlo : entryS0 L / 8 ≤ flowTime L βe) (hhi : flowTime L βe ≤ entryS0 L) :=
    (fixed.2.2.2.2 βe hβe hlo hhi).2.1
  have fixedB := Auxiliary572.entryFixedRank_antitone (show N+1 ≤ N+3 by omega) fixed
  have cyclesB (βe : ℝ≥0) (hβe : (βe : ℝ≥0∞) < criticalIntensity L)
      (hlo : entryS0 L / 8 ≤ flowTime L βe) (hhi : flowTime L βe ≤ entryS0 L) :=
    (fixedB.2.2.2.2 βe hβe hlo hhi).2.1
  have hs' := hs L (by omega) T standing earlyCycles
  have hb' := hb L (by omega) T standing cyclesB
  have oldEntry (x : ℝ) (hx : x ∈ Icc (βs:ℝ) β) (he : flowTime L x ≤ entryS0 L) :=
    fixed.2.2.2.2 x.toNNReal (hsubNN x hx)
      (by rw [hxcoe x hx]; linarith only [(htime x hx).1, ht₀])
      (by simpa only [hxcoe x hx] using he)
  have oldPower (x : ℝ) (hx : x ∈ Icc (βs:ℝ) β) (he : flowTime L x ≤ entryS0 L)
      {a : ℝ} (ha : d N ce ≤ a) : entryJ L ^ a ≤ c₀⁻¹ * flowLambda L x ^ d N ce := by
    have hh := (hist.2 x.toNNReal (hsubNN x hx)
      (by simpa only [hxcoe x hx] using (htime x hx).1)
      (by simpa only [hxcoe x hx] using he)).2.1
    rw [hxcoe x hx] at hh
    exact aux36_early_power hj hj₁ hc₀ hc₀₁ hh hd₀.le hd₁ ha
  have fixedI := Auxiliary572.entryFixedRank_antitone (show N+2 ≤ N+3 by omega) fixed
  have hi := hinit L (by omega) T hist βs hβs htβs
    (fixedI.2.2.2.2 βs hβs (by linarith) (by linarith)).2.2
  have hi' (n : ℕ) [NeZero n] (hn : n < N) : (paths L).Point n βs (E βs) (E βs) (E βs) (E βs) := by
    let b := Cinit * flowLambda L βs ^ (-A)
    have hb (i : Fin n) := hi n (by omega) i
    have hco : (βs : ℝ).toNNReal = βs := by simp
    have hraw : |pathH L n βs| ≤ b ∧ (∀ i, |pathA L n i βs| ≤ b) ∧
        |pathK L n βs| ≤ b ∧ |pathX L n βs| ≤ b := by
      simp only [pathH, pathA, pathK, pathX, hco]
      exact ⟨by linarith only [hb 0, abs_nonneg (normalizedSecondMomentPathDeficit L βs n),
          abs_nonneg (spatialPathDeficitCoeff L βs n), abs_nonneg (normalizedMarkedPathDeficit L βs n 0)],
        fun i => by linarith only [hb i, abs_nonneg (normalizedPathDeficit L βs n),
          abs_nonneg (normalizedSecondMomentPathDeficit L βs n), abs_nonneg (spatialPathDeficitCoeff L βs n)],
        by linarith only [hb 0, abs_nonneg (normalizedPathDeficit L βs n),
          abs_nonneg (spatialPathDeficitCoeff L βs n), abs_nonneg (normalizedMarkedPathDeficit L βs n 0)],
        by linarith only [hb 0, abs_nonneg (normalizedPathDeficit L βs n),
          abs_nonneg (normalizedSecondMomentPathDeficit L βs n), abs_nonneg (normalizedMarkedPathDeficit L βs n 0)]⟩
    have hsize : 20/(n:ℝ)^3 ≤ (20:ℝ) :=
      div_le_self (by norm_num) (one_le_pow₀ (by exact_mod_cast NeZero.pos n))
    obtain ⟨hh, ha, hk, hx⟩ := aux36_centered_point hraw hsize
    have hq' : b+20 ≤ E βs := by
      have hm := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlams.1 hlams₁ (neg_nonpos.mpr hA.le)
      have hP : 0 ≤ p * flowLambda L βs ^ d N ce :=
        mul_nonneg hp.le (Real.rpow_nonneg hlams.1.le _)
      simp only [E, envelope, sub_self, neg_zero, zero_div, Real.exp_zero, one_mul, q, b]
      linarith only [hP, hm]
    exact ⟨hh.trans hq', fun i => (ha i).trans hq', hk.trans hq', hx.trans hq'⟩
  let B := D/(N:ℝ)^3
  have hB (x : ℝ) (hx : x ∈ Icc (βs:ℝ) β) :
      (paths L).Point N x (B+E x) (B+E x) (B+E x) (B+E x) := by
    let y := x.toNNReal
    have hy : (y:ℝ) = x := hxcoe x hx
    have raw :
        ∃ b : ℝ, |pathH L N y| ≤ b ∧ (∀ i, |pathA L N i y| ≤ b) ∧
          |pathK L N y| ≤ b ∧ |pathX L N y| ≤ b ∧ b + 20/(N:ℝ)^3 ≤ B + E x := by
      by_cases he : flowTime L x ≤ entryS0 L
      · obtain ⟨hh, ha, hk, hx'⟩ := early_boundary hN hOdd (oldEntry x hx he).2.2
        refine ⟨_, hh, ha, hk, hx', ?_⟩
        have hpow := oldPower x hx he (hde.trans (min_le_left ce (1/2)))
        have hp' : Ce*c₀⁻¹ ≤ p := by
          have hm := mul_nonneg (show 0 ≤ c₀⁻¹ by positivity) (show 0 ≤ 2*Ce+4*Ce^2 by positivity)
          dsimp [p]
          nlinarith only [hCS, hCB, hm]
        have herr := (mul_le_mul_of_nonneg_left hpow hCe.le).trans
          ((by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp' (hpow₀ x hx) : Ce * (c₀⁻¹ * flowLambda L x ^ d N ce) ≤
            p * flowLambda L x ^ d N ce).trans (hEp x))
        have hMO : Cboundary/(N:ℝ)^3 + 20/(N:ℝ)^3 ≤ B := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp [D]; linarith
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
        linarith only [herr, hMO]
      · obtain ⟨hh, hk, hx', ha⟩ := hb' y (hsubNN x hx)
          (by rw [hy]; exact le_of_not_ge he) (by rw [hy]; exact (htime x hx).2)
        have hb₀ : (y:ℝ).toNNReal = y := by simp
        refine ⟨CMb * (N:ℝ)^(-(3:ℤ)) + CB * flowLambda L y ^ db N ce, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [pathH, hb₀, abs_of_nonneg hh.1] using hh.2
        · intro i
          simpa only [pathA, hb₀, abs_of_nonneg (ha i).1] using (ha i).2
        · simpa only [pathK, hb₀, abs_of_nonneg hk.1] using hk.2
        · simpa only [pathX, hb₀, abs_of_nonneg hx'.1] using hx'.2
        · rw [hy]
          have hpow := Real.rpow_le_rpow_of_exponent_ge (hl x hx).1
            ((hl x hx).2.1.trans (by norm_num)) hdB
          have hp' : CB ≤ p := by
            dsimp [p]
            have hsum : CB ≤ CS + CB := le_add_of_nonneg_left hCS.le
            exact hsum.trans (le_add_of_nonneg_right (by positivity))
          have herr := (mul_le_mul_of_nonneg_left hpow hCB.le).trans
            ((mul_le_mul_of_nonneg_right hp' (hpow₀ x hx)).trans (hEp x))
          have hMO : CMb/(N:ℝ)^3 + 20/(N:ℝ)^3 ≤ B := by
            rw [← add_div]
            apply div_le_div_of_nonneg_right _ (by positivity)
            dsimp [D]; linarith
          rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
          linarith only [herr, hMO]
    obtain ⟨b, hh, ha, hk, hξ, hle⟩ := raw
    obtain ⟨hh', ha', hk', hx'⟩ := aux36_centered_point ⟨hh, ha, hk, hξ⟩ (le_rfl : 20/(N:ℝ)^3 ≤ _)
    rw [hy] at hh' ha' hk' hx'
    exact ⟨hh'.trans hle, fun i => (ha' i).trans hle, hk'.trans hle, hx'.trans hle⟩
  have hrows (n : ℕ) [NeZero n] (hn : n < N) (x : ℝ) (hx : x ∈ Icc (βs:ℝ) β) :
      (paths L).Rows L n x (E x) := by
    have hstat : Stationary n := h_path_descent_stationary_identities n (NeZero.pos n)
    by_cases he : flowTime L x ≤ entryS0 L
    · have har := oldEntry x hx he
      have hcd := early_rows (by rw [hxcoe x hx]; exact hpre x hx) hCe hj hj₁ har.2.2 har.2.1 hn
      rw [hxcoe x hx] at hcd
      apply rows_mono (center_rows (hpre x hx) hstat hcd)
      have hpow := oldPower x hx he hde
      have hp' : (2*Ce+4*Ce^2)*c₀⁻¹ ≤ p := by
        dsimp [p]
        nlinarith only [hCS, hCB, mul_nonneg hCe.le (show 0 ≤ c₀⁻¹ by positivity)]
      exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
        ((by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp' (hpow₀ x hx) : (2*Ce+4*Ce^2)*(c₀⁻¹*flowLambda L x ^ d N ce) ≤
          p * flowLambda L x ^ d N ce).trans (hEp x))
    · let y := x.toNNReal
      have hy : (y:ℝ) = x := hxcoe x hx
      obtain ⟨hH, hK, hX, hA'⟩ := hs' y (hsubNN x hx)
        (by rw [hy]; exact le_of_not_ge he) (by rw [hy]; exact (htime x hx).2) n hn
      have hraw : Uncentered L n y (CS * flowLambda L y ^ ds N ce) := by
        have hR (i : Fin n) := (hA' i).2.1
        have hH' := (le_add_of_nonneg_right (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans
            ((le_add_of_nonneg_right (abs_nonneg _)).trans (hR 0)))
        have hK' := (le_add_of_nonneg_left (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans
            ((le_add_of_nonneg_right (abs_nonneg _)).trans (hR 0)))
        have hX' := (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans (hR 0))
        refine ⟨⟨hH, hH'⟩, fun i => ⟨(hA' i).1, ?_⟩, ⟨hK, hK'⟩, ⟨hX, hX'⟩⟩
        exact (le_add_of_nonneg_left (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (abs_nonneg _))).trans (hR i)
      rw [hy] at hraw
      apply rows_mono (center_rows (hpre x hx) hstat hraw)
      have hpow := Real.rpow_le_rpow_of_exponent_ge (hl x hx).1
        ((hl x hx).2.1.trans (by norm_num)) hdS
      have hp' : CS ≤ p := by
        dsimp [p]
        exact le_add_of_nonneg_right (a := CS) hCB.le |>.trans
          (le_add_of_nonneg_right (by positivity))
      exact (mul_le_mul_of_nonneg_left hpow hCS.le).trans
        ((mul_le_mul_of_nonneg_right hp' (hpow₀ x hx)).trans (hEp x))
  dsimp only
  intro n instn hn
  let Θ := C * flowLambda L β ^ d N ce +
    C * Real.exp (-(flowTime L β - flowTime L βs)/2) * flowLambda L βs ^ (-C)
  have hrβ := hpow₀ β ⟨hst, le_rfl⟩
  have hrβs (a : ℝ) : 0 ≤ flowLambda L βs ^ (-a) := Real.rpow_nonneg hlams.1.le _
  have hΘ : 0 ≤ Θ := by
    unfold Θ
    exact add_nonneg (mul_nonneg hC.le hrβ) (mul_nonneg (by positivity) (hrβs C))
  have hexp (a : ℝ) (ha : a ≤ C) : flowLambda L βs ^ (-a) ≤ flowLambda L βs ^ (-C) :=
    Real.rpow_le_rpow_of_exponent_ge hlams.1 hlams₁ (by linarith)
  let expTerm := Real.exp (-(flowTime L β - flowTime L βs)/2)
  have hExp : 0 ≤ expTerm := (Real.exp_pos _).le
  have hEΘ : E β ≤ Θ := by
    change p * flowLambda L β ^ d N ce + expTerm * ((Cinit+20) * flowLambda L βs ^ (-A)) ≤
      C * flowLambda L β ^ d N ce + C * expTerm * flowLambda L βs ^ (-C)
    refine add_le_add (mul_le_mul_of_nonneg_right hCp hrβ) ?_
    have h := (mul_le_mul_of_nonneg_right hCi (hrβs A)).trans
      (mul_le_mul_of_nonneg_left (hexp A hCAexp) hC.le)
    calc
      _ ≤ expTerm * (C * flowLambda L βs ^ (-C)) := mul_le_mul_of_nonneg_left h hExp
      _ = _ := by ring
  have hScalar := ha L (by omega) T standing fixed βs hβs htβs β hβ htβ hT n hn
  have hΘa : CA * flowLambda L β ^ da N ce + CA * expTerm * flowLambda L βs ^ (-CA) ≤ Θ := by
    change _ ≤ C * flowLambda L β ^ d N ce + C * expTerm * flowLambda L βs ^ (-C)
    have hpow := Real.rpow_le_rpow_of_exponent_ge hlam.1 (hlam.2.1.trans (by norm_num)) hdA
    exact add_le_add ((mul_le_mul_of_nonneg_left hpow hCA.le).trans
      (mul_le_mul_of_nonneg_right hCa hrβ))
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa hExp) (hrβs CA)).trans
        (mul_le_mul_of_nonneg_left (hexp CA hCa) (mul_nonneg hC.le hExp)))
  -- Scalar integrating factors give the comparison bound for the four centered families.
  have hdesc := descend_with_boundary_error (P := paths L) hw (show 0 ≤ B by dsimp [B]; positivity)
    hB (fun n [NeZero n] hn => hi' n hn) (fun n [NeZero n] hn x hx => hrows n hn x hx) n hn β ⟨hst, le_rfl⟩
  have hWbound : W N n ≤ W N 0 := by
    unfold W
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by omega)
  have hWle : W N n * E β ≤ W N 0 * Θ :=
    (mul_le_mul_of_nonneg_left hEΘ (zero_le_one.trans (hW n))).trans
      (mul_le_mul_of_nonneg_right hWbound hΘ)
  have hgain : 32*(W N n * E β) + 2*Θ ≤ C*Θ := by
    linarith only [hWle, mul_le_mul_of_nonneg_right hCscale hΘ]
  have hgain' : 32*(W N n * E β) ≤ C*Θ := by linarith only [hΘ, hgain]
  have hh := retained_bound (NeZero.pos n) hn hD.le
  have hβco : (β : ℝ).toNNReal = β := by simp
  have hKX : |normalizedSecondMomentPathDeficit L β n - cycleConst (n+1) - 2*cycleConst (n+2)| +
      |spatialPathDeficitCoeff L β n -
        (2*cycleConst (n+1)+((n:ℝ)+2)*spatialConst (n+3))| ≤
      22*D / ((N:ℝ)*((n:ℝ)+1)) + 32*(W N n * E β) := by
    have h' := add_le_add hdesc.2.2.1 hdesc.2.2.2
    simp only [paths, sigma, hβco] at h'
    exact h'.trans (by linarith only [hh])
  refine ⟨fun r hr _ => ⟨rank_prod hr, by field_simp⟩, ?_, ?_, ?_⟩
  · calc
      _ ≤ CM / ((N:ℝ)*((n:ℝ)+1)) * (3/(n:ℝ)) :=
        mul_le_mul_of_nonneg_left (rank_sum (NeZero.pos n) hn) (by positivity)
      _ = _ := by field_simp
  · have hDC : 22*D ≤ CM := by dsimp [CM]; linarith
    exact hKX.trans (add_le_add (div_le_div_of_nonneg_right hDC (by positivity)) hgain')
  · intro i
    have hH := hScalar.2.2.1.trans (add_le_add_right hΘa _)
    have hA := (hScalar.2.2.2 i).trans (add_le_add_right hΘa _)
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    have hH' : CMa / ((N:ℝ)*n*((n:ℝ)+1)) ≤ CMa / (N:ℝ) := by
      apply div_le_div_of_nonneg_left hCMa.le hN₀
      calc
        (N:ℝ) = N*1*1 := by ring
        _ ≤ _ := by gcongr; linarith
    have hA' : CMa / ((N:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) ≤ CMa / (N:ℝ) := by
      apply div_le_div_of_nonneg_left hCMa.le hN₀
      calc
        (N:ℝ) = N*1*1 := by ring
        _ ≤ _ := by
          gcongr
          all_goals linarith only [hn₁]
    have hKX' : 22*D / ((N:ℝ)*((n:ℝ)+1)) ≤ 22*D / (N:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) hN₀
      exact le_mul_of_one_le_right hN₀.le (by linarith)
    change _ ≤ CM / (N:ℝ) + C * Θ
    calc
      _ ≤ (CMa / ((N:ℝ)*n*((n:ℝ)+1)) + Θ) +
            (CMa / ((N:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) + Θ) +
            (22*D / ((N:ℝ)*((n:ℝ)+1)) + 32*(W N n * E β)) := by
        have hab := add_le_add (add_le_add hH hA) hKX
        simpa only [add_assoc] using hab
      _ ≤ (CMa/(N:ℝ) + Θ) + (CMa/(N:ℝ) + Θ) +
            (22*D/(N:ℝ) + 32*(W N n * E β)) :=
        add_le_add (add_le_add (add_le_add_left hH' _) (add_le_add_left hA' _))
          (add_le_add_left hKX' _)
      _ = CM/(N:ℝ) + (32*(W N n * E β) + 2*Θ) := by dsimp only [CM]; ring
      _ ≤ _ := add_le_add_right hgain _

end Z6
