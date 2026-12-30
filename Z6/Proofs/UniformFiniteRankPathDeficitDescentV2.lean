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
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux

/-! # Uniform finite-rank path-deficit descent -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
/-- The uniform estimate specializes finite_rank_path_deficit_descent_parameter_choice at the given
entry data. -/
theorem uniform_finite_rank_path_deficit_descent_of_inputs_v2
    (h_finite_rank_path_deficit_descent_parameter_choice :
    ∀ (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ n₀ : ℕ, ∀ ε > (0 : ℝ),
        ∃ N : ℕ, Odd N ∧ max 2701 (n₀ + 1) ≤ N ∧ CM / (N : ℝ) ≤ ε / 2 ∧
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        1 ≤ profileOrder →
        ∀ d C p : ℝ, 0 < d → 0 < C → 0 < p →
        ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
        ∃ L₀ : ℕ,
          ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
                ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let damped := Real.exp (-(flowTime L β - flowTime L βs) / 2) *
              flowLambda L βs ^ (-C)
            damped ≤ flowLambda L β ^ p ∧ (C + C ^ 2) * flowLambda L β ^ d ≤ ε / 2 ∧
            let eH (n : ℕ) [NeZero n] := normalizedPathDeficit L β n - cycleConst (n + 1)
            let eA (n : ℕ) [NeZero n] (i : Fin n) :=
              normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)
            let eK (n : ℕ) [NeZero n] :=
              normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)
            let eξ (n : ℕ) [NeZero n] :=
              spatialPathDeficitCoeff L β n -
                (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))
            ∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
              |eH n| + |eA n i| + |eK n| + |eξ n| ≤ ε)
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ n₀ : ℕ, ∀ ε > (0 : ℝ),
    ∃ N : ℕ, Odd N ∧ max 2701 (n₀ + 1) ≤ N ∧ CM / ε ≤ (N : ℝ) ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let eH (n : ℕ) [NeZero n] := normalizedPathDeficit L β n - cycleConst (n + 1)
        let eA (n : ℕ) [NeZero n] (i : Fin n) :=
          normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)
        let eK (n : ℕ) [NeZero n] :=
          normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)
        let eξ (n : ℕ) [NeZero n] :=
          spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))
        ∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
          |eH n| + |eA n i| + |eK n| + |eξ n| ≤ ε := by
  intro M
  obtain ⟨CM, hCM, hRanks⟩ :=
    h_finite_rank_path_deficit_descent_parameter_choice Cboundary hCboundary Cb CopAbs δ c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M
  refine ⟨CM, hCM, ?_⟩
  intro n₀ ε hε
  obtain ⟨N, hOdd, hRank, hRatio, τe₀, hτe₀, hChoice⟩ := hRanks n₀ ε hε
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2701)
      ((le_max_left 2701 (n₀ + 1)).trans hRank))
  have hRankRatio : CM / ε ≤ (N : ℝ) := by
    apply (div_le_iff₀ hε).2
    rw [mul_comm (N : ℝ) ε]
    calc
      CM ≤ (ε / 2) * (N : ℝ) := (div_le_iff₀ hN).1 hRatio
      _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_right (half_le_self hε.le) hN.le
  refine ⟨N, hOdd, hRank, hRankRatio, τe₀, hτe₀, ?_⟩
  intro τe hτe hτe_le Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hProfileOrder γ ce Ce hγ hce hCe
  obtain ⟨L₀, hDescent⟩ :=
    hChoice τe hτe hτe_le Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst hProfileOrder
      1 1 1 zero_lt_one zero_lt_one zero_lt_one γ ce Ce hγ hce hCe
  refine ⟨max L₀ 1, ?_⟩
  intro L hL T hStanding hFixedRank β hβ hEntry hT
  have hL₁ : 1 ≤ L := (le_max_right L₀ 1).trans hL
  have hEntryHalf : 0 ≤ entryS0 L / 2 := div_nonneg (sq_nonneg (entryR L)) (by norm_num)
  obtain ⟨βs, hβs, hs⟩ := Auxiliary415.exists_start hL₁ hEntryHalf
  exact (hDescent L ((le_max_left L₀ 1).trans hL) T hStanding hFixedRank
    βs hβs hs β hβ hEntry hT).2.2

end Z6
