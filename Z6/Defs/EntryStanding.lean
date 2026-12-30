/-
Copyright (c) 2026 Tom Hutchcroft. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Hutchcroft
-/
module

public import Z6.Defs.EntryItems

/-!
# Standing entry bundle

The conjunction of the entry-history predicates that the stopped estimates of Secs. 4-10 use.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Auxiliary for: boot:continuation#entry-start, and every stopped estimate of Secs. 4-10
This is the conjunction of those parts of `EntryHistoryFull` that the stopped statements use:
`EntryHistory` ((H0) and parts of (H1) and (H4)), and from (H1)-(H4) `EntryEarlyG`,
`EntryBoundedEnergy`, `EntryWeakThreeHalves`, `EntryOperatorProfiles`, `EntryThreeFifthsThreshold`,
`EntryEarlyRows`, `EntryCycleProfiles`, with the arguments `EntryHistoryFull` passes to them (one
tolerance τ shared by the threshold and the rows). The energy and weak-norm constants are the
separate `CI`, `Cweak` of `EntryHistoryFull`; its `Ce` (the strict-variance constant) does not
occur. Not included: `EntrySigmaFourthMoment` (derived from `EntryHistory`,
entry_history_sigma_fourth_moment), `EntryLargeContact`, `EntryStrictVariance`,
`EntryPositiveLosses`, `EntryFixedRank` (carried separately by the statements that use them). -/
def EntryStanding (L : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (T : ℝ)
    (Cb CopAbs Klook : ℝ) (profileOrder : ℕ) (Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
    (CI Cweak τ radius₁ a₁ : ℝ) (ε ς W P wide : ℝ) (h r N : ℕ)
    (radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv : ℝ) : Prop :=
  EntryHistory L δ M c₀ K K' T ∧
  EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb CI L ∧ EntryWeakThreeHalves Cb Cweak L ∧
  EntryOperatorProfiles Cb CopAbs Klook Cop L ∧ EntryThreeFifthsThreshold τ radius₁ a₁ L ∧
  EntryEarlyRows ε ς τ W P wide h r N radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv L ∧
  EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L

end Z6
