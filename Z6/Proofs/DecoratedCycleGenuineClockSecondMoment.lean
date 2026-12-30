module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.DecoratedCycleGenuineClockSecondMomentAux

/-! # Second moment of a genuine decorated cycle clock -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary662
noncomputable section

open Auxiliary170 (even odd half degrees)
variable {m : ℕ}

private def weight (n : ℕ) (r : ℝ) := if n = 0 then 1 else if n = 1 then r else r + 2*r^2
private def model (a : Fin (2*m) → ℕ) (w : Space) :=
  profilePsi w ^ (2*m) * ∏ i, weight (a i) (profilePsi w)

private lemma model_eq (a : Fin (2*m) → ℕ) (ha : ∀ i, a i ≤ 2) :
    (fun w => profilePsi w ^ (2*m) * ∏ i, clockMarkWeight
      ⟨a i,Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)) = model a := by
  funext w
  unfold model
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize ha i = hi
  generalize a i = n at hi ⊢
  interval_cases n <;> rfl

private lemma model_pos (a : Fin (2*m) → ℕ) (w : Space) : 0 ≤ model a w := by
  have h : 0 < profilePsi w := by unfold profilePsi; positivity
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
  unfold weight
  split_ifs <;> positivity

private lemma bounded (m : ℕ) :
    ∃ B : ℝ, ∀ a : Fin (2*m) → ℕ, (∀ i, a i ≤ 2) → (∫ w, model a w ∂omegaMeasure) ≤ B := by
  let H (a : Fin (2*m) → Fin 3) := ∫ w, model (fun i => (a i).val) w ∂omegaMeasure
  obtain ⟨B,hB⟩ := (Set.finite_range H).bddAbove
  exact ⟨B,fun a ha => hB (Set.mem_range_self (f := H) (fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩))⟩

private lemma pair_sum (a : Fin (2*m) → ℕ) :
    (∑ j, (a (even j) + a (odd j))) = ∑ i, a i := by
  have h := Auxiliary170.prod_pairs (fun i => Multiplicative.ofAdd (a i))
  simpa using (congrArg Multiplicative.toAdd h).symm

private lemma recombine (a : Fin (2*m) → ℕ) :
    degrees (a ∘ even) (a ∘ odd) = a := by
  funext i
  unfold degrees
  simp only [ContactGraph.cycle, beq_iff_eq, Function.comp_apply]
  split_ifs <;> congr 1 <;> apply Fin.ext <;> simp only [even,odd,half] <;> omega

end
end Auxiliary662

open Auxiliary662

end Z6
