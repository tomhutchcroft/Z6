module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.ENatENNReal
public import Z6.Statements.Bond
public import Z6.Statements.Interaction

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6

/-- Bernoulli bond percolation at intensity `β`: bonds are independent and `{x, y}` is open
(`true`) with probability `1 - exp (-β J(y - x))`. -/
noncomputable def percolationMeasure (L : ℕ) (β : ℝ≥0) : Measure (Bond → Bool) :=
  Measure.infinitePi fun e : Bond =>
    ProbabilityTheory.bernoulliMeasure true false
      ⟨1 - Real.exp (-((β : ℝ) * Sym2.lift ⟨fun x y => interaction L (y - x), fun x y => by
          show interaction L (y - x) = interaction L (x - y)
          rw [← neg_sub y x]
          simp only [interaction, ne_eq, neg_eq_zero, Pi.neg_apply, abs_neg]⟩ e.1)),
        by
          rcases e with ⟨e, -⟩
          induction e using Sym2.ind with
          | _ x y =>
            simp only [Sym2.lift_mk, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
            unfold interaction
            split_ifs <;> positivity,
        sub_le_self _ (Real.exp_pos _).le⟩

end Z6

end
