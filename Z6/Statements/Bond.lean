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

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6

/-- Bonds of the complete graph on `ℤ⁶`: unordered pairs `{x, y}` of distinct sites. -/
abbrev Bond : Type := {e : Sym2 (Fin 6 → ℤ) // ¬ e.IsDiag}

end Z6

end
