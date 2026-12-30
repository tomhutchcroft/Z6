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
public import Z6.Statements.Susceptibility

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6

/-- The critical intensity `β_c(L) = sup {β ≥ 0: χ(β) < ∞}`. -/
noncomputable def criticalIntensity (L : ℕ) : ℝ≥0∞ :=
  ⨆ (β : ℝ≥0) (_ : susceptibility L β < ⊤), (β : ℝ≥0∞)

end Z6

end
