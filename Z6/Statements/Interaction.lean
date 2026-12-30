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

/-- The interaction `J(x) = D_L⁻¹ 1{0 < ‖x‖_∞ ≤ L}` with `D_L = (2L+1)⁶ - 1`. -/
noncomputable def interaction (L : ℕ) (x : Fin 6 → ℤ) : ℝ :=
  if x ≠ 0 ∧ ∀ i, |x i| ≤ (L : ℤ) then (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ)⁻¹ else 0

end Z6

end
