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
public import Z6.Statements.PercolationMeasure
public import Z6.Statements.Cluster

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6

/-- The susceptibility `χ = 𝔼_β |K|`, where `K` is the cluster of the origin. -/
noncomputable def susceptibility (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β

end Z6

end
