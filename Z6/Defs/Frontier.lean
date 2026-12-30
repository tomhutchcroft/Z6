module

public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Algebra.Free

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

@[expose] public section

namespace Z6

/-- The weak-type quantity `K_p(f) = sup_(h>0) h m(|f| > h)^(1/p)`, used for the normability of weak
`L^p`. -/
noncomputable def weakK {X : Type*} [MeasurableSpace X] (m : Measure X) (p : ℝ) (f : X → ℝ) :
    ℝ≥0∞ :=
  ⨆ (h : ℝ) (_ : 0 < h), ENNReal.ofReal h * m {x | h < |f x|} ^ (1 / p)

/-- The weak norm `N_p(f) = sup_(0 < m(E) < ∞) m(E)^(-1/p') ∫_E |f| dm`, `1/p' = 1 - 1/p`, used for
the normability of weak `L^p`. -/
noncomputable def weakN {X : Type*} [MeasurableSpace X] (m : Measure X) (p : ℝ) (f : X → ℝ) :
    ℝ≥0∞ :=
  ⨆ (E : Set X) (_ : MeasurableSet E) (_ : 0 < m E) (_ : m E < ⊤),
    m E ^ (-(1 - 1 / p)) * ∫⁻ x in E, ‖f x‖ₑ ∂m

/-- Auxiliary for: ana:mixed-return#smoothing-kernel
The Euclidean frequency norm `|k|` on the torus, `k = 2πθ` with `θ` represented in `[-1/2, 1/2]⁶`
(`‖θ i‖` is the distance of the coordinate to `0` in `ℝ/ℤ`). -/
noncomputable def torusFreqNorm (θ : UnitAddTorus (Fin 6)) : ℝ :=
  2 * Real.pi * Real.sqrt (∑ i, ‖θ i‖ ^ 2)

/-- Auxiliary for: ana:tree-norms#fourier-tree-estimate
The branch transform of a binary tree: a leaf `i` has transform `E F_i`, a binary branch with
sub-branches `b₁, b₂` has transform `E (b₁ * b₂)` (convolution for the Haar probability measure of
the torus). -/
noncomputable def branchTransform {ι : Type*} (E : UnitAddTorus (Fin 6) → ℝ)
    (F : ι → UnitAddTorus (Fin 6) → ℝ) (T : FreeMagma ι) : UnitAddTorus (Fin 6) → ℝ :=
  FreeMagma.recOnMul T (fun i => E * F i)
    (fun _ _ b₁ b₂ => E * convolution b₁ b₂ (ContinuousLinearMap.mul ℝ ℝ) volume)

end Z6
