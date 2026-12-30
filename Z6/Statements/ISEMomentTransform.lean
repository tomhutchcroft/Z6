module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Z6.Statements.CriticalIntensity
public import Z6.Statements.Susceptibility
public import Z6.Statements.VolumeSecondMoment
public import Z6.Statements.SpatialSecondMoment
public import Z6.Statements.BinaryHierarchies

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Z6

/-- For `q ≥ 1`, the Fourier transform of the `q`th moment measure of unit-mass ISE in `ℝ⁶`: on each
shape the
`2q - 1` edge lengths of the reduced continuum tree have density `s e^{-s²/2}`, `s = ∑ ℓ_e`
(eq:crt-density), and an edge of length `ℓ` carries a Gaussian displacement of covariance
`(ℓ/6) I₆`. -/
noncomputable def iseMomentTransform (q : ℕ) (k : Fin q → EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ∑ H ∈ binaryHierarchies q,
    ∫ ℓ in Set.pi Set.univ (fun _ : H => Set.Ioi (0 : ℝ)),
      (∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2) *
        ∏ A : H, Real.exp (-(ℓ A) * ‖∑ i ∈ (A : Finset (Fin q)), k i‖ ^ 2 / 12)

end Z6

end
