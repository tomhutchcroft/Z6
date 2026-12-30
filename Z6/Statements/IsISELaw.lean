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
public import Z6.Statements.ISEMomentTransform

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Z6

/-- `P` is the law of unit-mass integrated super-Brownian excursion in `ℝ⁶`, characterized by its
moment measures. -/
def IsISELaw (P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)))) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ q : ℕ, 1 ≤ q → ∀ k : Fin q → EuclideanSpace ℝ (Fin 6),
      ∫ m, ∏ i, charFun (m : Measure (EuclideanSpace ℝ (Fin 6))) (k i) ∂P =
        (iseMomentTransform q k : ℂ)

end Z6

end
