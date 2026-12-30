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
public import Z6.Statements.IsISELaw
import Z6.MainResults.ISEExistsUnique

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Z6

/-- Well-definedness of the law of ISE. -/
theorem ise_existsUnique :
    ∃! P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P :=
  by exact Z6.MainResults.ise_existsUnique

end Z6

end
