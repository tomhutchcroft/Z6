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
import Z6.Proofs.IseRandomMeasureExists
import Z6.ISE.ISEUnique

/-!
# Proof of `Z6.ise_existsUnique`

This module proves existence and uniqueness of the law of ISE by combining the results
imported above. The public statement is `Z6.ise_existsUnique` in `Z6.Statements`.
-/

public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Z6
namespace MainResults

/-- Well-definedness of the law of ISE. -/
theorem ise_existsUnique :
    ∃! P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P := by
  obtain ⟨P, hP⟩ := Z6.ise_random_measure_exists
  exact ⟨P, hP, fun Q hQ => Z6.isISELaw_unique Q P hQ hP⟩

end MainResults
end Z6

end
