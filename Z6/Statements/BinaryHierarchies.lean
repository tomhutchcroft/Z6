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

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Z6

/-- Leaf-labelled rooted binary shapes with `q` labelled leaves, each encoded by its family of
leaf sets: one member per edge, namely the set of labelled leaves below that edge (the root
edge carries all `q` leaves). -/
noncomputable def binaryHierarchies (q : ℕ) : Finset (Finset (Finset (Fin q))) :=
  open Classical in
  Finset.univ.filter fun H =>
    (∀ i : Fin q, {i} ∈ H) ∧ Finset.univ ∈ H ∧ (∀ A ∈ H, A.Nonempty) ∧
      (∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧ H.card = 2 * q - 1

end Z6

end
