module

public import Z6.TwoPoint.Defs
public import Z6.Concentration.TreeConsumersAux
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureDistinctSeedMeanMassAux
public import Z6.Proofs.LastVisitPairDeletionBoundAux
public import Z6.Proofs.PivotalShortStretchBoundAux
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TwoPointDerivPivotalAux

/-!
# Library facts used by several files, under permanent names

The library proves these facts in numbered `Auxiliary` namespaces. They are given stable names here,
so that the files do not depend on the numbering.
-/

public section

namespace Z6.TwoPoint

/-- Below criticality almost surely all clusters are finite. -/
alias ae_all_clusters_finite := Auxiliary45.ae_all_clusters_finite

/-- The contact between two sets is invariant under translation. -/
alias mergeRate_shift := Auxiliary45.mergeRate_shift

/-- The contact between two sets is symmetric. -/
alias mergeRate_symm := Auxiliary45.mergeRate_symm

/-- The mean size of a cluster off a finite set is at most the susceptibility. -/
alias offMoment_one_le_susceptibility := Auxiliary45.offMoment_one_le_susceptibility

/-- The rate `G` is positive below criticality. -/
alias flowG_pos := Auxiliary243.flowG_pos

/-- An event decided by the bonds touching a finite set is independent of the exterior. -/
alias condition_exterior := Auxiliary108.condition_exterior

/-- The cluster off a finite set is a measurable function of the configuration. -/
alias measurable_clusterOff := Auxiliary108.measurable_clusterOff'

/-- Deleting nothing changes nothing. -/
alias closeAt_empty := Auxiliary18.closeAt_empty

/-- The cluster off the empty set is the cluster. -/
theorem clusterOff_empty (ω : Config) (x : Pt) : clusterOff ∅ ω x = cluster ω x := by
  rw [clusterOff_of_notMem (Finset.notMem_empty x), closeAt_empty]

/-- The probability that a given bond is open. -/
alias measure_bond_open := Auxiliary227.measure_bond_open

/-- Superposition of independent configurations adds intensities. -/
alias superposition_law := Auxiliary59.superposition_law

/-- The two-point function increases with the intensity. -/
alias twoPoint_mono_intensity := Auxiliary817.twoPoint_mono_intensity

end Z6.TwoPoint
end
