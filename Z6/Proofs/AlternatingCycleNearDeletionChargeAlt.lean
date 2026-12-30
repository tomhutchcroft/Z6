module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.External.Russo
public import Z6.Defs.Sec8
public import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
public import Z6.Proofs.AlternatingCycleNearDeletionCharge
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.CommonBoundaryWeightForm

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace AlternatingCycleNearDeletionChargeAlt2
open Auxiliary1292
noncomputable section

theorem evenUnion_image (g : ContactGraph) (z : Fin 6 → ℤ) (A : Tup g) :
    g.evenUnion (fun i => (A i).image (· + z)) = (g.evenUnion A).image (· + z) := by
  unfold ContactGraph.evenUnion
  exact Finset.biUnion_image.symm

theorem cost_shift (m : ℝ) (A : Finset X) (x : X) (S : Set X) (z : X) :
    cost m (A.image (· + z)) (x + z) ((· + z) '' S) = cost m A x S := by
  have hinj : Function.Injective (fun y : X => y + z) := add_left_injective (a := z)
  have hc : (A.image (· + z)).card = A.card := Finset.card_image_of_injective _ hinj
  have hg : gap (A.image (· + z)) ((· + z) '' S) = gap A S := by
    unfold gap
    rw [Finset.coe_image, ← Set.image_sdiff hinj]
    rw [hinj.encard_image]
  have hm : x + z ∈ (· + z) '' S ↔ x ∈ S := hinj.mem_set_image
  unfold cost frac
  rw [hg, hc, hm]

theorem test_shift (m : ℝ) (z : X) (η : Auxiliary1292.Odd → Conf) (A : Tup p) (ℓ : Lab p) :
    test m η A ℓ = test m (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
      (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) := by
  unfold test
  rw [evenUnion_image p, Auxiliary227.clusterOff_shiftConfig, cost_shift]

end
end AlternatingCycleNearDeletionChargeAlt2
end Z6
