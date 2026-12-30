module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec6
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import all Z6.Proofs.PairForcingControlsVarianceDeletionTerms
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.TripleContactPairMoments

/-! # Finite sum of the path error pair tests -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace FiniteDeficitPathPairTestSumAlt

private abbrev Site := Fin 6 → ℤ
-- Pair additivity with the normalization used by the tests.
private theorem lift_abs_sq (f : Finset Site → ℝ) (A : Set Site) :
    finLift (fun F => ENNReal.ofReal |f F|) A ^ 2 =
      finLift (fun F => ENNReal.ofReal (f F ^ 2)) A := by
  by_cases hA : A.Finite
  · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
    simp only [finLift_coe, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · simp [finLift, hA]

private theorem order_one_or_two (p : Fin 2) : p.val + 1 = 1 ∨ p.val + 1 = 2 := by
  have := p.isLt
  omega

end FiniteDeficitPathPairTestSumAlt

end Z6
