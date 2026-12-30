module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvature
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvatureAux
import all Z6.Proofs.ClockStationaryProfileEquations
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.ClockRadialProfilePushforwardIntegral
import all Z6.Proofs.StoppedClockVolumeSourceExteriorMarkProfileAux
import all Z6.Proofs.StoppedClockScalarSourcesProfile
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficients
import all Z6.Proofs.ClockGeometricFiniteCut

/-!
# Exterior contribution to the stopped clock volume source

The seed carries no mark. After rerooting at the first exterior position, the double mark lies at
the last position. The finite cut and parity recursion leave one tested even cycle. The fixed-rank
laws control the polynomial, and the decorated law controls that last cycle. The stopped scale
estimates ensure positivity.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary685

noncomputable section

private lemma near_three {k : ℕ} (hm : 6 < 2*k) (e j : Fin (2*k))
    (h : (ContactGraph.cycle k).ends e = (⟨3, by change 3 < 2*k; omega⟩, j) ∨
      (ContactGraph.cycle k).ends e = (j, ⟨3, by change 3 < 2*k; omega⟩)) :
    j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by
  change (e, finRotate _ e) = (_, j) ∨ (e, finRotate _ e) = (j, _) at h
  have rot : (finRotate (2*k) e).val = (e.val+1) % (2*k) := by
    let _ := e.neZero
    rw [finRotate_apply, Fin.add_def]
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2*k)]
  rcases h with h | h
  · have h₁ := congrArg (fun p : Fin (2*k) × Fin (2*k) => p.1.val) h
    have h₂ := congrArg (fun p : Fin (2*k) × Fin (2*k) => p.2.val) h
    dsimp at h₁ h₂
    rw [h₁, Nat.mod_eq_of_lt (by omega)] at rot
    exact Or.inr (Or.inr (h₂.symm.trans rot))
  · have h₁ := congrArg (fun p : Fin (2*k) × Fin (2*k) => p.1.val) h
    have h₂ := congrArg (fun p : Fin (2*k) × Fin (2*k) => p.2.val) h
    dsimp at h₁ h₂
    have hc := e.isLt
    have hs : e.val+1 < 2*k := by
      by_contra! ht
      have he : e.val+1 = 2*k := by omega
      rw [he, Nat.mod_self] at rot
      omega
    rw [Nat.mod_eq_of_lt hs] at rot
    omega

end
end Auxiliary685

open Auxiliary685

end Z6
