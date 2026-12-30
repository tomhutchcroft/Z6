module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Proofs.VolumeBiasedClusterLawsAndMeansTight

/-!
# Fourier profile of the genuine cycle at the top rank

Resolve both volume labels, compare each positive part and its complement by the catalogue, then
apply the untested specialization of the two-frequency trace.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2975.GenuineCycleTopRankFourierProfile
noncomputable section

abbrev X := Fin 6 → ℤ
variable {m : ℕ} [NeZero m] {i : Fin (2*m)} {L : ℕ} {β : ℝ≥0}

abbrev Tuple (m : ℕ) := Fin (2*m) → Finset X

def occ (A : Tuple m) : Set (Bond → Bool) :=
  {ω | ((∀ j, (A j : Set X) ∈ clusters ω) ∧ Function.Injective A) ∧ (0 : X) ∈ A 0}

lemma meas_occ (A : Tuple m) : MeasurableSet (occ A) := by
  have hm (B : Set X) : MeasurableSet {ω : Bond → Bool | B ∈ clusters ω} := by
    change MeasurableSet {ω : Bond → Bool | ∃ x, cluster ω x = B}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B
  unfold occ
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  exact ((MeasurableSet.iInter fun j => hm _).inter (MeasurableSet.const _)).inter
    (MeasurableSet.const _)

abbrev S (m : ℕ) [NeZero m] (ω : Bond → Bool) := {A : Tuple m // ω ∈ occ A}

lemma occ_iff (ω : Bond → Bool) (A : Tuple m) :
    ω ∈ occ A ↔ (fun j => (A j : Set X)) ∈ cycleTuples (2*m) ω (cluster ω 0) := by
  constructor
  · rintro ⟨⟨h,hinj⟩,h0⟩
    obtain ⟨x, hx⟩ := h 0
    have h0' : (0 : X) ∈ cluster ω x := hx ▸ (Finset.mem_coe.mpr h0)
    exact ⟨h, fun _ _ e => hinj (Finset.coe_inj.mp e), hx.symm.trans (cluster_eq_of_mem h0').symm⟩
  · rintro ⟨h, hinj, h0⟩
    change (A 0 : Set X) = cluster ω 0 at h0
    exact ⟨⟨h, fun _ _ e => hinj (congrArg (fun s : Finset X => (s : Set X)) e)⟩,
      Finset.mem_coe.mp (h0.symm ▸ mem_cluster_self ω 0)⟩

-- The same finite-cluster change of variables as in PhasedDeficitPathInnerDerivative.cbr.
def castTuple (m : ℕ) [NeZero m] (ω : Bond → Bool) (hw : ∀ x, (cluster ω x).Finite) :
    S m ω ≃ cycleTuples (2*m) ω (cluster ω 0) :=
  Equiv.ofBijective (fun A => ⟨fun j => (A.val j : Set X), (occ_iff ω A.val).mp A.2⟩) (by
    refine ⟨fun _ _ h => Subtype.ext (funext fun j =>
      Finset.coe_inj.mp (congrFun (congrArg Subtype.val h) j)), ?_⟩
    rintro ⟨A,hA⟩
    have hf (j) : (A j).Finite := by obtain ⟨x,hx⟩ := hA.1 j; rw [← hx]; exact hw x
    choose B hB using fun j => (hf j).exists_finset_coe
    exact ⟨⟨B, (occ_iff ω B).mpr (by rw [funext hB]; exact hA)⟩, Subtype.ext (funext hB)⟩)

-- Superadditivity of the lower integral suffices on the alternating side.
-- At frequency zero the positive trace estimate rules out infinite raw mass,
-- since its real value would then vanish.
end
end Auxiliary2975.GenuineCycleTopRankFourierProfile

open Auxiliary2975.GenuineCycleTopRankFourierProfile

end Z6
