module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux4
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux6
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

/-! # The odd leaf removed: the first reduction -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

theorem sum_cJP {X : Type*} (c P : ℝ≥0∞) (J : X → ℝ≥0∞) (T : ℝ≥0∞) (h : ∑' x, J x ≤ T) :
    ∑' x, c * (J x * P) ≤ c * (T * P) := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  gcongr

/-- First reduction of the odd leaf: the leaf marks are summed out. -/
theorem leaf_odd_reduce {L : ℕ} {β : ℝ≥0}
    (s u : ℕ) (hu : u + s ≤ s + 1) (Γ : ℝ) (b : Bool)
    (embed : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n →
      Fin (ContactGraph.path (s + 1) b).n)
    (hembed : ∀ i, (embed i).val = u + i.val)
    (edge : Fin (ContactGraph.path s ((u % 2 == 1) != b)).m →
      Fin (ContactGraph.path (s + 1) b).m)
    (hedge : ∀ e, (edge e).val = u + e.val)
    (r : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n)
    (a : Fin (ContactGraph.path (s + 1) b).n → ℕ)
    (aQ : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → ℕ)
    (hz : ∀ i, i ∉ Set.range embed → a i = 0) (ha : ∀ j, a (embed j) = aQ j)
    (test : LabelledTest (ContactGraph.path s ((u % 2 == 1) != b)) aQ)
    (htI : Auxiliary164.Ex.Internal test)
    (hleaf : (ContactGraph.path (s + 1) b).odd (leafPos s u b) = true)
    (capP : (Fin (ContactGraph.path (s + 1) b).n → Finset (Fin 6 → ℤ)) → Prop)
    [DecidablePred capP]
    (capQ : (Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → Finset (Fin 6 → ℤ)) → Prop)
    [DecidablePred capQ]
    (hcapP : ∀ A, capP A → capQ (A ∘ embed)) :
    exposureSum L β (ContactGraph.path (s + 1) b) (embed r)
        (Auxiliary164.joLaw _) (Auxiliary164.joEta _) a
        (withCutoff L β _ a Γ fun η A ℓ v =>
          if capP A then
            test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
              (fun j t => v (embed j) (Fin.cast (ha j).symm t)) else 0) ≤
      ∑' t : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n →
          Finset (Fin 6 → ℤ) × Finset Bond, ∑' D : Finset (Fin 6 → ℤ),
        mergeRate L ((t (nbQ s u b)).1 : Set (Fin 6 → ℤ)) (D : Set (Fin 6 → ℤ)) *
          (((if flowLambda L β ^ Γ ≤ normalizedVolume L β D then 1 else 0) *
            (if capQ (fun i => (t i).1) then 1 else 0)) *
            Auxiliary164.Ex.coeff L r (withCutoff L β (ContactGraph.path s ((u % 2 == 1) != b)) aQ Γ test)
              (fun i => (t i).1) (fun i => (t i).2)) *
        ((if Disjoint D ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (fun i => (t i).1))
          then percolationMeasure L β (Auxiliary164.Ex.joint (ContactGraph.path s ((u % 2 == 1) != b))
              univ (fun i => (t i).1) (fun i => (t i).2)) *
            Auxiliary93.shapeProb L β
              ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (fun i => (t i).1)) D
          else 0) *
          ∏ j, if (ContactGraph.path s ((u % 2 == 1) != b)).odd j = false then
            percolationMeasure L β (Auxiliary164.Ex.cell (univ \
              (((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (fun i => (t i).1) ∪ D :
                Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))) (t j).1 (t j).2) else 1) := by
  have hFI := Auxiliary164.withCutoff_internal L β (ContactGraph.path (s + 1) b) a Γ _
    (lifted_internal s u b embed edge a aQ ha test htI capP)
  refine (Auxiliary164.jo_expand L β _ (embed r) a _ hFI).trans_le ?_
  simp only [Auxiliary2412.lawMeasure_atom]
  rw [Auxiliary2412.tsum_tuple]
  let K := fun (y : Finset (Fin 6 → ℤ) × Finset Bond)
      (t : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    mergeRate L ((t (nbQ s u b)).1 : Set (Fin 6 → ℤ)) (y.1 : Set (Fin 6 → ℤ)) *
      (((if flowLambda L β ^ Γ ≤ normalizedVolume L β y.1 then 1 else 0) *
        (if capQ (fun i => (t i).1) then 1 else 0)) *
        Auxiliary164.Ex.coeff L r (withCutoff L β (ContactGraph.path s ((u % 2 == 1) != b)) aQ Γ test)
          (fun i => (t i).1) (fun i => (t i).2)) *
    ((if Disjoint y.1 ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (fun i => (t i).1))
      then percolationMeasure L β (Auxiliary164.Ex.joint (ContactGraph.path s ((u % 2 == 1) != b))
          univ (fun i => (t i).1) (fun i => (t i).2) ∩ Auxiliary164.Ex.cell univ y.1 y.2)
      else 0) *
      ∏ j, if (ContactGraph.path s ((u % 2 == 1) != b)).odd j = false then
        percolationMeasure L β (Auxiliary164.Ex.cell (univ \
          (((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (fun i => (t i).1) ∪ y.1 :
            Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))) (t j).1 (t j).2) else 1)
  have key (t : Fin (ContactGraph.path (s + 1) b).n → Finset (Fin 6 → ℤ) × Finset Bond) :
      Auxiliary164.Ex.coeff L (embed r)
          (withCutoff L β (ContactGraph.path (s + 1) b) a Γ fun η A ℓ v =>
            if capP A then test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
              (fun j t => v (embed j) (Fin.cast (ha j).symm t)) else 0)
          (fun i => (t i).1) (fun i => (t i).2) *
        (percolationMeasure L β (Auxiliary164.Ex.joint (ContactGraph.path (s + 1) b) univ
            (fun i => (t i).1) (fun i => (t i).2)) *
          ∏ i, if (ContactGraph.path (s + 1) b).odd i = false then
            percolationMeasure L β (Auxiliary164.Ex.cell (univ \
              ((ContactGraph.path (s + 1) b).oddUnion (fun i => (t i).1) : Set (Fin 6 → ℤ)))
              (t i).1 (t i).2) else 1) ≤ K (t (leafPos s u b)) (t ∘ embed) := by
    have h1 := coeff_le s u b hu embed hembed edge hedge L β Γ r a aQ hz ha test capP
      (fun i => (t i).1) (fun i => (t i).2)
    have hm := leaf_merge s u b hu embed hembed L (fun i => (t i).1)
    rw [hm] at h1
    have hj := joint_odd_leaf s u b hu embed hembed L β hleaf (fun i => (t i).1)
      (fun i => (t i).2)
    have he := ev_split_odd_leaf s u b hu embed hembed L β hleaf (fun i => (t i).1)
      (fun i => (t i).2)
    rw [he]
    have hc : (if capP (fun i => (t i).1) then (1 : ℝ≥0∞) else 0) ≤
        if capQ (fun i => ((t ∘ embed) i).1) then 1 else 0 := by
      by_cases hp : capP (fun i => (t i).1)
      · have hq : capQ fun i => ((t ∘ embed) i).1 := hcapP _ hp
        rw [ite_eq_left hp, ite_eq_left hq]
      · rw [ite_eq_right hp]
        exact zero_le
    refine (mul_le_mul' h1 (mul_le_mul' hj le_rfl)).trans ?_
    simp only [K, Function.comp_apply]
    gcongr
    all_goals first | exact hc | exact le_rfl
  refine (tsum_le_tsum key).trans ?_
  refine (split_coord embed (leafPos s u b) (leaf_cover s u b hu embed hembed) K).trans ?_
  rw [tsum_comm]
  refine tsum_le_tsum fun t => ?_
  rw [tsum_prod (f := fun D BD => K (D, BD) t)]
  refine tsum_le_tsum fun D => ?_
  dsimp only [K]
  convert sum_cJP (J := fun BD =>
    if Disjoint D ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (fun i => (t i).1))
      then percolationMeasure L β (Auxiliary164.Ex.joint (ContactGraph.path s ((u % 2 == 1) != b))
          univ (fun i => (t i).1) (fun i => (t i).2) ∩ Auxiliary164.Ex.cell univ D BD)
      else 0) _ _ _ ?_
  all_goals try rfl
  split_ifs with hd
  · exact leaf_odd_sum L β _ (fun i => (t i).1) (fun i => (t i).2) D hd
  · simp

end OddFirstPathSingleLeafBound
end V2
end Z6
