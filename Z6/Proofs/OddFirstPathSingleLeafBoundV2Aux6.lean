module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux5
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3

/-! # The odd leaf for the guarded single leaf removal -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

section Setup

variable (s u : ℕ) (b : Bool) (hu : u + s ≤ s + 1)
  (embed : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → Fin (ContactGraph.path (s + 1) b).n)
  (hembed : ∀ i, (embed i).val = u + i.val)

include hu hembed in
/-- With an odd leaf, the odd cluster event splits into the retained odd clusters and the leaf,
which is disjoint from them. -/
theorem joint_odd_leaf (L : ℕ) (β : ℝ≥0)
    (hl : (ContactGraph.path (s + 1) b).odd (leafPos s u b) = true)
    (A : Auxiliary164.Ex.Shapes (ContactGraph.path (s + 1) b))
    (B : Auxiliary164.Ex.Marks (ContactGraph.path (s + 1) b)) :
    percolationMeasure L β (Auxiliary164.Ex.joint (ContactGraph.path (s + 1) b) Set.univ A B) ≤
      if Disjoint (A (leafPos s u b))
          ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (A ∘ embed)) then
        percolationMeasure L β
          (Auxiliary164.Ex.joint (ContactGraph.path s ((u % 2 == 1) != b)) Set.univ (A ∘ embed) (B ∘ embed) ∩
            Auxiliary164.Ex.cell Set.univ (A (leafPos s u b)) (B (leafPos s u b)))
      else 0 := by
  have hpar := par_embed s u b hu embed hembed
  have hinj := embed_injective s u b embed hembed
  have hnm := leaf_not_mem s u b hu embed hembed
  split_ifs with hd
  · apply measure_mono
    intro ω hω
    simp only [Auxiliary164.Ex.joint, Set.mem_ofPred_eq, Auxiliary164.Ex.inj, Auxiliary2412.mem_parity] at hω
    obtain ⟨h1, h2⟩ := hω
    refine ⟨?_, h2 _ hl⟩
    simp only [Auxiliary164.Ex.joint, Set.mem_ofPred_eq, Auxiliary164.Ex.inj, Auxiliary2412.mem_parity,
      Function.comp_apply]
    refine ⟨fun i j hi hj he => hinj (h1 _ _ ((hpar i).symm.trans hi) ((hpar j).symm.trans hj) he),
      fun j hj => h2 _ ((hpar j).symm.trans hj)⟩
  · have hempty : Auxiliary164.Ex.joint (ContactGraph.path (s + 1) b) Set.univ A B = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      simp only [Auxiliary164.Ex.joint, Set.mem_ofPred_eq, Auxiliary164.Ex.inj, Auxiliary2412.mem_parity] at hω
      obtain ⟨h1, h2⟩ := hω
      apply hd
      rw [Finset.disjoint_left]
      intro x hx hxU
      obtain ⟨j, hj, hxj⟩ := Auxiliary2412.mem_oddUnion.1 hxU
      simp only [Function.comp_apply] at hxj
      have c1 := ((Auxiliary2412.mem_cell_univ _ _ _).1 (h2 _ hl)).1
      have c2 := ((Auxiliary2412.mem_cell_univ _ _ _).1 (h2 (embed j) ((hpar j).symm.trans hj))).1
      have e1 : cluster ω x = (A (leafPos s u b) : Set (Fin 6 → ℤ)) := by
        have : x ∈ cluster ω (Auxiliary164.Ex.pick (A (leafPos s u b))) := by rw [c1]; exact hx
        rw [cluster_eq_of_mem this, c1]
      have e2 : cluster ω x = (A (embed j) : Set (Fin 6 → ℤ)) := by
        have : x ∈ cluster ω (Auxiliary164.Ex.pick (A (embed j))) := by rw [c2]; exact hxj
        rw [cluster_eq_of_mem this, c2]
      have heq : A (leafPos s u b) = A (embed j) := Finset.coe_injective (e1.symm.trans e2)
      exact hnm ⟨j, (h1 _ _ hl ((hpar j).symm.trans hj) heq).symm⟩
    rw [hempty, measure_empty]

include hu hembed in
/-- With an odd leaf, the even factors are those of the subpath with the leaf deleted. -/
theorem ev_split_odd_leaf (L : ℕ) (β : ℝ≥0)
    (hl : (ContactGraph.path (s + 1) b).odd (leafPos s u b) = true)
    (A : Auxiliary164.Ex.Shapes (ContactGraph.path (s + 1) b))
    (B : Auxiliary164.Ex.Marks (ContactGraph.path (s + 1) b)) :
    (∏ i, if (ContactGraph.path (s + 1) b).odd i = false then percolationMeasure L β
        (Auxiliary164.Ex.cell (Set.univ \ ((ContactGraph.path (s + 1) b).oddUnion A : Set (Fin 6 → ℤ)))
          (A i) (B i)) else 1) =
      ∏ j, if (ContactGraph.path s ((u % 2 == 1) != b)).odd j = false then percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ (((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion
            (A ∘ embed) ∪ A (leafPos s u b) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)))
            ((A ∘ embed) j) ((B ∘ embed) j)) else 1 := by
  have hU : (ContactGraph.path (s + 1) b).oddUnion A =
      (ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (A ∘ embed) ∪ A (leafPos s u b) := by
    rw [oddUnion_split s u b hu embed hembed, hl]
    simp
  rw [split_prod embed (leafPos s u b) (embed_injective s u b embed hembed)
    (leaf_not_mem s u b hu embed hembed) (leaf_cover s u b hu embed hembed), hU]
  simp only [hl, Bool.true_eq_false, ite_false, one_mul, par_embed s u b hu embed hembed,
    Function.comp_apply]

end Setup

/-- Given the retained odd clusters, summing the odd leaf cell over its internal bonds costs at most
the probability that the leaf is a cluster off their union. -/
theorem leaf_odd_sum (L : ℕ) (β : ℝ≥0) (q : ContactGraph) (A : Auxiliary164.Ex.Shapes q)
    (B : Auxiliary164.Ex.Marks q) (D : Finset (Fin 6 → ℤ)) (hd : Disjoint D (q.oddUnion A)) :
    ∑' BD : Finset Bond, percolationMeasure L β
        (Auxiliary164.Ex.joint q Set.univ A B ∩ Auxiliary164.Ex.cell Set.univ D BD) ≤
      percolationMeasure L β (Auxiliary164.Ex.joint q Set.univ A B) * Auxiliary93.shapeProb L β (q.oddUnion A) D := by
  rw [cells_sum L β _ (Auxiliary2412.meas_joint q Set.univ A B)]
  have hs : {ω | Auxiliary164.Ex.hit Set.univ D ω} = {ω | (D : Set (Fin 6 → ℤ)) ∈ clusters ω} := by
    ext ω
    exact Auxiliary164.Ex.hit_all D ω
  rw [hs]
  exact odd_leaf_factor L β (q.oddUnion A) D _ (Auxiliary2412.meas_joint q Set.univ A B)
    (fun ω ω' h => Auxiliary2412.joint_det A B ω ω' h) (fun ω hω => Auxiliary2412.joint_closed hω) hd

end OddFirstPathSingleLeafBound
end V2
end Z6
