module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux3

/-! # Restoring the leaf in the other even domains -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

/-- Split a tuple sum at one coordinate. -/
theorem split_at {n : ℕ} {X : Type*} [Inhabited X] (k : Fin n)
    (Φ : X → (Fin n → X) → ℝ≥0∞) (hΦ : ∀ x y t, Φ x (Function.update t k y) = Φ x t) :
    ∑' t, Φ (t k) t = ∑' r : ({j // j ≠ k} → X), ∑' x,
      Φ x ((Equiv.piSplitAt k (fun _ : Fin n => X)).symm (default, r)) := by
  let e := Equiv.piSplitAt k (fun _ : Fin n => X)
  have hsymm (x : X) (r : {j // j ≠ k} → X) :
      e.symm (x, r) = Function.update (e.symm (default, r)) k x := by
    funext j
    by_cases hj : j = k
    · subst hj
      simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hj]
  have hk (x : X) (r : {j // j ≠ k} → X) : e.symm (x, r) k = x := by
    simp [e, Equiv.piSplitAt]
  rw [← e.symm.tsum_eq]
  rw [tsum_prod (f := fun x r => Φ (e.symm (x, r) k) (e.symm (x, r))), tsum_comm]
  refine tsum_congr fun r => tsum_congr fun x => ?_
  rw [hk, hsymm, hΦ]

/-- A tuple sum with a coordinate-invariant weight, split at one coordinate. -/
theorem split_key {n : ℕ} {X : Type*} [Inhabited X] (k : Fin n) (G : (Fin n → X) → ℝ≥0∞)
    (v : X → (Fin n → X) → ℝ≥0∞) (hv : ∀ x y t, v x (Function.update t k y) = v x t) :
    ∑' t, v (t k) t * G t = ∑' r : ({j // j ≠ k} → X), ∑' x,
      v x ((Equiv.piSplitAt k (fun _ : Fin n => X)).symm (default, r)) *
        G (Function.update ((Equiv.piSplitAt k (fun _ : Fin n => X)).symm (default, r)) k x) := by
  have := split_at k (fun x t => v x t * G (Function.update t k x)) (fun x y t => by
    simp only [hv, Function.update_idem])
  rw [← this]
  refine tsum_congr fun t => ?_
  rw [Function.update_eq_self]

/-- Replace the weight of one coordinate of a tuple sum; the weights may depend on the other
coordinates. -/
theorem replace_one {n : ℕ} {X : Type*} [Inhabited X] (k : Fin n)
    (w w' : X → (Fin n → X) → ℝ≥0∞)
    (hw : ∀ x y t, w x (Function.update t k y) = w x t)
    (hw' : ∀ x y t, w' x (Function.update t k y) = w' x t)
    (G : (Fin n → X) → ℝ≥0∞)
    (h : ∀ t, ∑' x, w x t * G (Function.update t k x) ≤
      ∑' x, w' x t * G (Function.update t k x)) :
    ∑' t, w (t k) t * G t ≤ ∑' t, w' (t k) t * G t := by
  rw [split_key k G w hw, split_key k G w' hw']
  exact tsum_le_tsum fun r => h _

/-- Replace the weights of a set of coordinates of a tuple sum, one at a time. -/
theorem replace_multi {n : ℕ} {X : Type*} [Inhabited X] (S : Finset (Fin n))
    (w w' : Fin n → X → (Fin n → X) → ℝ≥0∞)
    (hw : ∀ i x, ∀ k ∈ S, ∀ y t, w i x (Function.update t k y) = w i x t)
    (hw' : ∀ i x, ∀ k ∈ S, ∀ y t, w' i x (Function.update t k y) = w' i x t)
    (F : (Fin n → X) → ℝ≥0∞) (P : Fin n → (Fin n → X) → (X → ℝ≥0∞) → Prop)
    (hP : ∀ i ∈ S, ∀ t f, P i t f → ∑' x, w i x t * f x ≤ ∑' x, w' i x t * f x)
    (hc : ∀ i ∈ S, ∀ t (c : ℝ≥0∞) f, P i t f → P i t (fun x => c * f x))
    (hF : ∀ i ∈ S, ∀ t, P i t (fun x => F (Function.update t i x))) :
    ∑' t, (∏ i, w i (t i) t) * F t ≤
      ∑' t, (∏ i, if i ∈ S then w' i (t i) t else w i (t i) t) * F t := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hkS ih =>
    have ih' := ih (fun i x k hk => hw i x k (Finset.mem_insert_of_mem hk))
      (fun i x k hk => hw' i x k (Finset.mem_insert_of_mem hk))
      (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    refine ih'.trans ?_
    have hkk := Finset.mem_insert_self k S
    let W := fun (i : Fin n) (x : X) (t : Fin n → X) => if i ∈ S then w' i x t else w i x t
    have hW (i : Fin n) (x y : X) (t : Fin n → X) : W i x (Function.update t k y) = W i x t := by
      simp only [W]
      split_ifs
      · exact hw' i x k hkk y t
      · exact hw i x k hkk y t
    let G := fun t : Fin n → X => (∏ i ∈ Finset.univ.erase k, W i (t i) t) * F t
    have hl (t : Fin n → X) : (∏ i, (if i ∈ S then w' i (t i) t else w i (t i) t)) * F t =
        w k (t k) t * G t := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => W i (t i) t) (Finset.mem_univ k)]
      simp only [W, G, hkS, ite_false, mul_assoc]
    have hr (t : Fin n → X) :
        (∏ i, (if i ∈ insert k S then w' i (t i) t else w i (t i) t)) * F t =
          w' k (t k) t * G t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [Finset.mem_insert, true_or, ite_true, G, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      simp only [W, hik, false_or]
    simp only [hl, hr]
    refine replace_one k (w k) (w' k) (hw k · k hkk) (hw' k · k hkk) G fun t => ?_
    have hG (x : X) : G (Function.update t k x) =
        (∏ i ∈ Finset.univ.erase k, W i (t i) t) * F (Function.update t k x) := by
      simp only [G]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), hW]
    simp only [hG]
    exact hP k hkk t _ (hc k hkk t _ _ (hF k hkk t))

/-- Sum out the internal bonds of one coordinate on which the summand does not depend. -/
theorem collapse_one {n : ℕ} (k : Fin n)
    (w : Finset (Fin 6 → ℤ) × Finset Bond → (Fin n → Finset (Fin 6 → ℤ) × Finset Bond) → ℝ≥0∞)
    (hw : ∀ x y t, w x (Function.update t k y) = w x t)
    (G : (Fin n → Finset (Fin 6 → ℤ) × Finset Bond) → ℝ≥0∞)
    (hG : ∀ t A B, G (Function.update t k (A, B)) = G (Function.update t k (A, ∅))) :
    ∑' t, w (t k) t * G t =
      ∑' t, (if (t k).2 = ∅ then ∑' B, w ((t k).1, B) t else 0) * G t := by
  let v := fun (x : Finset (Fin 6 → ℤ) × Finset Bond) (t : Fin n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    if x.2 = ∅ then ∑' B, w (x.1, B) t else 0
  have hv : ∀ x y t, v x (Function.update t k y) = v x t := by
    intro x y t
    simp only [v, hw]
  rw [split_key k G w hw, split_key k G v hv]
  refine tsum_congr fun r => ?_
  generalize (Equiv.piSplitAt k (fun _ : Fin n => Finset (Fin 6 → ℤ) × Finset Bond)).symm
    (default, r) = t0
  rw [tsum_prod (f := fun A B => w (A, B) t0 * G (Function.update t0 k (A, B))),
    tsum_prod (f := fun A B => (if B = ∅ then ∑' B', w (A, B') t0 else 0) *
      G (Function.update t0 k (A, B)))]
  refine tsum_congr fun A => ?_
  simp only [hG t0 A]
  rw [ENNReal.tsum_mul_right, tsum_eq_single (∅ : Finset Bond)
    (f := fun B => (if B = ∅ then ∑' B', w (A, B') t0 else 0) *
      G (Function.update t0 k (A, ∅))) (fun B hB => by simp only [hB, ite_false, zero_mul])]
  simp only [ite_true]

/-- Restoring a set `D` in the domain of one even position: at a fixed contact label `x`, the position
selects at most one cluster, which grows when `D` is restored. -/
theorem restore_cells {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U D : Finset (Fin 6 → ℤ)) (f : Finset (Fin 6 → ℤ) × Finset Bond → ℝ≥0∞) (x : Fin 6 → ℤ)
    (hx : ∀ A B, x ∉ A → f (A, B) = 0)
    (hm : ∀ A A' B B', A ⊆ A' → f (A, B) ≤ f (A', B')) :
    ∑' y : Finset (Fin 6 → ℤ) × Finset Bond, percolationMeasure L β
        (Auxiliary164.Ex.cell (Set.univ \ ((U ∪ D : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))) y.1 y.2) * f y ≤
      ∑' y : Finset (Fin 6 → ℤ) × Finset Bond, percolationMeasure L β
        (Auxiliary164.Ex.cell (Set.univ \ (U : Set (Fin 6 → ℤ))) y.1 y.2) * f y := by
  have hB (A : Finset (Fin 6 → ℤ)) (B : Finset Bond) : f (A, B) = f (A, ∅) :=
    le_antisymm (hm A A B ∅ le_rfl) (hm A A ∅ B le_rfl)
  have hsum (V : Finset (Fin 6 → ℤ)) :
      ∑' y : Finset (Fin 6 → ℤ) × Finset Bond, percolationMeasure L β
        (Auxiliary164.Ex.cell (Set.univ \ (V : Set (Fin 6 → ℤ))) y.1 y.2) * f y =
      ∑' A, Auxiliary93.shapeProb L β V A * f (A, ∅) := by
    rw [tsum_prod (f := fun A B => percolationMeasure L β
        (Auxiliary164.Ex.cell (Set.univ \ (V : Set (Fin 6 → ℤ))) A B) * f (A, B))]
    refine tsum_congr fun A => ?_
    simp only [hB A]
    rw [ENNReal.tsum_mul_right, cells_sum_off]
  rw [hsum, hsum]
  exact restore_even hβ U D x (fun A => f (A, ∅)) (fun A hA => hx A ∅ hA)
    (fun A A' h => hm A A' ∅ ∅ h)

end OddFirstPathSingleLeafBound
end V2
end Z6
