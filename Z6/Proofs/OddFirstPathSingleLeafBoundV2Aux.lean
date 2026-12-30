module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.OddFirstDistinctGraphComparisonC21Aux
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux2
public import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! The independence of the odd leaf from the retained odd clusters, and the mass transport of the
root. -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

/-- An odd leaf `D`, a cluster of the shared configuration disjoint from the retained odd union `U`,
costs at most the probability that `D` is a cluster off `U`. -/
theorem odd_leaf_factor (L : ℕ) (β : ℝ≥0) (U D : Finset (Fin 6 → ℤ)) (J : Set (Bond → Bool))
    (hJ : MeasurableSet J)
    (hdet : ∀ ω ω' : Bond → Bool, (∀ e : Bond, (∃ a ∈ U, a ∈ e.1) → ω e = ω' e) →
      (ω ∈ J ↔ ω' ∈ J))
    (hcl : ∀ ω ∈ J, ∀ y ∈ U, cluster ω y ⊆ U) (hD : Disjoint D U) :
    percolationMeasure L β (J ∩ {ω | (D : Set (Fin 6 → ℤ)) ∈ clusters ω}) ≤
      percolationMeasure L β J * Auxiliary93.shapeProb L β U D := by
  have hX := Auxiliary45.measurableSet_mem_clustersOff U (D : Set (Fin 6 → ℤ))
  calc _ ≤ percolationMeasure L β
        (J ∩ closeAt U ⁻¹' {ω | (D : Set (Fin 6 → ℤ)) ∈ clustersOff U ω}) := by
        apply measure_mono
        rintro ω ⟨hω, x, hx⟩
        refine ⟨hω, ?_⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Auxiliary45.clustersOff_closeAt]
        have hxD : x ∈ (D : Set (Fin 6 → ℤ)) := hx ▸ mem_cluster_self ω x
        have hxU : x ∉ U := Finset.disjoint_left.mp hD hxD
        exact ⟨x, hxU, by rw [Auxiliary2412.cluster_closeAt_eq (hcl ω hω) hxU, hx]⟩
    _ = _ := by
        rw [Auxiliary2412.indep_inter L β U hJ hX hdet]
        congr 1
        unfold Auxiliary93.shapeProb
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Auxiliary45.clustersOff_closeAt]

open Auxiliary2984.AlternatingCycleLocalPathTestBound in
theorem oddUnion_shA (g : ContactGraph) (z : Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    g.oddUnion (shA z A) = (g.oddUnion A).image (· + z) := by
  ext x
  simp only [ContactGraph.oddUnion, shA, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, y, hy, rfl⟩
    exact ⟨y, ⟨j, hj, hy⟩, rfl⟩
  · rintro ⟨y, ⟨j, hj, hy⟩, rfl⟩
    exact ⟨j, hj, y, hy, rfl⟩

open Auxiliary2984.AlternatingCycleLocalPathTestBound in
/-- **Re-rooting the odd-first exposure sum** by mass transport, for a jointly translation-invariant
test. -/
theorem jo_reroot (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ)
    (F : LabelledTest g a)
    (hF : ∀ z η A ℓ v, F (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = F η A ℓ v)
    (hFm : ∀ A ℓ v, Measurable fun η => F η A ℓ v)
    (hinc : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) (r s : Fin g.n) :
    exposureSum L β g r (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a F =
      exposureSum L β g s (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a F := by
  have shift_inj (z : Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ)) (i j : Fin g.n) :
      shA z A i = shA z A j ↔ A i = A j :=
    (Finset.image_injective (add_left_injective z)).eq_iff
  have hJ (z : Fin 6 → ℤ) (ω : Option (Fin g.n) → Bond → Bool)
      (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      Auxiliary164.joLaw g (shW z ω) (shA z A) ↔ Auxiliary164.joLaw g ω A := by
    simp only [Auxiliary164.joLaw, shift_inj, oddUnion_shA, shW]
    simp only [shA, mem_clusters_shift, mem_clustersOff_shift]
  have hη (z : Fin 6 → ℤ) (ω : Option (Fin g.n) → Bond → Bool)
      (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      Auxiliary164.joEta g (shW z ω) (shA z A) = shW z (Auxiliary164.joEta g ω A) := by
    funext i
    cases h : g.odd i
    · simp only [Auxiliary164.joEta, h, Bool.false_eq_true, ite_false, shW, oddUnion_shA]
      exact closeAt_shift _ _ _
    · simp only [Auxiliary164.joEta, h, ite_true, shW]
  have hmη (A : Fin g.n → Finset (Fin 6 → ℤ)) : Measurable fun ω => Auxiliary164.joEta g ω A := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases h : g.odd i
    · simp only [Auxiliary164.joEta, h, Bool.false_eq_true, ite_false]
      exact (measurable_closeAt (g.oddUnion A)).comp (measurable_pi_apply (some i))
    · simpa only [Auxiliary164.joEta, h, ite_true] using
        (measurable_pi_apply (none : Option (Fin g.n)))
  have hw (A : Fin g.n → Finset (Fin 6 → ℤ)) :
      Measurable fun ω => labelledWeight L g a F (Auxiliary164.joEta g ω A) A := by
    unfold labelledWeight
    exact Measurable.tsum fun ℓ => Measurable.tsum fun v =>
      measurable_const.mul ((hFm A ℓ v).comp (hmη A))
  exact exposureSum_reroot L β g r s (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a F hJ hη hF
    Auxiliary457.meas_jo hw (fun i η' A hA => labelledWeight_eq_zero L g a F hinc i η' A hA)

theorem normalizedVolume_image (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    normalizedVolume L β ((A.image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) =
      normalizedVolume L β (A : Set (Fin 6 → ℤ)) := by
  simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ (add_left_injective z)]

open Auxiliary2984.AlternatingCycleLocalPathTestBound in
theorem cutoffWeight_shA (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (γ : ℝ) (z : Fin 6 → ℤ)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    cutoffWeight L β g γ (shA z A) = cutoffWeight L β g γ A := by
  unfold cutoffWeight
  simp only [shA, normalizedVolume_image]

open Auxiliary2984.AlternatingCycleLocalPathTestBound in
/-- The cutoff preserves joint translation invariance of a test. -/
theorem withCutoff_inv (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (F : LabelledTest g a)
    (hF : ∀ z η A ℓ v, F (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = F η A ℓ v) :
    ∀ z η A ℓ v, withCutoff L β g a γ F (shW z η) (shA z A)
      (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun i s => v i s + z) =
        withCutoff L β g a γ F η A ℓ v := by
  intro z η A ℓ v
  simp only [withCutoff, cutoffWeight_shA, hF]

theorem withCutoff_measurable (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (F : LabelledTest g a) (hF : ∀ A ℓ v, Measurable fun η => F η A ℓ v) :
    ∀ A ℓ v, Measurable fun η => withCutoff L β g a γ F η A ℓ v :=
  fun A ℓ v => measurable_const.mul (hF A ℓ v)

/-- Every position of a path with at least one contact lies on a contact. -/
theorem path_inc (r : ℕ) (hr : 1 ≤ r) (b : Bool) :
    ∀ i, ∃ e, ((ContactGraph.path r b).ends e).1 = i ∨ ((ContactGraph.path r b).ends e).2 = i := by
  intro i
  have hi := i.isLt
  change i.val < r + 1 at hi
  by_cases h : i.val < r
  · exact ⟨⟨i.val, h⟩, Or.inl (Fin.ext rfl)⟩
  · refine ⟨⟨i.val - 1, by change i.val - 1 < r; omega⟩, Or.inr (Fin.ext ?_)⟩
    change i.val - 1 + 1 = i.val
    omega

/-- The masked test is measurable in the configurations. -/
theorem masked_measurable {g : ContactGraph} {a : Fin g.n → ℕ} (Φ : LabelledTest g a)
    (hΦ : ∀ A ℓ v, Measurable fun η => Φ η A ℓ v) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) :
    Measurable fun η : Fin g.n → Bond → Bool =>
      Φ (fun j e => if g.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v := by
  refine (hΦ A ℓ v).comp (measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun e => ?_)
  by_cases h : g.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j)
  · rw [show (fun η : Fin g.n → Bond → Bool => if g.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) = fun η => η j e from funext fun _ => ite_eq_left h]
    exact (measurable_pi_apply (X := fun _ : Bond => Bool) e).comp
      (measurable_pi_apply (X := fun _ : Fin g.n => Bond → Bool) j)
  · rw [show (fun η : Fin g.n → Bond → Bool => if g.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) = fun _ => false from funext fun _ => ite_eq_right h]
    exact measurable_const

end OddFirstPathSingleLeafBound
end V2
end Z6
