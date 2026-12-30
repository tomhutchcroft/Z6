module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Covariance of the even-neighbour exposure law

Translation covariance of the law, the effective configurations and the measurability needed to
re-root the exposure measure `I^e` by mass transport.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
namespace Z6
namespace Auxiliary2976.AlternatingCycleLocalPathTestBound

theorem closeAt_shift (U : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    closeAt (U.image (· + z)) (shiftConfig z ω) = shiftConfig z (closeAt U ω) := by
  classical
  funext e'
  obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e'
  rw [shiftConfig_apply_bondTranslate]
  have hiff : (∃ a ∈ U.image (· + z), a ∈ (bondTranslate z e).1) ↔ ∃ a ∈ U, a ∈ e.1 := by
    constructor
    · rintro ⟨a, ha, hae⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨c, hc, hcb⟩ := Sym2.mem_map.1 hae
      have : c = b := add_right_cancel hcb
      exact ⟨b, hb, this ▸ hc⟩
    · rintro ⟨a, ha, hae⟩
      exact ⟨a + z, Finset.mem_image_of_mem _ ha, Sym2.mem_map.2 ⟨a, hae, rfl⟩⟩
  by_cases h : ∃ a ∈ U, a ∈ e.1
  · simp only [closeAt, hiff.2 h, h, ite_true]
  · simp only [closeAt, mt hiff.1 h, h, ite_false, shiftConfig_apply_bondTranslate]

theorem coe_image_add (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    ((A.image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) = (· + z) '' (A : Set _) := by
  simp

theorem mem_clustersOff_shift (U A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    ((A.image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) ∈
        clustersOff (U.image (· + z)) (shiftConfig z ω) ↔
      (A : Set (Fin 6 → ℤ)) ∈ clustersOff U ω := by
  rw [coe_image_add]
  constructor
  · rintro ⟨x', hx', hB⟩
    obtain ⟨x, rfl⟩ : ∃ x, x' = x + z := ⟨x' - z, by simp⟩
    rw [closeAt_shift, cluster_shiftConfig] at hB
    refine ⟨x, fun h => hx' (Finset.mem_image_of_mem _ h), ?_⟩
    exact (Set.image_injective.2 (add_left_injective z)) hB
  · rintro ⟨x, hx, hB⟩
    refine ⟨x + z, fun h => hx ?_, ?_⟩
    · obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 h
      exact add_right_cancel hbx ▸ hb
    · rw [closeAt_shift, cluster_shiftConfig, hB]

theorem mem_clusters_shift (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    ((A.image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) ∈ clusters (shiftConfig z ω) ↔
      (A : Set (Fin 6 → ℤ)) ∈ clusters ω := by
  have h0 : ∀ ω : Bond → Bool, clustersOff ∅ ω = clusters ω := fun ω => by
    have h : closeAt ∅ ω = ω := by funext e; simp [closeAt]
    ext C
    simp [clustersOff, clusters, h, eq_comm]
  rw [← h0, ← h0]
  have := mem_clustersOff_shift ∅ A z ω
  simpa using this

theorem clustersOff_empty' (ω : Bond → Bool) : clustersOff ∅ ω = clusters ω := by
  have h : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  ext C
  simp [clustersOff, clusters, h, eq_comm]

/-- The law of the even-neighbour exposure measure. -/
def lawIe (g : ContactGraph) : (Option (Fin g.n) → Bond → Bool) →
    (Fin g.n → Finset (Fin 6 → ℤ)) → Prop :=
  fun ω A => (∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
    ∀ i, g.odd i = true →
      (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))

theorem evenNeighbourUnion_shA (g : ContactGraph) (z : Fin 6 → ℤ)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (i : Fin g.n) :
    g.evenNeighbourUnion (shA z A) i = (g.evenNeighbourUnion A i).image (· + z) := by
  classical
  unfold ContactGraph.evenNeighbourUnion
  ext x
  simp only [shA, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, y, hy, rfl⟩
    exact ⟨y, ⟨j, hj, hy⟩, rfl⟩
  · rintro ⟨y, ⟨j, hj, hy⟩, rfl⟩
    exact ⟨j, hj, y, hy, rfl⟩

theorem labelledWeight_eq_zero (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (F : LabelledTest g a) (hinc : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i)
    (i : Fin g.n) (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (hA : A i = ∅) : labelledWeight L g a F η A = 0 := by
  classical
  unfold labelledWeight
  refine tsum_eq_zero_iff.2 fun ℓ => tsum_eq_zero_iff.2 fun v => ?_
  obtain ⟨e, he⟩ := hinc i
  have hz : (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
      ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right_iff.2 fun hh => absurd hh ?_)
    rcases he with he | he
    · rw [he, hA]; simp
    · rw [he, hA]; simp
  rw [hz]
  simp

end Auxiliary2976.AlternatingCycleLocalPathTestBound
end Z6
