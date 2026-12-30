module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
public import Z6.Spatial.PivotalPathSwitchingAux
public import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# G-law and alternating-law shift instances for the re-rooting lemmas

Translation invariance of `pivotalDist`, the shift invariance and measurability of the pivotal
tests, and the re-rooting of `exposureG` and `exposureIe` for these tests.
-/

@[expose] public section
open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound

open Auxiliary2976.AlternatingCycleLocalPathTestBound

/-- Translation invariance of the pivotal distance. -/
theorem aux30_pivotalDist_shift (z x y : Fin 6 → ℤ) (cfg : Bond → Bool) :
    pivotalDist (shiftConfig z cfg) (x + z) (y + z) = pivotalDist cfg x y := by
  classical
  have hup (e : Bond) :
      Function.update (shiftConfig z cfg) (bondTranslate z e) false =
        shiftConfig z (Function.update cfg e false) := by
    funext e'
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e'
    by_cases h : a = e <;> simp [h, shiftConfig_apply_bondTranslate]
  have heq : pivotalBonds (shiftConfig z cfg) (x + z) (y + z) =
      (bondTranslate z) '' pivotalBonds cfg x y := by
    ext e
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e
    simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, pivotalBonds, Set.mem_ofPred_eq,
      shiftConfig_apply_bondTranslate, hup, add_mem_cluster_shiftConfig_iff]
  rw [pivotalDist, heq, Set.ncard_image_of_injective _ (bondTranslate z).injective, pivotalDist]

theorem aux30_pivotal_test_shift_invariant (g : ContactGraph) (a : Fin g.n → ℕ) (G : ℕ → ℝ≥0∞)
    (j : Fin g.n) (e₁ e₂ : Fin g.m) :
    let F : LabelledTest g a := fun η _ ℓ _ => G (pivotalDist (η j) (ℓ e₁).2 (ℓ e₂).1)
    (∀ (z : Fin 6 → ℤ) η A ℓ v,
      F (Auxiliary2976.AlternatingCycleLocalPathTestBound.shW z η) (Auxiliary2976.AlternatingCycleLocalPathTestBound.shA z A)
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun i s => v i s + z) = F η A ℓ v) ∧
    (∀ A ℓ v, Measurable fun cfg : Bond → Bool => F (fun _ => cfg) A ℓ v) := by
  intro F
  refine ⟨fun z η A ℓ v => ?_, fun A ℓ v => ?_⟩
  · exact congrArg G (aux30_pivotalDist_shift z _ _ (η j))
  · exact (measurable_of_countable G).comp
      (Auxiliary107.pivotalDist_measurable (ℓ e₁).2 (ℓ e₂).1)

theorem aux32_measurableSet_mem_clusters (B : Finset (Fin 6 → ℤ)) :
    MeasurableSet {ω : Bond → Bool | (B : Set (Fin 6 → ℤ)) ∈ clusters ω} := by
  have := Auxiliary45.measurableSet_mem_clustersOff (∅ : Finset (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ))
  simpa only [clustersOff_empty', Set.preimage_ofPred_eq] using this

theorem aux30_exposureG_pivotal_reroot {k : ℕ} [NeZero k] (L : ℕ) (β : ℝ≥0)
    (i₀ i₁ : Fin (ContactGraph.cycle k).n) (a : Fin (ContactGraph.cycle k).n → ℕ) (G : ℕ → ℝ≥0∞)
    (j : Fin (ContactGraph.cycle k).n) (e₁ e₂ : Fin (ContactGraph.cycle k).m) :
    exposureG L β (ContactGraph.cycle k) i₀ a
        (fun η _ ℓ _ => G (pivotalDist (η j) (ℓ e₁).2 (ℓ e₂).1)) =
      exposureG L β (ContactGraph.cycle k) i₁ a
        (fun η _ ℓ _ => G (pivotalDist (η j) (ℓ e₁).2 (ℓ e₂).1)) := by
  classical
  obtain ⟨hF, hFm⟩ := aux30_pivotal_test_shift_invariant (ContactGraph.cycle k) a G j e₁ e₂
  set F : LabelledTest (ContactGraph.cycle k) a :=
    fun η _ ℓ _ => G (pivotalDist (η j) (ℓ e₁).2 (ℓ e₂).1) with hFdef
  have hinc : ∀ i, ∃ e, ((ContactGraph.cycle k).ends e).1 = i ∨
      ((ContactGraph.cycle k).ends e).2 = i := fun i => ⟨i, Or.inl rfl⟩
  have hlaw : ∀ (z : Fin 6 → ℤ) (ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool)
      (A : Fin (ContactGraph.cycle k).n → Finset (Fin 6 → ℤ)),
      ((∀ i, ((shA z A i : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) ∈ clusters (shW z ω none)) ∧
        Function.Injective (shA z A)) ↔
      ((∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A) := by
    intro z ω A
    refine and_congr (forall_congr' fun i => mem_clusters_shift (A i) z (ω none)) ?_
    constructor
    · intro h i i' hii
      apply h
      show (A i).image (· + z) = (A i').image (· + z)
      rw [hii]
    · intro h i i' hii
      exact h (Finset.image_injective (add_left_injective z) hii)
  have hlawm : ∀ A : Fin (ContactGraph.cycle k).n → Finset (Fin 6 → ℤ),
      MeasurableSet {ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool |
        (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A} := by
    intro A
    have h1 : MeasurableSet {ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool |
        ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)} := by
      have : {ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool |
          ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)} =
          ⋂ i, (fun ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool => ω none) ⁻¹'
            {c : Bond → Bool | (A i : Set (Fin 6 → ℤ)) ∈ clusters c} := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (aux32_measurableSet_mem_clusters (A i)).preimage (measurable_pi_apply none)
    exact h1.inter (MeasurableSet.const _)
  have h := exposureSum_reroot L β (ContactGraph.cycle k) i₀ i₁
    (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) a F hlaw (fun z ω A => rfl) hF hlawm
    (fun A => by
      unfold labelledWeight
      refine Measurable.tsum fun ℓ => Measurable.tsum fun v => ?_
      exact measurable_const.mul ((hFm A ℓ v).comp (measurable_pi_apply none)))
    (fun i η' A hA => labelledWeight_eq_zero L (ContactGraph.cycle k) a F hinc i η' A hA)
  unfold exposureG
  exact congrArg (fun x => ENNReal.toReal x / exposureUnit L β (ContactGraph.cycle k) a) h
