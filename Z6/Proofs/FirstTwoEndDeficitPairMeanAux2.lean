module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.DeficitPositivity
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux

/-!
# First two-end deficit: the exterior test and the pair sum (auxiliary)

The point-endpoint deficit test, its translation covariance and the pair sum.
-/

@[expose] public section

open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary533

theorem offDeficit_translate (L : ℕ) (β : ℝ≥0) (A : Finset Site) (i j z : Site) :
    offDeficit L β (A.image (· + z)) 1 1 (i + z) (j + z) = offDeficit L β A 1 1 i j := by
  unfold offDeficit
  rw [Auxiliary227.offMoment_image, Auxiliary227.offMoment_image]
  congr 2
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
      (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Auxiliary227.clusterOff_shiftConfig,
    (add_left_injective z).encard_image]
  have hf : Function.Injective (fun x : Site => x + z) := add_left_injective z
  exact if_congr (not_congr hf.image_injective.eq_iff) rfl rfl

theorem offDeficit_zero_of_mem (L : ℕ) (β : ℝ≥0) {U : Finset Site} {x y : Site}
    (h : x ∈ U ∨ y ∈ U) : offDeficit L β U 1 1 x y = 0 := by
  rw [Auxiliary271.offDeficit_eq, Auxiliary271.Dis_eq]
  rcases h with h | h
  · rw [offMoment_of_mem L β h one_ne_zero]
    simp [clusterOff_of_mem h]
  · rw [offMoment_of_mem L β h one_ne_zero]
    simp [clusterOff_of_mem h]

/-- Interaction at a displaced origin is summable over the lattice. -/
theorem summable_int (L : ℕ) (b : Site) :
    Summable (fun i : Site => interaction L (i - b)) :=
  (Equiv.subRight b).summable_iff.mpr (Bridge.summable_interaction L)

/-- The extended exterior deficit test with endpoint sites `b`, `c`. -/
noncomputable def psiE (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
  ∑' (i : {i : Site // i ∉ F}) (j : {j : Site // j ∉ F}),
    ENNReal.ofReal (interaction L ((i : Site) - b) * interaction L ((j : Site) - c) *
      offDeficit L β F 1 1 i j)

theorem ofReal_double_tsum {ι : Type*} (f : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ f i j)
    (hs : Summable (fun p : ι × ι => f p.1 p.2)) :
    ENNReal.ofReal (∑' i, ∑' j, f i j) = ∑' i, ∑' j, ENNReal.ofReal (f i j) := by
  have hrow : ∀ i, Summable (f i) := fun i => hs.prod_factor i
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => tsum_nonneg (h0 i)) hs.prod]
  exact tsum_congr fun i => ENNReal.ofReal_tsum_of_nonneg (h0 i) (hrow i)

theorem deficit_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (x y : Site) :
    offDeficit L β F 1 1 x y ≤ (volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal :=
  Auxiliary271.offDeficit_le hβ F 1 1 le_rfl le_rfl x y

theorem mem_image_add_iff (F : Finset Site) (z x : Site) :
    x + z ∈ F.image (· + z) ↔ x ∈ F := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    exact add_right_cancel hxy ▸ hy
  · exact fun h => Finset.mem_image_of_mem _ h

theorem psiE_image (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c z : Site) :
    psiE L β (F.image (· + z)) (b + z) (c + z) = psiE L β F b c := by
  let e : {x : Site // x ∉ F} ≃ {x : Site // x ∉ F.image (· + z)} :=
    (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ F) (q := fun x => x ∉ F.image (· + z))
      (fun x => not_congr (mem_image_add_iff F z x).symm)
  have he : ∀ i, ((e i : {x : Site // x ∉ F.image (· + z)}) : Site) = (i : Site) + z := fun i => rfl
  unfold psiE
  rw [← e.tsum_eq (fun i' : {x : Site // x ∉ F.image (· + z)} =>
    ∑' j' : {x : Site // x ∉ F.image (· + z)}, ENNReal.ofReal
      (interaction L ((i' : Site) - (b + z)) * interaction L ((j' : Site) - (c + z)) *
        offDeficit L β (F.image (· + z)) 1 1 i' j'))]
  refine tsum_congr fun i => ?_
  rw [← e.tsum_eq (fun j' : {x : Site // x ∉ F.image (· + z)} => ENNReal.ofReal
      (interaction L (((e i : {x : Site // x ∉ F.image (· + z)}) : Site) - (b + z)) *
        interaction L ((j' : Site) - (c + z)) *
        offDeficit L β (F.image (· + z)) 1 1 (e i) j'))]
  refine tsum_congr fun j => ?_
  rw [he, he, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, offDeficit_translate]

theorem summable_aw (L : ℕ) (A : Finset Site) : Summable (attachWeight L A) := by
  unfold attachWeight
  exact summable_sum fun a _ => summable_int L a

theorem pairTerm_summable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Finset Site) :
    Summable (fun p : Site × Site =>
      attachWeight L A p.1 * attachWeight L B p.2 * offDeficit L β (A ∪ B) 1 1 p.1 p.2) := by
  have h3 := Summable.mul_of_nonneg (summable_aw L A) (summable_aw L B)
    (attachWeight_nonneg L A) (attachWeight_nonneg L B)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (attachWeight_nonneg L A _)
    (attachWeight_nonneg L B _)) (Auxiliary47.offDeficit_nonneg hβ _ 1 1 le_rfl le_rfl _ _))
    (fun p => ?_) (h3.mul_right ((volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal))
  exact mul_le_mul_of_nonneg_left (deficit_le hβ _ _ _)
    (mul_nonneg (attachWeight_nonneg L A _) (attachWeight_nonneg L B _))

theorem tsum_finsum_comm {ι κ : Type*} (s : Finset ι) (f : ι → κ → ℝ≥0∞) :
    ∑' k, ∑ i ∈ s, f i k = ∑ i ∈ s, ∑' k, f i k :=
  Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

theorem sum_psi {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A B : Finset Site) :
    ∑ b ∈ A, ∑ c ∈ B, psiE L β (A ∪ B) b c =
      ENNReal.ofReal (∑' x : Site, ∑' y : Site,
        attachWeight L A x * attachWeight L B y * offDeficit L β (A ∪ B) 1 1 x y) := by
  have h0 : ∀ x y : Site, 0 ≤ attachWeight L A x * attachWeight L B y *
      offDeficit L β (A ∪ B) 1 1 x y := fun x y =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A _) (attachWeight_nonneg L B _))
      (Auxiliary47.offDeficit_nonneg hβ _ 1 1 le_rfl le_rfl _ _)
  rw [ofReal_double_tsum _ h0 (pairTerm_summable hβ A B)]
  set U := A ∪ B
  -- restrict to the complement of `U`
  have hx : ∀ x : Site, x ∈ U → ∀ y : Site, ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y) = 0 := fun x hx y => by
    rw [offDeficit_zero_of_mem L β (Or.inl hx)]; simp
  have hy : ∀ x y : Site, y ∈ U → ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y) = 0 := fun x y hy => by
    rw [offDeficit_zero_of_mem L β (Or.inr hy)]; simp
  have hrow : ∀ x : Site, (∑' y : Site, ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y)) = ∑' y : {y : Site // y ∉ U}, ENNReal.ofReal
        (attachWeight L A x * attachWeight L B y * offDeficit L β U 1 1 x y) := fun x =>
    (tsum_subtype_eq_of_support_subset (s := {y : Site | y ∉ U}) (fun y hyy => by
      by_contra h; exact hyy (hy x y (not_not.1 h)))).symm
  simp_rw [hrow]
  rw [← tsum_subtype_eq_of_support_subset (s := {x : Site | x ∉ U}) (f := fun x =>
    ∑' y : {y : Site // y ∉ U}, ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y)) (fun x hxx => by
    by_contra h
    exact hxx (by simp [hx x (not_not.1 h)]))]
  have hterm : ∀ x y : Site, ENNReal.ofReal (attachWeight L A x * attachWeight L B y *
      offDeficit L β U 1 1 x y) = ∑ b ∈ A, ∑ c ∈ B, ENNReal.ofReal
        (interaction L (x - b) * interaction L (y - c) * offDeficit L β U 1 1 x y) := by
    intro x y
    have hq := Auxiliary47.offDeficit_nonneg hβ U 1 1 le_rfl le_rfl x y
    have : attachWeight L A x * attachWeight L B y * offDeficit L β U 1 1 x y =
        ∑ b ∈ A, ∑ c ∈ B, interaction L (x - b) * interaction L (y - c) *
          offDeficit L β U 1 1 x y := by
      simp only [attachWeight, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [this, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun c _ => mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _)
        (Bridge.interaction_nonneg L _)) hq
    · exact fun b _ => Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg
        (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)) hq
  unfold psiE
  have hR : (∑' (x : ↑{x : Site | x ∉ U}) (y : {y : Site // y ∉ U}),
      ENNReal.ofReal (attachWeight L A ↑x * attachWeight L B ↑y * offDeficit L β U 1 1 ↑x ↑y)) =
      ∑' (x : {x : Site // x ∉ U}) (y : {y : Site // y ∉ U}), ∑ b ∈ A, ∑ c ∈ B,
        ENNReal.ofReal (interaction L (x - b) * interaction L (y - c) *
          offDeficit L β U 1 1 x y) := by
    simp_rw [hterm]
    rfl
  rw [hR]
  simp_rw [tsum_finsum_comm]

end Auxiliary533
end Z6

end
