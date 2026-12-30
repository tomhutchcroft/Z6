module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# The marked opposite-deletion product bound

The conditional theorem `Z6.marked_pair_opposite_deletion_product_bound_of_inputs` derives the
product bound from the square bound `ana:pair-square`: the arithmetic-geometric mean inequality
with the weights `|C|/|A|` and `|A|/|C|`, then pair symmetry of the root bracket (mass transport).
-/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary2977
namespace MarkedPairOppositeDeletionProductBound

/-! ### Translation covariance of the loss -/

theorem closeAt_shiftConfig (U : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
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

theorem clusterOff_shiftConfig (U : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool)
    (x : Fin 6 → ℤ) :
    clusterOff (U.image (· + z)) (shiftConfig z ω) (x + z) = (· + z) '' clusterOff U ω x := by
  ext y
  constructor
  · rintro ⟨hx, hy⟩
    have hxU : x ∉ U := fun h => hx (Finset.mem_image_of_mem _ h)
    rw [closeAt_shiftConfig, cluster_shiftConfig] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨y', ⟨hxU, hy'⟩, rfl⟩
  · rintro ⟨y', ⟨hxU, hy'⟩, rfl⟩
    refine ⟨fun h => hxU (by
      obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 h
      exact add_right_cancel hbx ▸ hb), ?_⟩
    rw [closeAt_shiftConfig, cluster_shiftConfig]
    exact ⟨y', hy', rfl⟩

theorem offMoment_image (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) (k : ℕ) (x z : Fin 6 → ℤ) :
    offMoment L β (U.image (· + z)) k (x + z) = offMoment L β U k x := by
  unfold offMoment
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
    (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  simp only [clusterOff_shiftConfig]
  rw [(add_left_injective z).encard_image]

theorem attachWeight_image (L : ℕ) (A : Finset (Fin 6 → ℤ)) (z v : Fin 6 → ℤ) :
    attachWeight L (A.image (· + z)) (v + z) = attachWeight L A v := by
  unfold attachWeight
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  simp only [add_sub_add_right_eq_sub]

theorem ell_image (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L (A.image (· + z)) x) *
        (offMoment L β (A.image (· + z)) m x -
          offMoment L β (A.image (· + z) ∪ C.image (· + z)) m x) =
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x) := by
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.coe_addRight]
  rw [attachWeight_image, ← Finset.image_union, offMoment_image, offMoment_image]

theorem loss_image_finset (L : ℕ) (β : ℝ≥0) (m : ℕ) (g : ℝ) (A C : Finset (Fin 6 → ℤ))
    (z : Fin 6 → ℤ) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L (A.image (· + z)) x) *
        (offMoment L β (A.image (· + z)) m x -
          offMoment L β (A.image (· + z) ∪ C.image (· + z)) m x)) /
        ENNReal.ofReal (g * ((A.image (· + z)).card : ℝ)) =
      (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)) /
        ENNReal.ofReal (g * (A.card : ℝ)) := by
  rw [ell_image, Finset.card_image_of_injective _ (add_left_injective z)]

theorem finLift2_image (F : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ (A C : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ),
      F (A.image (· + z)) (C.image (· + z)) = F A C)
    (z : Fin 6 → ℤ) (A C : Set (Fin 6 → ℤ)) :
    finLift (fun a => finLift (F a) ((· + z) '' C)) ((· + z) '' A) =
      finLift (fun a => finLift (F a) C) A := by
  by_cases hA : A.Finite
  · obtain ⟨A0, rfl⟩ := hA.exists_finset_coe
    rw [← Finset.coe_image, finLift_coe, finLift_coe]
    by_cases hC : C.Finite
    · obtain ⟨C0, rfl⟩ := hC.exists_finset_coe
      rw [← Finset.coe_image, finLift_coe, finLift_coe, hF]
    · have hC' : ¬ ((· + z) '' C).Finite := fun h =>
        hC ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
      simp only [finLift, hC, hC', ↓reduceDIte]
  · have hA' : ¬ ((· + z) '' A).Finite := fun h =>
      hA ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
    simp only [finLift, hA, hA', ↓reduceDIte]

theorem finLift2_zero (F : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (A C : Set (Fin 6 → ℤ)) (h : ¬A.Finite ∨ ¬C.Finite) :
    finLift (fun a => finLift (F a) C) A = 0 := by
  rcases h with h | h
  · simp only [finLift, h, ↓reduceDIte]
  · have : ∀ a, finLift (F a) C = 0 := fun a => by simp only [finLift, h, ↓reduceDIte]
    simp only [this]
    simp [finLift]

/-! ### Pair symmetry of the root bracket -/

/-- The root bracket of a pair functional, as in the statement. -/
noncomputable def Ebr (L : ℕ) (β : ℝ≥0) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * Φ A C)

/-- The row sum over the other clusters. -/
noncomputable def Rrow (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) * Φ (cluster ω 0) B.1

theorem Ebr_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    Ebr L β Φ = ∫⁻ ω, Rrow L Φ ω ∂percolationMeasure L β :=
  (Auxiliary45.lintegral_pair_row_eq_rootBracket hβ Φ).symm

theorem Rrow_eq_tsum (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) :
    Rrow L Φ ω = ∑' y : Fin 6 → ℤ, if cluster ω y = cluster ω 0 then 0 else
      mergeRate L (cluster ω 0) (cluster ω y) * Φ (cluster ω 0) (cluster ω y) := by
  rw [Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
    (fun B => mergeRate L (cluster ω 0) B * Φ (cluster ω 0) B)]
  unfold Rrow
  exact tsum_congr fun B => mul_assoc _ _ _

theorem measurable_Rrow (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hΦ0 : ∀ A C, ¬A.Finite ∨ ¬C.Finite → Φ A C = 0) : Measurable (Rrow L Φ) := by
  have : Rrow L Φ = fun ω => ∑' y : Fin 6 → ℤ, if cluster ω y = cluster ω 0 then 0 else
      mergeRate L (cluster ω 0) (cluster ω y) * Φ (cluster ω 0) (cluster ω y) :=
    funext (Rrow_eq_tsum L Φ)
  rw [this]
  refine Measurable.tsum fun y => ?_
  have := Auxiliary45.measurable_pair_of_zero_infinite
    (fun A B => if B = A then 0 else mergeRate L A B * Φ A B)
    (fun A B hA => by simp [hΦ0 A B (Or.inl hA)])
    (fun A B hB => by simp [hΦ0 A B (Or.inr hB)]) 0 y
  exact this

theorem lintegral_Rrow_swap (L : ℕ) (β : ℝ≥0) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hΦ : ∀ (z : Fin 6 → ℤ) A C, Φ ((· + z) '' A) ((· + z) '' C) = Φ A C)
    (hΦ0 : ∀ A C, ¬A.Finite ∨ ¬C.Finite → Φ A C = 0) :
    ∫⁻ ω, Rrow L Φ ω ∂percolationMeasure L β =
      ∫⁻ ω, Rrow L (fun A C => Φ C A) ω ∂percolationMeasure L β := by
  have h := Auxiliary45.pair_mass_transport (fun A B => mergeRate L A B * Φ A B)
    (fun z A B => by rw [Auxiliary45.mergeRate_shift, hΦ])
    (fun x y => Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if A = B then 0 else mergeRate L A B * Φ A B)
      (fun A B hA => by simp [hΦ0 A B (Or.inl hA)])
      (fun A B hB => by simp [hΦ0 A B (Or.inr hB)]) x y) L β
  have e1 : ∀ ω, Rrow L Φ ω = ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (B.1.encard : ℝ≥0∞) * (mergeRate L (cluster ω 0) B.1 * Φ (cluster ω 0) B.1) :=
    fun ω => tsum_congr fun B => mul_assoc _ _ _
  have e2 : ∀ ω, Rrow L (fun A C => Φ C A) ω =
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (B.1.encard : ℝ≥0∞) * (mergeRate L B.1 (cluster ω 0) * Φ B.1 (cluster ω 0)) := by
    intro ω
    unfold Rrow
    refine tsum_congr fun B => ?_
    rw [Auxiliary45.mergeRate_symm L (cluster ω 0) B.1]
    ring
  simp only [e1, e2]
  exact h

/-! ### The pointwise inequality -/

theorem ennreal_amgm (a b s : ℝ≥0∞) (hs0 : s ≠ 0) (hst : s ≠ ⊤) :
    2 * (a * b) ≤ s * a ^ 2 + s⁻¹ * b ^ 2 := by
  by_cases ha : a = ⊤
  · have : s * a ^ 2 = ⊤ := by
      rw [ha, ENNReal.top_pow (by norm_num)]
      exact ENNReal.mul_top hs0
    rw [this]; simp
  by_cases hb : b = ⊤
  · have : s⁻¹ * b ^ 2 = ⊤ := by
      rw [hb, ENNReal.top_pow (by norm_num)]
      exact ENNReal.mul_top (by simpa using hst)
    rw [this]; simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift s to ℝ≥0 using hst
  have hs : (0 : ℝ) < s := by
    have : s ≠ 0 := by exact_mod_cast hs0
    exact_mod_cast pos_iff_ne_zero.2 this
  have key : (2 : ℝ) * (a * b) ≤ s * a ^ 2 + (s : ℝ)⁻¹ * b ^ 2 := by
    rw [← sub_nonneg]
    have : (s : ℝ) * a ^ 2 + (s : ℝ)⁻¹ * b ^ 2 - 2 * (a * b) = ((s : ℝ) * a - b) ^ 2 / s := by
      field_simp
      ring
    rw [this]; positivity
  have key' : (2 : ℝ≥0) * (a * b) ≤ s * a ^ 2 + s⁻¹ * b ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact key
  have hs0' : s ≠ 0 := by exact_mod_cast hs0
  have h2 : ((s⁻¹ : ℝ≥0) : ℝ≥0∞) = (s : ℝ≥0∞)⁻¹ := ENNReal.coe_inv hs0'
  have h3 := ENNReal.coe_le_coe.2 key'
  rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_pow, ENNReal.coe_pow, h2] at h3
  simpa using h3

theorem pointwise_amgm (mk l l' : ℝ≥0∞) (p q : ℝ≥0∞) (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    2 * (mk * l * l') ≤ mk * (q / p) * l ^ 2 + mk * (p / q) * l' ^ 2 := by
  have hs0 : q / p ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hq0, hpt]
  have hst : q / p ≠ ⊤ := ENNReal.div_ne_top hqt hp0
  have hinv : (q / p)⁻¹ = p / q := ENNReal.inv_div (Or.inl hpt) (Or.inl hp0)
  have h := ennreal_amgm l l' (q / p) hs0 hst
  rw [hinv] at h
  calc 2 * (mk * l * l') = mk * (2 * (l * l')) := by ring
    _ ≤ mk * ((q / p) * l ^ 2 + (p / q) * l' ^ 2) := by gcongr
    _ = _ := by ring

theorem encard_ne_of_finite_nonempty {A : Set (Fin 6 → ℤ)} (hf : A.Finite) (hn : A.Nonempty) :
    (A.encard : ℝ≥0∞) ≠ 0 ∧ (A.encard : ℝ≥0∞) ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · simpa [Set.encard_eq_zero, ← Set.nonempty_iff_ne_empty] using hn
  · intro h
    exact Set.encard_ne_top_iff.2 hf (by exact_mod_cast h)

/-- Arithmetic-geometric mean inequality at the level of the root bracket, followed by pair
symmetry for the first term. -/
theorem core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (mk l l' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hmk : ∀ (z : Fin 6 → ℤ) A C, mk ((· + z) '' A) ((· + z) '' C) = mk A C)
    (hl0 : ∀ A C, (¬A.Finite ∨ ¬C.Finite) → l A C = 0)
    (hl : ∀ (z : Fin 6 → ℤ) A C, l ((· + z) '' A) ((· + z) '' C) = l A C) :
    2 * Ebr L β (fun A C => mk A C * l C A * l' A C) ≤
      Ebr L β (fun A C => mk C A * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l A C ^ 2) +
      Ebr L β (fun A C => mk A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l' A C ^ 2) := by
  let X : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun A C => mk A C * ((C.encard : ℝ≥0∞) / (A.encard : ℝ≥0∞)) * l C A ^ 2
  let Y : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun A C => mk A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l' A C ^ 2
  let P : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ := fun A C => mk A C * l C A * l' A C
  have hX0 : ∀ A C, (¬A.Finite ∨ ¬C.Finite) → X A C = 0 := by
    intro A C h
    simp [X, hl0 C A h.symm]
  have hXz : ∀ (z : Fin 6 → ℤ) A C, X ((· + z) '' A) ((· + z) '' C) = X A C := by
    intro z A C
    simp only [X, hmk, hl, (add_left_injective z).injOn.encard_image]
  have hrow : ∀ ω, 2 * Rrow L P ω ≤ Rrow L X ω + Rrow L Y ω := by
    intro ω
    unfold Rrow
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun B => ?_
    have hK : (cluster ω 0).Nonempty := ⟨0, mem_cluster_self ω 0⟩
    have hB : B.1.Nonempty := by
      obtain ⟨⟨y, hy⟩, _⟩ := B.2
      exact ⟨y, hy ▸ mem_cluster_self ω y⟩
    by_cases hfin : (cluster ω 0).Finite ∧ B.1.Finite
    · obtain ⟨h1, h2⟩ := hfin
      obtain ⟨hp0, hpt⟩ := encard_ne_of_finite_nonempty h1 hK
      obtain ⟨hq0, hqt⟩ := encard_ne_of_finite_nonempty h2 hB
      have := pointwise_amgm (mk (cluster ω 0) B.1) (l B.1 (cluster ω 0))
        (l' (cluster ω 0) B.1) _ _ hp0 hpt hq0 hqt
      calc 2 * (((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
            P (cluster ω 0) B.1)
          = ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
            (2 * (mk (cluster ω 0) B.1 * l B.1 (cluster ω 0) * l' (cluster ω 0) B.1)) := by
            simp only [P]; ring
        _ ≤ ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
            (X (cluster ω 0) B.1 + Y (cluster ω 0) B.1) := by
            gcongr
        _ = _ := by ring
    · have hz : l B.1 (cluster ω 0) = 0 := by
        apply hl0
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hfin ⟨hc.2, hc.1⟩
      have : P (cluster ω 0) B.1 = 0 := by simp [P, hz]
      rw [this]; simp
  have hmX : Measurable (Rrow L X) := measurable_Rrow L X hX0
  rw [Ebr_eq hβ, Ebr_eq hβ, Ebr_eq hβ]
  have hswap := lintegral_Rrow_swap L β X hXz hX0
  have hXs : (fun A C => X C A) =
      fun A C => mk C A * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l A C ^ 2 := rfl
  rw [hXs] at hswap
  rw [← hswap, ← lintegral_add_left hmX]
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact lintegral_mono hrow

end MarkedPairOppositeDeletionProductBound
end Auxiliary2977

/-- Conditional form: the square bound `ana:pair-square` is an extra hypothesis. -/
theorem marked_pair_opposite_deletion_product_bound_of_inputs
    (h_marked_pair_deletion_square_bound : ∀ (C_f : ℝ) (_ : 0 ≤ C_f) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1) (_ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) →
              E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)))
    (C_f : ℝ) (hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
              E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  obtain ⟨τe₀, hτe₀, hmain0⟩ := h_marked_pair_deletion_square_bound C_f hC_f Cb CopAbs δ M c₀ K K'
    hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, L₀, hmain⟩ := hmain0 τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  refine ⟨C, hC, L₀, ?_⟩
  intro L hL T hT β hβ h1 h2 Site G χ ζ lam E Z ell loss mark κ ca f hfinv hfbd hfsq i j hij m hm m' hm'
  have hkey := hmain L hL T hT β hβ h1 h2
  have sq1 : E (fun A C => mark j i A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m A C ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) :=
    hkey f hfinv hfbd hfsq j i (by omega) m hm
  have sq2 : E (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m' A C ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) :=
    hkey f hfinv hfbd hfsq i j hij m' hm'
  have hmk : ∀ (z : Fin 6 → ℤ) A C, mark i j ((· + z) '' A) ((· + z) '' C) = mark i j A C := by
    intro z A C
    simp only [mark, Z]
    rw [(add_left_injective z).encard_image, (add_left_injective z).encard_image]
  have hl0 : ∀ A C, (¬A.Finite ∨ ¬C.Finite) → loss m A C = 0 := fun A C h =>
    Auxiliary2977.MarkedPairOppositeDeletionProductBound.finLift2_zero (fun A' C' => ell m A' C' /
      ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) A C h
  have hl : ∀ (z : Fin 6 → ℤ) A C, loss m ((· + z) '' A) ((· + z) '' C) = loss m A C :=
    fun z A C => Auxiliary2977.MarkedPairOppositeDeletionProductBound.finLift2_image (fun A' C' => ell m A' C' /
      ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card))
      (fun A C z => Auxiliary2977.MarkedPairOppositeDeletionProductBound.loss_image_finset L β m (G * (volumeMoment L β m).toReal) A C z) z A C
  have hcore := Auxiliary2977.MarkedPairOppositeDeletionProductBound.core hβ (mark i j) (loss m) (loss m') hmk hl0 hl
  have hE : ∀ g : Set Site → Set Site → ℝ≥0∞,
      E g = Auxiliary2977.MarkedPairOppositeDeletionProductBound.Ebr L β g / ENNReal.ofReal (G * χ ^ 2) := fun g => rfl
  have e1 : (fun A C : Set Site => mark i j C A * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m A C ^ 2) = fun A C => mark j i A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m A C ^ 2 := by
    funext A C
    simp only [mark]
    ring
  rw [e1] at hcore
  have hs1 : Auxiliary2977.MarkedPairOppositeDeletionProductBound.Ebr L β (fun A C => mark j i A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m A C ^ 2) / ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) := sq1
  have hs2 : Auxiliary2977.MarkedPairOppositeDeletionProductBound.Ebr L β (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m' A C ^ 2) / ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) := sq2
  show Auxiliary2977.MarkedPairOppositeDeletionProductBound.Ebr L β (fun A C => mark i j A C * loss m C A * loss m' A C) /
    ENNReal.ofReal (G * χ ^ 2) ≤ _
  have h3 : 2 * (Auxiliary2977.MarkedPairOppositeDeletionProductBound.Ebr L β (fun A C => mark i j A C * loss m C A * loss m' A C) /
      ENNReal.ofReal (G * χ ^ 2)) ≤ 2 * ENNReal.ofReal (C * lam ^ (1 + ca)) := by
    calc _ = (2 * Auxiliary2977.MarkedPairOppositeDeletionProductBound.Ebr L β (fun A C => mark i j A C * loss m C A * loss m' A C)) /
          ENNReal.ofReal (G * χ ^ 2) := by simp only [div_eq_mul_inv, mul_assoc]
      _ ≤ _ := by gcongr
      _ = _ := ENNReal.add_div
      _ ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) + ENNReal.ofReal (C * lam ^ (1 + ca)) :=
          add_le_add hs1 hs2
      _ = _ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).1 h3
