module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Common.PairBracket
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Centering and squared loss for the second attachment moment

We bound both directional losses by the product of the two cluster sizes times the second volume
moment, then use the pair bracket.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

namespace Auxiliary911

private abbrev Site := Fin 6 → ℤ

variable {L : ℕ} {β : ℝ≥0}

-- The full sum majorizes both the exterior sum and every directed loss.
private theorem full_bound (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) :
    (∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β A 2 x) ≤
      A.card * volumeMoment L β 2 := by
  rw [← Auxiliary243.weight_sum hL A, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  apply mul_le_mul_right
  have hx := lintegral_cluster_add L β 0 x (fun K => (K.encard : ℝ≥0∞) ^ 2)
  simp only [zero_add, (add_left_injective x).encard_image] at hx
  unfold volumeMoment
  rw [← hx]
  exact lintegral_mono fun ω => ENNReal.pow_le_pow_left
    (ENat.toENNReal_le.mpr (Set.encard_le_encard (Auxiliary47.clusterOff_subset_cluster A ω x)))

private theorem lifted_bound (hL : 1 ≤ L) (β : ℝ≥0) (K : Set Site) :
    finLift (fun A => attachMoment L β A 2) K ≤
      (K.encard : ℝ≥0∞) * volumeMoment L β 2 := by
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ : ∃ A : Finset Site, (A : Set Site) = K := ⟨_, hK.coe_toFinset⟩
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact (tsum_comp_le_tsum_of_injective
      (Subtype.val_injective (p := fun x => x ∉ A))
      (fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A 2 x)).trans
        (full_bound hL β A)
  · simp [finLift, hK]

private theorem integrable_attachment (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω => (finLift (fun A => attachMoment L β A 2) (cluster ω 0)).toReal)
      (percolationMeasure L β) := by
  apply integrable_toReal_of_lintegral_ne_top (aemeasurable_comp_cluster' hβ _)
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono fun ω => lifted_bound hL β (cluster ω 0)) ?_
  rw [lintegral_mul_const _ measurable_encard_cluster]
  exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) (volumeMoment_lt_top hβ 2)

-- The factor of the root size cancels the denominator in the bracket.
private theorem cancel_card (L : ℕ) (β : ℝ≥0) (f : Finset Site → ℝ) :
    clusterAverageReal L β (finLift fun A => f A * A.card) =
      ∫ ω, finLift f (cluster ω 0) ∂percolationMeasure L β := by
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  simp only
  by_cases h : (cluster ω 0).Finite
  · obtain ⟨A, hA⟩ : ∃ A : Finset Site, cluster ω 0 = (A : Set Site) :=
      ⟨_, h.coe_toFinset.symm⟩
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨0, show (0 : Site) ∈ (A : Set Site)
      from hA ▸ mem_cluster_self ω 0⟩
    rw [hA, finLift_coe, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, mul_div_cancel_right₀ _ (by positivity)]
  · simp [finLift, h]

private theorem centered (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let S := fun A : Finset Site => (attachMoment L β A 2).toReal
    let c := clusterAverageReal L β (finLift fun A => A.card * S A) / chiReal L β
    clusterAverageReal L β (finLift fun A => (S A - c * A.card) * A.card) = 0 := by
  intro S c
  let F := finLift (fun A => attachMoment L β A 2)
  have hc : c = (∫ ω, (F (cluster ω 0)).toReal ∂percolationMeasure L β) / chiReal L β := by
    dsimp only [c]
    rw [show (fun A : Finset Site => (A.card : ℝ) * S A) = (fun A => S A * A.card)
      from funext fun _ => mul_comm _ _, cancel_card]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    by_cases h : (cluster ω 0).Finite <;> simp [finLift, F, h, S]
  have hi : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) :=
    integrable_toReal_of_lintegral_ne_top measurable_encard_cluster.aemeasurable
      (susceptibility_lt_top hβ).ne
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [cancel_card]
  trans ∫ ω, (F (cluster ω 0)).toReal - c * ((cluster ω 0).encard : ℝ≥0∞).toReal
    ∂percolationMeasure L β
  · apply integral_congr_ae
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have h : (cluster ω 0).Finite := Set.encard_ne_top_iff.mp fun ht =>
      hω (by rw [ht]; rfl)
    obtain ⟨A, hA⟩ : ∃ A : Finset Site, cluster ω 0 = (A : Set Site) :=
      ⟨_, h.coe_toFinset.symm⟩
    simp only [hA, F, S, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
  · rw [integral_sub (integrable_attachment hL hβ) (hi.const_mul c), integral_const_mul,
      integral_toReal measurable_encard_cluster.aemeasurable
        ((ae_encard_cluster_ne_top hβ).mono fun _ h => h.lt_top)]
    change _ - c * (susceptibility L β).toReal = 0
    rw [← chiReal_coe, hc, div_mul_cancel₀ _ hχ.ne', sub_self]

-- For nonempty clusters each directed loss is at most |A| |C| m₂.
-- The product bound keeps the partner's exponent at two after squaring.
private theorem square_bound (ℓ : Finset Site → Finset Site → ℝ) (m : ℝ≥0∞)
    (hℓ : ∀ A C, 0 ≤ ℓ A C ∧ ENNReal.ofReal (ℓ A C) ≤ A.card * m)
    (A C : Set Site) (hA : 1 ≤ (A.encard : ℝ≥0∞)) (hC : 1 ≤ (C.encard : ℝ≥0∞)) (w : ℝ≥0∞) :
    w * finLift (fun A' => finLift (fun C' =>
      ENNReal.ofReal ((ℓ A' C' + ℓ C' A') ^ 2)) C) A ≤
    (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) ^ 2 * w * ((A.encard : ℝ≥0∞) * (2 * m) ^ 2) := by
  by_cases ha : A.Finite
  case neg => simp [finLift, ha]
  by_cases hc : C.Finite
  case neg => simp [finLift, ha, hc]
  obtain ⟨a, rfl⟩ : ∃ a : Finset Site, (a : Set Site) = A := ⟨_, ha.coe_toFinset⟩
  obtain ⟨b, rfl⟩ : ∃ b : Finset Site, (b : Set Site) = C := ⟨_, hc.coe_toFinset⟩
  simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hA hC ⊢
  have h₁ := (hℓ a b).1
  have h₂ := (hℓ b a).1
  rw [ENNReal.ofReal_pow (add_nonneg h₁ h₂), ENNReal.ofReal_add h₁ h₂]
  have ha' : (a.card : ℝ≥0∞) ≤ a.card * (b.card : ℝ≥0∞) := le_mul_of_one_le_right' hC
  have hb' : (b.card : ℝ≥0∞) ≤ a.card * (b.card : ℝ≥0∞) := le_mul_of_one_le_left' hA
  calc
    _ ≤ w * ((a.card * (b.card : ℝ≥0∞) * m) + (a.card * (b.card : ℝ≥0∞) * m)) ^ 2 := by
      apply mul_le_mul_right
      exact ENNReal.pow_le_pow_left (add_le_add
        ((hℓ a b).2.trans (mul_le_mul_left ha' m))
        ((hℓ b a).2.trans (mul_le_mul_left hb' m)))
    _ = _ := by ring

private theorem pair_finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let m := volumeMoment L β 2
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) ^ 2 * mergeRate L A C *
          ((A.encard : ℝ≥0∞) * (2 * m) ^ 2)) < ⊤ := by
  intro m
  rw [Common.PairBracket.pairBracket_pow_first hβ 2
    (fun A => (A.encard : ℝ≥0∞) * (2 * m) ^ 2)]
  have hm : m < ⊤ := volumeMoment_lt_top hβ 2
  calc
    _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 * (m * (2 * m) ^ 2)
        ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      refine (mul_le_mul_left (lifted_bound hL β (cluster ω 0)) _).trans ?_
      dsimp only [m]
      exact le_of_eq (by ring)
    _ < ⊤ := by
      rw [lintegral_mul_const _ (measurable_encard_cluster.pow_const 2)]
      exact ENNReal.mul_lt_top hm (ENNReal.mul_lt_top hm
        (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by norm_num) hm)))

end Auxiliary911

open Auxiliary911 in
/-- Proof: the centering from the definition of `c₂`, and the finiteness of the squared merger loss
from the moment bounds below criticality. -/
theorem second_attachment_centering_and_square_loss {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let Y₂ := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => ENNReal.ofReal ((ℓ 2 A' C' + ℓ 2 C' A') ^ 2)) C) A)
    let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
    br (fun A => e β 2 A * a A) = 0 ∧ Y₂ < ⊤ := by
  intro Site a S c e ℓ Y₂ br
  refine ⟨centered hL hβ, ?_⟩
  have hℓ (A C : Finset Site) :
      0 ≤ ℓ 2 A C ∧ ENNReal.ofReal (ℓ 2 A C) ≤ A.card * volumeMoment L β 2 := by
    refine ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal_le.trans ?_⟩
    refine le_trans ?_ (full_bound hL β A)
    exact tsum_le_tsum fun _ => mul_le_mul_right tsub_le_self _
  refine lt_of_le_of_lt ?_ (pair_finite hL hβ)
  apply lintegral_mono
  intro ω
  apply ENNReal.div_le_div_right
  refine tsum_le_tsum fun C => ?_
  have hC : 1 ≤ (C.val.encard : ℝ≥0∞) := by
    obtain ⟨x, hx⟩ := C.property.1
    have hn : 1 ≤ C.val.encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨x, hx ▸ mem_cluster_self ω x⟩
    exact_mod_cast ENat.toENNReal_le.mpr hn
  exact square_bound (ℓ 2) (volumeMoment L β 2) hℓ _ _ (one_le_encard_cluster ω) hC _

end Z6
