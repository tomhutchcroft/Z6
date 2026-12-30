module

public import Mathlib
public import Z6.Defs.Sec8
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.RootedLaw
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
import Z6.Proofs.LargeRatePartOfAttachmentShell
import Z6.Evolution.ContactoperatorSelfAdjointAux
import all Z6.Evolution.FourierAttachmentFixedSetDerivative

import Z6.Proofs.MarkVarianceNormalization
import Z6.Proofs.MarkVarianceContactIdentity
import Z6.Proofs.MarkVarianceTimeDerivative
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.ClockStoppedScaleConsequencesAux

/-!
# Loss diagrams for early Fourier damping

Condition on the root cluster, sum over the exterior attachment vertex, and contract each of the
two three-point trees.
-/

public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1048
noncomputable section
open Auxiliary523 (conv_eq conv_assoc)
open Classical

abbrev Site := Fin 6 → ℤ
abbrev Block := Finset Site
abbrev Kernel := Site → ℝ≥0∞
private abbrev J (L : ℕ) : Kernel := fun z => ENNReal.ofReal (interaction L z)
private abbrev K (L : ℕ) (β : ℝ≥0) := J L ⋆ᵣ₊ twoPoint L β
private abbrev D (L : ℕ) (β : ℝ≥0) := J L ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)
private def W (f : Kernel) (A : Block) (z : Site) := ∑ a ∈ A, f (z - a)
private def cross (f : Kernel) (A B : Block) := ∑ b ∈ B, W f A b
variable {L : ℕ} {β : ℝ≥0}

private theorem shift (f g : Kernel) (a z : Site) :
    (∑' x, f (x - a) * g (z - x)) = (f ⋆ᵣ₊ g) (z - a) := by
  rw [conv_eq, ← (Equiv.subRight a).tsum_eq (fun y => f y * g (z - a - y))]
  exact tsum_congr fun x => by simp [show z - a - (x - a) = z - x by abel]

private theorem shift_sum (f g : Kernel) (A : Block) (z : Site) :
    (∑' x, W f A x * g (z - x)) = W (f ⋆ᵣ₊ g) A z := by
  simp only [W, Finset.sum_mul, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    shift]

private theorem even_conv {f g : Kernel} (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x)
    (z : Site) : (f ⋆ᵣ₊ g) (-z) = (f ⋆ᵣ₊ g) z := by
  rw [conv_eq, conv_eq, ← (Equiv.neg Site).tsum_eq (fun y => f y * g (-z - y))]
  refine tsum_congr fun y => ?_
  simp only [Equiv.neg_apply, hf, show -z - -y = -(z - y) by abel, hg]

private theorem even_J (L : ℕ) (z : Site) : J L (-z) = J L z := by
  simp [J, Bridge.interaction_neg]

private theorem even_K (L : ℕ) (β : ℝ≥0) : ∀ z, K L β (-z) = K L β z :=
  even_conv (even_J L) (twoPoint_neg L β)

private theorem swap_cross (L : ℕ) (β : ℝ≥0) (A B : Block) :
    cross (K L β) B A = cross (K L β) A B := by
  unfold cross W
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
    rw [← even_K L β, neg_sub]

private theorem weight (L : ℕ) (A : Block) (x : Site) :
    ENNReal.ofReal (attachWeight L A x) = W (J L) A x :=
  ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)

private theorem lost (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (A B : Block) :
    ‖Auxiliary78.attach L β θ A A - Auxiliary78.attach L β θ A (A ∪ B)‖ₑ ≤
      susceptibility L β * cross (K L β) A B := by
  unfold Auxiliary78.attach
  rw [← (Auxiliary78.attachment_summable hβ θ A A).2.tsum_sub
    (Auxiliary78.attachment_summable hβ θ A (A ∪ B)).2]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  calc
    _ ≤ ∑' x, W (J L) A x * ∑ b ∈ B, twoPoint L β (b - x) * susceptibility L β := by
      refine tsum_le_tsum fun x => ?_
      rw [← mul_sub, eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (attachWeight_nonneg L A x), weight]
      refine mul_le_mul_right ?_ _
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (Auxiliary78.row_loss hβ θ Finset.subset_union_left x)).trans ?_
      have ht := Auxiliary78.row_le L β A x
      rw [← Auxiliary47.offMoment_one_eq_tsum_twoPointOff] at ht
      rw [← ENNReal.toReal_sub_of_le (Auxiliary227.offMoment_anti Finset.subset_union_left 1 x)
        ((ht.trans_lt (susceptibility_lt_top hβ)).ne)]
      exact ENNReal.ofReal_toReal_le.trans
        (tsub_le_iff_left.mpr (Auxiliary474.moment_one_step L β A B x))
    _ = _ := by
      simp only [Finset.mul_sum, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        ← mul_assoc, ENNReal.tsum_mul_right, shift_sum, cross, K, Finset.sum_mul, mul_comm
          (susceptibility L β)]

private theorem second (L : ℕ) (β : ℝ≥0) (A : Block) (x : Site) (f : Kernel)
    (ht : ∀ y z : Site, percolationMeasure L β
      {ω | y ∈ cluster (closeAt A ω) x ∧ z ∈ cluster (closeAt A ω) x} ≤
      ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z)) :
    (∫⁻ ω, (∑' a : cluster (closeAt A ω) x, f a) ^ 2 ∂percolationMeasure L β) ≤
      ∑' w, twoPoint L β (w - x) * (∑' y, f y * twoPoint L β (w - y)) ^ 2 := by
  let E := fun y z : Site => {ω | y ∈ cluster (closeAt A ω) x ∧ z ∈ cluster (closeAt A ω) x}
  have hm (y z : Site) : MeasurableSet (E y z) :=
    (((Bridge.measurable_cluster x).comp (measurable_closeAt A)) (measurableSet_mem y)).inter
      (((Bridge.measurable_cluster x).comp (measurable_closeAt A)) (measurableSet_mem z))
  have hs (ω : Bond → Bool) :
      (∑' a : cluster (closeAt A ω) x, f a) ^ 2 =
        ∑' y, ∑' z, (E y z).indicator (fun _ => f y * f z) ω := by
    rw [tsum_subtype _ f, sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    by_cases hy : y ∈ cluster (closeAt A ω) x <;> simp [Set.indicator_apply, E, hy]
  simp_rw [hs]
  rw [lintegral_tsum (fun y => (Measurable.tsum fun z =>
    measurable_const.indicator (hm y z)).aemeasurable)]
  calc
    _ ≤ ∑' y, ∑' z, ∑' w, twoPoint L β (w - x) *
        (f y * twoPoint L β (w - y)) * (f z * twoPoint L β (w - z)) := by
      refine tsum_le_tsum fun y => ?_
      rw [lintegral_tsum fun z => (measurable_const.indicator (hm y z)).aemeasurable]
      refine tsum_le_tsum fun z => ?_
      rw [lintegral_indicator_const (hm y z)]
      refine (mul_le_mul_right (ht y z) (f y * f z)).trans_eq ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun w => by ring
    _ = _ := by
      simp_rw [show ∀ y, (∑' z, ∑' w, twoPoint L β (w - x) *
        (f y * twoPoint L β (w - y)) * (f z * twoPoint L β (w - z))) =
        ∑' w, ∑' z, twoPoint L β (w - x) * (f y * twoPoint L β (w - y)) *
          (f z * twoPoint L β (w - z)) from fun _ => tsum_comm]
      rw [tsum_comm]
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sq]
      simp only [mul_assoc]

private theorem first_row (L : ℕ) (β : ℝ≥0) (A : Block) :
    (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B * ∑' b : B.val, W (K L β) A b
      ∂percolationMeasure L β) ≤ pairEnergySum (K L β ⋆ᵣ₊ K L β) A := by
  rw [Auxiliary227.lintegral_exterior_merge]
  calc
    _ ≤ ∑' x, W (J L) A x * ∑' b, twoPoint L β (b - x) * W (K L β) A b := by
      refine le_trans ?_ (tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun x => x ∉ A)) _)
      refine tsum_le_tsum fun x => ?_
      rw [weight]
      exact mul_le_mul_right (tsum_le_tsum fun b =>
        mul_le_mul_left (Auxiliary227.twoPointOff_le_twoPoint L β A x b) _) _
    _ = ∑' b, W (K L β) A b * W (K L β) A b := by
      simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
      rw [tsum_comm]
      simp only [ENNReal.tsum_mul_right, shift_sum, K]
    _ = _ := by
      unfold pairEnergySum W
      simp only [Finset.sum_mul, Finset.mul_sum,
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      refine Eq.trans (tsum_congr fun x => ?_) (shift (K L β) (K L β) a b)
      rw [← even_K L β (x - b), neg_sub, mul_comm]

private def diagram (L : ℕ) (β : ℝ≥0) (A : Set Site) (a : Site) :=
  ∑' w, K L β (w - a) * (∑' y : A, D L β (w - y)) ^ 2

variable (tree : ∀ (A : Block) (x y z : Site), percolationMeasure L β
    {ω | y ∈ cluster (closeAt A ω) x ∧ z ∈ cluster (closeAt A ω) x} ≤
    ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z))
include tree

private theorem second_row (A : Block) :
    (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B * (∑' b : B.val, W (K L β) A b) ^ 2
      ∂percolationMeasure L β) ≤ ∑' a : (A : Set Site), diagram L β A a := by
  let f := W (K L β) A
  have he (ω : Bond → Bool) :
      (∑' B : clustersOff A ω, mergeRate L A B * (∑' b : B.val, f b) ^ 2) =
        ∑' x : {x : Site // x ∉ A}, W (J L) A x *
          (∑' b : cluster (closeAt A ω) x, f b) ^ 2 := by
    refine Eq.trans ?_ (Auxiliary49.tsum_clustersOff_vertices A ω (fun B x =>
      W (J L) A x * (∑' b : B, f b) ^ 2))
    exact tsum_congr fun B => by
      rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
      simp only [weight]
  rw [lintegral_congr he]
  have hm (x : Site) := (Auxiliary227.measurable_tsum_cluster_closeAt A x f).pow_const 2
  rw [lintegral_tsum]
  swap
  · exact fun x => (measurable_const.mul (hm x)).aemeasurable
  calc
    _ ≤ ∑' x, W (J L) A x * ∑' w, twoPoint L β (w - x) * W (D L β) A w ^ 2 := by
      refine le_trans ?_ (tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun x => x ∉ A)) _)
      refine tsum_le_tsum fun x => ?_
      rw [lintegral_const_mul _ (hm x)]
      refine mul_le_mul_right ((second L β A x f (tree A x)).trans_eq ?_) _
      simp only [f, shift_sum, K, D, conv_assoc]
    _ = ∑' w, W (K L β) A w * W (D L β) A w ^ 2 := by
      simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
      rw [tsum_comm]
      simp only [ENNReal.tsum_mul_right, shift_sum, K]
    _ = _ := by
      rw [Finset.tsum_subtype' A (diagram L β A)]
      unfold diagram
      simp_rw [show ∀ w : Site, (∑' y : (A : Set Site), D L β (w - y)) = W (D L β) A w from
        fun w => Finset.tsum_subtype' A (fun y => D L β (w - y))]
      simp only [W, Finset.sum_mul, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]

private theorem root_diagram :
    (∫⁻ ω, diagram L β (cluster ω 0) 0 ∂percolationMeasure L β) ≤
      ∑' z, D L β z * (J L ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z ^ 2 := by
  let q := D L β ⋆ᵣ₊ twoPoint L β
  have hc : closeAt ∅ = fun ω => ω := by funext ω e; simp [closeAt]
  have hm (w : Site) : Measurable fun ω => (∑' y : cluster ω 0, D L β (w - y)) ^ 2 := by
    have h := (Auxiliary227.measurable_tsum_cluster_closeAt ∅ 0 (fun y => D L β (w - y))).pow_const 2
    rw [hc] at h
    exact h
  unfold diagram
  rw [lintegral_tsum]
  swap
  · exact fun w => (measurable_const.mul (hm w)).aemeasurable
  calc
    _ ≤ ∑' w, K L β w * ∑' v, twoPoint L β v * q (w - v) ^ 2 := by
      refine tsum_le_tsum fun w => ?_
      rw [lintegral_const_mul _ (hm w), sub_zero]
      have h := second L β ∅ 0 (fun y => D L β (w - y)) (tree ∅ 0)
      rw [hc] at h
      simp only [sub_zero] at h
      refine mul_le_mul_right (h.trans_eq (tsum_congr fun v => ?_)) _
      have hv : (∑' y, D L β (w - y) * twoPoint L β (v - y)) = q (w - v) := by
        rw [show q = D L β ⋆ᵣ₊ twoPoint L β from rfl, conv_eq,
          ← (Equiv.subLeft w).tsum_eq (fun y => D L β y * twoPoint L β (w - v - y))]
        refine tsum_congr fun y => ?_
        simp only [Equiv.subLeft_apply, show w - v - (w - y) = -(v - y) by abel, twoPoint_neg]
      rw [hv]
    _ = ∑' v, ∑' z, (K L β (z + v) * twoPoint L β v) * q z ^ 2 := by
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun v => ?_
      rw [← (Equiv.addRight v).tsum_eq]
      simp [mul_assoc]
    _ = _ := by
      rw [tsum_comm]
      refine tsum_congr fun z => ?_
      rw [ENNReal.tsum_mul_right]
      have hz : ∑' v, K L β (z + v) * twoPoint L β v = D L β z := by
        rw [show D L β = K L β ⋆ᵣ₊ twoPoint L β from (conv_assoc ..).symm, conv_eq,
          ← (Equiv.addLeft z).tsum_eq (fun y => K L β y * twoPoint L β (z - y))]
        simp [twoPoint_neg]
      rw [hz]
      simp only [q, D, conv_assoc]

private theorem diagram_mean (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, (∑' a : cluster ω 0, diagram L β (cluster ω 0) a) /
        ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) ≤
      ∑' z, D L β z * (J L ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z ^ 2 := by
  let F : Set Site × Site → ℝ≥0∞ := fun p => diagram L β p.1 p.2 / (p.1.encard : ℝ≥0∞)
  have hi (A : Set Site) (a x : Site) : F ((· + x) '' A, a + x) = F (A, a) := by
    dsimp only [F, diagram]
    rw [(add_left_injective x).encard_image, ← (Equiv.addRight x).tsum_eq]
    congr 1
    refine tsum_congr fun w => ?_
    simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
    rw [tsum_subtype ((· + x) '' A) (fun y => D L β (w + x - y)),
      tsum_subtype A (fun y => D L β (w - y)),
      ← (Equiv.addRight x).tsum_eq (((· + x) '' A).indicator (fun y => D L β (w + x - y)))]
    congr 2
    exact tsum_congr fun y => by
      simp only [Equiv.coe_addRight, Set.indicator_apply, add_sub_add_right_eq_sub]
      simp [Set.image_add_right]
  have he := lintegral_tsum_cluster_of_invariant hβ F hi
  simp only [F, div_eq_mul_inv, ENNReal.tsum_mul_right] at he
  simp only [div_eq_mul_inv]
  rw [he]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (root_diagram tree)
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hw
  rw [mul_left_comm, ENNReal.mul_inv_cancel (zero_lt_one.trans_le
    (one_le_encard_cluster ω)).ne' hw, mul_one]

private theorem squared (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ℓ : Block → Block → ℂ)
    (hl : ∀ A B, ‖ℓ A B‖ₑ ≤ susceptibility L β * cross (K L β) A B) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
        finLift (fun A' => finLift (fun B' => (‖ℓ A' B' + ℓ B' A'‖₊ : ℝ≥0∞) ^ 2) B) A) ≤
      (2 * susceptibility L β) ^ 2 *
        ∑' z, D L β z * (J L ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z ^ 2 := by
  let d := (2 * susceptibility L β) ^ 2
  have hd : d ≠ ⊤ := ENNReal.pow_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (susceptibility_lt_top hβ).ne)
  let Φ := fun (B A : Set Site) => (mergeRate L A B *
    finLift (fun A' => finLift (fun B' => (‖ℓ A' B' + ℓ B' A'‖₊ : ℝ≥0∞) ^ 2) B) A) /
      (A.encard : ℝ≥0∞)
  have hΦ (B A : Set Site) (hb : ¬ B.Finite) : Φ B A = 0 := by
    by_cases ha : A.Finite <;> simp [Φ, finLift, ha, hb]
  unfold rootBracket
  simp_rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine (Auxiliary227.lintegral_pairs_eq_tsum hβ Φ hΦ).trans_le ?_
  refine le_trans ?_ (mul_le_mul_right (diagram_mean tree hβ) d)
  rw [lintegral_comp_cluster_eq_tsum hβ (fun A =>
    (∑' a : A, diagram L β A a) / (A.encard : ℝ≥0∞)), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm d]
  refine mul_le_mul_right ?_ _
  by_cases ha : A.Nonempty
  · have ha0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← mul_div_assoc,
      mul_comm d, mul_div_assoc, mul_comm _ (d / _)]
    refine le_trans ?_ (mul_le_mul_right (second_row tree A) (d / A.card))
    rw [← lintegral_const_mul' _ _ (ENNReal.div_ne_top hd ha0)]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun B => ?_
    by_cases hb : B.val.Finite
    · obtain ⟨C, hc⟩ := hb.exists_finset_coe
      rw [← hc, Finset.tsum_subtype' C (W (K L β) A)]
      simp only [Φ, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      have h := (eNorm_add_le (ℓ A C) (ℓ C A)).trans (add_le_add (hl A C) (hl C A))
      rw [swap_cross L β A C, ← two_mul, ← mul_assoc] at h
      refine le_trans (ENNReal.div_le_div_right (mul_le_mul_right (pow_le_pow_left'
        h 2) _) _) ?_
      rw [mul_pow]
      unfold d cross
      simp only [div_eq_mul_inv]
      exact le_of_eq (by ring)
    · rw [hΦ _ _ hb]
      exact zero_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    simp [Φ, mergeRate]

omit tree

private theorem mixed_row (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ℓ : Block → Block → ℂ)
    (hl : ∀ A B, ‖ℓ A B‖ₑ ≤ susceptibility L β * cross (K L β) A B) (A : Block) :
    ‖∫ ω, ∑' B : clustersOff A ω, ((mergeRate L A B).toReal : ℂ) *
        finLift (fun B => ℓ A B + 2 * ℓ B A) B ∂percolationMeasure L β‖ₑ ≤
      3 * susceptibility L β * (A.card * pairEnergy (K L β ⋆ᵣ₊ K L β) A) := by
  rw [F17.card_mul_pairEnergy]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (le_trans ?_ (mul_le_mul_right (first_row L β A) _))
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (susceptibility_lt_top hβ).ne)]
  refine lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm.trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun B => ?_
  by_cases hb : B.val.Finite
  · obtain ⟨C, hc⟩ := hb.exists_finset_coe
    rw [← hc, finLift_coe, Finset.tsum_subtype' C (W (K L β) A), eNorm_mul]
    have hw : ‖((mergeRate L A C).toReal : ℂ)‖ₑ ≤ mergeRate L A C := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have h2 : ‖2 * ℓ C A‖ₑ ≤ 2 * (susceptibility L β * cross (K L β) C A) := by
      rw [eNorm_mul, show ‖(2 : ℂ)‖ₑ = 2 by norm_num [← ofReal_norm]]
      exact mul_le_mul_right (hl C A) _
    refine (mul_le_mul' hw ((eNorm_add_le _ _).trans (add_le_add (hl A C) h2))).trans ?_
    rw [swap_cross L β A C]
    unfold cross
    exact le_of_eq (by ring)
  · simp [finLift, hb]

private theorem mixed (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n H : Block → ℂ) (N : Set Site → ℂ) {d : ℝ} (hd : 0 < d)
    (hn : ∀ A : Block, n A = ((d * A.card : ℝ) : ℂ) * N A)
    (b : Kernel) (hr : ∀ A : Block, ‖H A‖ₑ ≤
      3 * susceptibility L β * (A.card * pairEnergy b A)) :
    let χ := susceptibility L β
    let q := ENNReal.ofReal (1 / 16)
    ‖rootBracketComplex L β (fun _ A => conj (finLift n A) * finLift H A)‖ₑ ≤
      ENNReal.ofReal d * (q * χ ^ 3 * volumeBiased L β (fun A => ‖N A‖ₑ ^ 2) +
        q⁻¹ * 9 * χ * volumeBiased L β (finLift fun A => pairEnergy b A ^ 2)) := by
  intro χ q
  have he (F : Set Site → ℝ≥0∞) : χ * volumeBiased L β F =
      ∑' A : Block, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        ((A.card : ℝ≥0∞) * F A) := by
    rw [volumeBiased_eq_tsum hβ, mul_comm, ENNReal.div_mul_cancel
      (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' (susceptibility_lt_top hβ).ne]
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  unfold rootBracketComplex
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [lintegral_comp_cluster_eq_tsum hβ
    (fun A => ‖conj (finLift n A) * finLift H A / ((A.encard : ℝ≥0∞).toReal : ℂ)‖ₑ),
    pow_succ χ 2, ← mul_assoc q, mul_assoc (q * χ ^ 2), mul_assoc (q⁻¹ * 9), he, he,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Complex.ofReal_natCast]
  by_cases ha : A.Nonempty
  · have hp : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.card_pos.ne'
    have heq : ‖conj (n A) * H A / (A.card : ℂ)‖ₑ =
        ENNReal.ofReal d * (‖N A‖ₑ * ‖H A‖ₑ) := by
      rw [hn A, ← ofReal_norm, norm_div, norm_mul, Complex.norm_conj, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_natCast,
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul hd.le]
      congr 1
      field_simp
    rw [heq]
    have hy : χ * ‖N A‖ₑ * (3 * pairEnergy b A) ≤
        q * (χ * ‖N A‖ₑ) ^ 2 + q⁻¹ * (3 * pairEnergy b A) ^ 2 :=
      Auxiliary295.young_ennreal _ _ (by norm_num : (0 : ℝ) < 1 / 16)
    let m := percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)}
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (hr A) _) _) _).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_right hy (m * ENNReal.ofReal d * A.card)).trans_eq ?_)
    · dsimp only [m, χ]; ring
    · dsimp only [m]; ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

private theorem contract_le (L : ℕ) (β : ℝ≥0) :
    (⨆ z, contractedPairKernel L β (K L β ⋆ᵣ₊ K L β) z) ≤
      ⨆ z, (J L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
        (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z := by
  have he : K L β ⋆ᵣ₊ K L β = J L ⋆ᵣ₊ (J L ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)) := by
    unfold K
    rw [conv_assoc, ← conv_assoc (twoPoint L β) (J L),
      DiscreteConvolution.addRingConvolution_comm (twoPoint L β) (J L), conv_assoc]
  refine iSup_le fun z => ?_
  rw [contractedPairKernel, he, conv_assoc, conv_assoc]
  exact (Auxiliary523.iSup_conv_le _ _ _).trans (mul_le_of_le_one_left' (Auxiliary631.tsum_ofReal_interaction_le_one L))

private theorem mixed_real {G χ A B : ℝ} (hg : 0 < G) (hc : 0 < χ) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (Z : ℂ)
    (h : ‖Z‖ₑ ≤ ENNReal.ofReal (G * χ) *
      (ENNReal.ofReal (1 / 16) * ENNReal.ofReal χ ^ 3 * ENNReal.ofReal A +
      (ENNReal.ofReal (1 / 16))⁻¹ * 9 * ENNReal.ofReal χ * (3 * ENNReal.ofReal (B * χ) ^ 2))) :
    -Z.re ≤ G * χ ^ 4 * (A / 16 + 432 * B ^ 2) := by
  rw [← ofReal_norm] at h
  have hr := (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mp h
  refine ((neg_le_abs _).trans (Complex.abs_re_le_norm Z)).trans (hr.trans_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 16), ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (mul_nonneg hb hc.le), ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (mul_nonneg hg.le hc.le)]
  ring

include tree in
theorem loss_bounds (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (n : Block → ℂ)
    (hn : ∀ A : Block, n A = ((flowG L β * chiReal L β * A.card : ℝ) : ℂ) *
        markResidual L β θ A)
    (energy : ∀ b : Kernel, (∀ z, b (-z) = b z) →
      volumeBiased L β (finLift fun A => pairEnergy b A ^ 2) ≤
        3 * (⨆ z, contractedPairKernel L β b z) ^ 2)
    (hg : 0 < flowG L β) (ha : markVariance L β θ < ⊤)
    {B M : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (h4 : (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
        (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) ≤ ENNReal.ofReal (B * chiReal L β))
    (hk : (∑' z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)) z * ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊
      (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z ^ 2) ≤ ENNReal.ofReal (M * chiReal L β ^ 2)) :
    let attach := fun (A U : Block) => ∑' x : Site, (attachWeight L A x : ℂ) *
      ∑' z : Site, ((twoPointOff L β U x z).toReal : ℂ) * mFourier z θ
    let ℓ := fun A C => attach A A - attach A (A ∪ C)
    let H := fun A => ∫ ω, ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) *
        finLift (fun C => ℓ A C + 2 * ℓ C A) C ∂percolationMeasure L β
    let Y := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
    (-(rootBracketComplex L β (fun _ A => conj (finLift n A) * finLift H A)).re) ≤
      flowG L β * chiReal L β ^ 4 * ((markVariance L β θ).toReal / 16 + 432 * B ^ 2) ∧
    Y.toReal ≤ 4 * M * chiReal L β ^ 4 := by
  intro attach ℓ H Y
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have he : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  constructor
  · have hE := (energy (K L β ⋆ᵣ₊ K L β) (even_conv (even_K L β) (even_K L β))).trans
      (mul_le_mul_right (pow_le_pow_left' ((contract_le L β).trans h4) 2) _)
    refine mixed_real hg hc ENNReal.toReal_nonneg hb _ ?_
    rw [he, ENNReal.ofReal_toReal ha.ne]
    exact (mixed hβ n H (markResidual L β θ) (mul_pos hg hc) hn _
      (mixed_row hβ ℓ (lost hβ θ))).trans
        (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hE _)) _)
  · have hY := (squared tree hβ ℓ (lost hβ θ)).trans (mul_le_mul_right hk _)
    rw [← he] at hY
    refine (ENNReal.toReal_mono (by finiteness) hY).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)]
    ring

theorem error_bound {u v : ℝ≥0∞} {a b : ℝ} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ≤ ENNReal.ofReal a)
    (hv : v ≤ ENNReal.ofReal (b * chiReal L β)) :
    (u + 2 * (v / susceptibility L β)).toReal ≤ a + 2 * b := by
  have hv' : v / susceptibility L β ≤ ENNReal.ofReal b := by
    rw [chiReal_coe, ENNReal.ofReal_mul hb, ENNReal.ofReal_toReal
      (susceptibility_lt_top hβ).ne] at hv
    exact (ENNReal.div_le_iff (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
      (susceptibility_lt_top hβ).ne).mpr hv
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  exact add_le_add hu (mul_le_mul_right hv' _)

theorem spectral {G p e A : ℝ} {r Jhat T : ℂ}
    (hg : 99 / 100 ≤ G) (hp : 0 ≤ p) (hp' : p ≤ 1) (hj : ‖Jhat‖ ≤ 1)
    (he : e ≤ 1 / 100) (ha : 0 ≤ A)
    (hr : ‖r - Jhat * (p / G : ℝ)‖ ≤ e / G) (ht : ‖T‖ ≤ e * A / G) :
    r.re ≤ 103 / 100 ∧ T.re ≤ A / 50 := by
  have hG : 0 < G := by linarith
  constructor
  · refine (Complex.re_le_norm r).trans ((norm_le_norm_sub_add r (Jhat * (p / G : ℝ))).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hp hG.le)]
    refine (add_le_add hr (mul_le_of_le_one_left (div_nonneg hp hG.le) hj)).trans ?_
    rw [← add_div, div_le_iff₀ hG]
    linarith
  · refine (Complex.re_le_norm T).trans (ht.trans ((div_le_iff₀ hG).mpr ?_))
    nlinarith [mul_le_mul_of_nonneg_right he ha, mul_le_mul_of_nonneg_right hg ha]

theorem damping {G χ g A d V T H Y B M : ℝ} {α r : ℂ}
    (hg : 99 / 100 ≤ G) (hc : 0 < χ) (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hgr : -(1 / 100) ≤ g) (hr : r.re ≤ 103 / 100)
    (ht : d + (3 + 2 * g) * A =
      (2 * α.re * V + 3 * T - 2 * H + Y / 2) / (G ^ 3 * χ ^ 4))
    (hα : α = ((G * χ : ℝ) : ℂ) * r)
    (hV : V = G ^ 2 * χ ^ 3 * A)
    (hT : T ≤ G ^ 3 * χ ^ 4 * (A / 50))
    (hH : -H ≤ G * χ ^ 4 * (A / 16 + 432 * B ^ 2))
    (hY : Y ≤ 4 * M * χ ^ 4) :
    d + 1 / 2 * A ≤ 1728 * B ^ 2 + 4 * M := by
  have hG : 0 < G := by linarith
  have h2 : 1 ≤ 2 * G ^ 2 := by nlinarith
  have h3 : 1 ≤ 2 * G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 99 / 100) hg 3
    linarith
  have hs : 0 < G ^ 3 * χ ^ 4 := by positivity
  have hh := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ G * χ ^ 4 * (A / 16 + 432 * B ^ 2) by positivity)
  have hy := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * M * χ ^ 4 by positivity)
  have hcoef : (1 / 2 + 2 * r.re + 3 / 50 + 1 / 4) * A ≤ (3 + 2 * g) * A :=
    mul_le_mul_of_nonneg_right (by linarith) ha
  rw [hα, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hV, eq_div_iff hs.ne'] at ht
  apply le_of_mul_le_mul_right _ hs
  linarith only [ht, hT, hH, hY, hh, hy, mul_le_mul_of_nonneg_right hcoef hs.le]

theorem integrate {a b F : ℝ} (f t : ℝ → ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hF : 0 ≤ F)
    (h : ∀ x ∈ Set.Icc a b, DifferentiableWithinAt ℝ f (Set.Ici 0) x ∧
      DifferentiableWithinAt ℝ t (Set.Ici 0) x ∧ 0 < derivWithin t (Set.Ici 0) x ∧
      derivWithin f (Set.Ici 0) x / derivWithin t (Set.Ici 0) x + 1 / 2 * f x ≤ F) :
    f b ≤ Real.exp (-(1 / 2) * (t b - t a)) * f a + 2 * F := by
  let E x := Real.exp (1 / 2 * t x)
  let W x := E x * (f x - 2 * F)
  let v x := E x * (1 / 2 * derivWithin t (Set.Ici 0) x * (f x - 2 * F) +
    derivWithin f (Set.Ici 0) x)
  have hd (x) (hx : x ∈ Set.Icc a b) : HasDerivWithinAt W (v x) (Set.Icc a b) x := by
    obtain ⟨hf, ht, _⟩ := h x hx
    refine HasDerivWithinAt.mono (t := Set.Ici (0 : ℝ)) ?_ (fun _ hy => ha.trans hy.1)
    exact (((ht.hasDerivWithinAt.const_mul (1 / 2)).exp).mul
      (hf.hasDerivWithinAt.sub_const (2 * F))).congr_deriv (by unfold v E; ring)
  have hw (x) (hx : x ∈ Set.Icc a b) : v x ≤ 0 := by
    obtain ⟨_, _, ht, hle⟩ := h x hx
    have := (div_le_iff₀ ht).mp (le_sub_iff_add_le.mpr hle)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [this])
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => hw x (interior_subset hx))
  have he := hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  rw [show -(1 / 2 : ℝ) * (t b - t a) = 1 / 2 * t a - 1 / 2 * t b by ring,
    Real.exp_sub, div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)

private theorem normalized {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hp : 0 < (β : ℝ))
    (θ : UnitAddTorus (Fin 6)) (V : ℝ → ℝ) (V' : ℝ)
    (hV : HasDerivWithinAt V V' (Ici 0) β)
    (hVeq : ∀ᶠ b in 𝓝[Ici 0] (β : ℝ),
      V b = flowG L b ^ 2 * chiReal L b ^ 3 * (markVariance L b.toNNReal θ).toReal) :
    let A := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    DifferentiableWithinAt ℝ A (Ici 0) β ∧
    DifferentiableWithinAt ℝ (flowTime L) (Ici 0) β ∧
    0 < derivWithin (flowTime L) (Ici 0) β ∧
    timeDeriv L A β + (3 + 2 * gRate L β) * (markVariance L β θ).toReal =
      V' / (flowG L β ^ 3 * chiReal L β ^ 4) := by
  intro A
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  obtain ⟨hg, hd⟩ := Auxiliary745.chi_deriv hL hp.le hb
  have hG := (Auxiliary645.differentiableAt_flowG hp hb).differentiableWithinAt (s := Ici 0)
  have hD := (hG.hasDerivWithinAt.fun_pow 2).fun_mul (hd.fun_pow 3)
  have hD0 : flowG L β ^ 2 * chiReal L β ^ 3 ≠ 0 := by positivity
  refine ⟨?_, (hd.log hχ.ne').differentiableWithinAt, ?_, ?_⟩
  · refine (hV.div hD hD0).differentiableWithinAt.congr_of_eventuallyEq_of_mem ?_ hp.le
    filter_upwards [hVeq, hD.continuousWithinAt.tendsto.eventually_ne hD0] with b hb' hne
    exact (eq_div_iff hne).2 ((mul_comm _ _).trans hb'.symm)
  · rw [derivWithin_flowTime hp.le hb]
    exact mul_pos hg hχ
  · have ht := mark_variance_time_derivative_of_unnormalized θ V V' hV hVeq hG
      hd.differentiableWithinAt hg hχ
    simpa only [A, Real.toNNReal_coe] using ht

theorem pointwise {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hp : 0 < (β : ℝ))
    (θ : UnitAddTorus (Fin 6))
    (tree : ∀ (U : Block) (x y z : Site), percolationMeasure L β
      {ω | y ∈ cluster (closeAt U ω) x ∧ z ∈ cluster (closeAt U ω) x} ≤
      ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z))
    (energy : ∀ b : Kernel, (∀ z, b (-z) = b z) →
      volumeBiased L β (finLift fun A => pairEnergy b A ^ 2) ≤
        3 * (⨆ z, contractedPairKernel L β b z) ^ 2)
    (hg : 99 / 100 ≤ flowG L β) (hgr : -(1 / 100) ≤ gRate L β)
    (ha : markVariance L β θ < ⊤)
    (hr : (markRayleigh L β θ).re ≤ 103 / 100)
    (ht : (clusterInner L β (markResidual L β θ)
      (contactOperator L β (markResidual L β θ))).re ≤ (markVariance L β θ).toReal / 50)
    {B M : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (h4 : let J := fun z => ENNReal.ofReal (interaction L z)
          let τ2 := twoPoint L β ⋆ᵣ₊ twoPoint L β
          (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (B * chiReal L β))
    (hk : let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          (∑' z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z * (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z ^ 2) ≤
            ENNReal.ofReal (M * chiReal L β ^ 2)) :
      let Site := Fin 6 → ℤ
      let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
      let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
        ∑' x : Site, (attachWeight L A x : ℂ) *
          ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
      let s := fun b A => attach b A A
      let α := fun (b : ℝ≥0) =>
        rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
          (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
      let n := fun b A => s b A - α b * F A
      let ℓ := fun A C => s β A - attach β A (A ∪ C)
      let Hterm := fun A ω (C : clustersOff A ω) =>
        ((mergeRate L A C).toReal : ℂ) * finLift (fun C => ℓ A C + 2 * ℓ C A) C
      let H := fun A => ∫ ω, ∑' C : clustersOff A ω, Hterm A ω C ∂percolationMeasure L β
      let Tterm := fun A ω (C : clustersOff A ω) =>
        ((mergeRate L A C).toReal : ℂ) * finLift (n β) C
      let Tn := fun A => ∫ ω, ∑' C : clustersOff A ω, Tterm A ω C ∂percolationMeasure L β
      let Y := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
          finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
      let V := fun b => clusterAverageReal L b (finLift fun A => ‖n b A‖ ^ 2)
      HasDerivWithinAt (fun b : ℝ => V b.toNNReal)
        (2 * (α β).re * V β +
          3 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift Tn A)).re -
          2 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift H A)).re +
          Y.toReal / 2) (Set.Ici 0) (β : ℝ) →
      let A := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
      DifferentiableWithinAt ℝ A (Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowTime L) (Ici 0) β ∧
      0 < derivWithin (flowTime L) (Ici 0) β ∧
      timeDeriv L A β + 1 / 2 * A β ≤ 1728 * B ^ 2 + 4 * M := by
  intro Site F attach s α n ℓ Hterm H Tterm Tn Y V hV A
  have hG : 0 < flowG L β := by linarith
  have hbc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hc := chiReal_pos hbc
  have normAt := fun (b : ℝ≥0) (h : (b : ℝ≥0∞) < criticalIntensity L) =>
    mark_variance_normalization_of_contact_identity hL h θ (mark_variance_contact_identity hL h θ)
  obtain ⟨hd, htime, hpos, heq⟩ := normalized hL hβ hp θ _ _ hV (by
    have hsub := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hbc)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsub] with b hb0 hsub'
    have he := (normAt b.toNNReal hsub').2.2.1
    rw [Real.coe_toNNReal _ (show 0 ≤ b from hb0)] at he
    exact he)
  obtain ⟨hα, hn, hv, hT⟩ := normAt β hβ
  obtain ⟨hH, hY⟩ := loss_bounds tree hβ θ (n β) hn energy hG ha hb hm h4 hk
  refine ⟨hd, htime, hpos, ?_⟩
  rw [show A β = (markVariance L β θ).toReal by simp only [A, Real.toNNReal_coe]]
  refine damping hg hc ENNReal.toReal_nonneg hm hgr hr heq hα hv ?_ hH hY
  exact hT.trans_le (mul_le_mul_of_nonneg_left ht (by positivity))

end
end Auxiliary1048
end Z6
