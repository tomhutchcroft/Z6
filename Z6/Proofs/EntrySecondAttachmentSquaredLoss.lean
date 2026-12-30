module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.EntryFourierVarianceDampingOdeAux
import Z6.Proofs.EntrySecondAttachmentDeletionLoss
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Foundations.TreeGraph
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Foundations.Brackets

/-!
# Squared second-attachment loss

The squared contact loss of the second attachment moment is at most twice the kernel sum `∑ K2 (k₂
* τ2)²`.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace EntrySecondAttachmentSplit
noncomputable section
open Auxiliary1048
open Auxiliary523 (conv_eq conv_assoc)
open Classical

private def ssab_diagram (L : ℕ) (β : ℝ≥0) (G : Kernel) (A : Set Site) (a : Site) :=
  ∑' w, K L β (w - a) * (∑' y : A, G (w - y)) ^ 2

private theorem ssab_row_kernel (L : ℕ) (β : ℝ≥0) (a w : Site) :
    ∑' x : Site, J L (x - a) * (twoPoint L β (w - x) * volumeMoment L β 2 +
        2 * (susceptibility L β * volumeMarkedTwoPoint L β (w - x))) ≤
      2 * (volumeMoment L β 2 * (J L ⋆ᵣ₊ twoPoint L β) (w - a) +
        susceptibility L β * (J L ⋆ᵣ₊ volumeMarkedTwoPoint L β) (w - a)) := by
  have e1 : ∀ f : Site → ℝ≥0∞, (J L ⋆ᵣ₊ f) (w - a) = ∑' x : Site, J L (x - a) * f (w - x) := by
    intro f
    rw [Auxiliary474.addConv_eq_tsum, ← (Equiv.addRight a).tsum_eq
      (fun x : Site => J L (x - a) * f (w - x))]
    refine tsum_congr fun y => ?_
    show J L y * f (w - a - y) = J L (y + a - a) * f (w - (y + a))
    rw [add_sub_cancel_right]
    congr 2
    abel
  have hT : ∑' x : Site, J L (x - a) * (twoPoint L β (w - x) * volumeMoment L β 2) =
      volumeMoment L β 2 * (J L ⋆ᵣ₊ twoPoint L β) (w - a) := by
    rw [e1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by ring
  have hH : ∑' x : Site, J L (x - a) * (susceptibility L β * volumeMarkedTwoPoint L β (w - x)) =
      susceptibility L β * (J L ⋆ᵣ₊ volumeMarkedTwoPoint L β) (w - a) := by
    rw [e1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by ring
  calc _ = ∑' x : Site, (J L (x - a) * (twoPoint L β (w - x) * volumeMoment L β 2) +
        2 * (J L (x - a) * (susceptibility L β * volumeMarkedTwoPoint L β (w - x)))) :=
        tsum_congr fun x => by ring
    _ = volumeMoment L β 2 * (J L ⋆ᵣ₊ twoPoint L β) (w - a) +
        2 * (susceptibility L β * (J L ⋆ᵣ₊ volumeMarkedTwoPoint L β) (w - a)) := by
        rw [tsum_add, hT, ENNReal.tsum_mul_left, hH]
    _ ≤ _ := by
        have hX : volumeMoment L β 2 * (J L ⋆ᵣ₊ twoPoint L β) (w - a) ≤
            2 * (volumeMoment L β 2 * (J L ⋆ᵣ₊ twoPoint L β) (w - a)) := by
          rw [two_mul]; exact le_self_add
        calc _ ≤ 2 * (volumeMoment L β 2 * (J L ⋆ᵣ₊ twoPoint L β) (w - a)) +
              2 * (susceptibility L β * (J L ⋆ᵣ₊ volumeMarkedTwoPoint L β) (w - a)) := by
              gcongr
          _ = _ := by rw [mul_add]

/-- The contact loss numerator is at most the `cross` of `k₂`. -/
private theorem ssab_loss {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Block) :
    ENNReal.ofReal (contactLossNum L β 2 A C) ≤
      cross (fun z => 2 * (volumeMoment L β 2 * (J L ⋆ᵣ₊ twoPoint L β) z +
        susceptibility L β * (J L ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)) A C := by
  unfold contactLossNum
  by_cases hs : Summable fun v => attachWeight L A v *
      ((offMoment L β A 2 v).toReal - (offMoment L β (A ∪ C) 2 v).toReal)
  · have hnn : ∀ v, 0 ≤ attachWeight L A v *
        ((offMoment L β A 2 v).toReal - (offMoment L β (A ∪ C) 2 v).toReal) := fun v =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _) (by
        rw [sub_nonneg]
        exact ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hβ A 2 v).ne
          (Auxiliary227.offMoment_anti Finset.subset_union_left 2 v))
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
    have hpt : ∀ v, ENNReal.ofReal (attachWeight L A v *
        ((offMoment L β A 2 v).toReal - (offMoment L β (A ∪ C) 2 v).toReal)) ≤
        W (J L) A v * ∑ c ∈ C, (twoPoint L β (c - v) * volumeMoment L β 2 +
          2 * (susceptibility L β * volumeMarkedTwoPoint L β (c - v))) := by
      intro v
      rw [ENNReal.ofReal_mul (show 0 ≤ attachWeight L A v from
        Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _), weight]
      refine mul_le_mul_right ?_ _
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ A 2 v).ne,
        ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ (A ∪ C) 2 v).ne]
      refine tsub_le_iff_left.2 ((Auxiliary474.moment_two_step L β A C v).trans ?_)
      refine add_le_add le_rfl (Finset.sum_le_sum fun c _ => ?_)
      rw [EntrySecondDeletion.marked_symm L β v c]
    refine (tsum_le_tsum hpt).trans ?_
    calc _ = ∑' v, ∑ c ∈ C, ∑ a ∈ A, J L (v - a) * (twoPoint L β (c - v) * volumeMoment L β 2 +
          2 * (susceptibility L β * volumeMarkedTwoPoint L β (c - v))) := by
          refine tsum_congr fun v => ?_
          simp only [W, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ c ∈ C, ∑ a ∈ A, ∑' v, J L (v - a) * (twoPoint L β (c - v) * volumeMoment L β 2 +
          2 * (susceptibility L β * volumeMarkedTwoPoint L β (c - v))) := by
          rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          refine Finset.sum_congr rfl fun c _ => ?_
          exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
      _ ≤ _ := by
          unfold cross W
          exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ =>
            ssab_row_kernel L β a c
  · rw [tsum_eq_zero_of_not_summable hs]
    simp

private theorem ssab_swap_cross {f : Kernel} (hf : ∀ x, f (-x) = f x) (A B : Block) :
    cross f B A = cross f A B := by
  unfold cross W
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
    rw [← hf, neg_sub]

variable {L : ℕ} {β : ℝ≥0}
variable (tree : ∀ (A : Finset (Fin 6 → ℤ)) (x y z : Fin 6 → ℤ), percolationMeasure L β
    {ω | y ∈ cluster (closeAt A ω) x ∧ z ∈ cluster (closeAt A ω) x} ≤
    ∑' w : Fin 6 → ℤ, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z))
include tree

private theorem ssab_second_row (g : Kernel) (A : Block) :
    (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B * (∑' b : B.val, W g A b) ^ 2
      ∂percolationMeasure L β) ≤
      ∑' a : (A : Set Site), ssab_diagram L β (g ⋆ᵣ₊ twoPoint L β) A a := by
  let f := W g A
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
    _ ≤ ∑' x, W (J L) A x * ∑' w, twoPoint L β (w - x) *
        W (g ⋆ᵣ₊ twoPoint L β) A w ^ 2 := by
      refine le_trans ?_ (tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun x => x ∉ A)) _)
      refine tsum_le_tsum fun x => ?_
      rw [lintegral_const_mul _ (hm x)]
      refine mul_le_mul_right ((second L β A x f (tree A x)).trans_eq ?_) _
      simp only [f, shift_sum]
    _ = ∑' w, W (K L β) A w * W (g ⋆ᵣ₊ twoPoint L β) A w ^ 2 := by
      simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
      rw [tsum_comm]
      simp only [ENNReal.tsum_mul_right, shift_sum, K]
    _ = _ := by
      rw [Finset.tsum_subtype' A (ssab_diagram L β (g ⋆ᵣ₊ twoPoint L β) A)]
      unfold ssab_diagram
      simp_rw [show ∀ w : Site, (∑' y : (A : Set Site), (g ⋆ᵣ₊ twoPoint L β) (w - y)) =
        W (g ⋆ᵣ₊ twoPoint L β) A w from
        fun w => Finset.tsum_subtype' A (fun y => (g ⋆ᵣ₊ twoPoint L β) (w - y))]
      simp only [W, Finset.sum_mul, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]

private theorem ssab_root_diagram (G : Kernel) :
    (∫⁻ ω, ssab_diagram L β G (cluster ω 0) 0 ∂percolationMeasure L β) ≤
      ∑' z, D L β z * (G ⋆ᵣ₊ twoPoint L β) z ^ 2 := by
  let q := G ⋆ᵣ₊ twoPoint L β
  have hc : closeAt ∅ = fun ω => ω := by funext ω e; simp [closeAt]
  have hm (w : Site) : Measurable fun ω => (∑' y : cluster ω 0, G (w - y)) ^ 2 := by
    have h := (Auxiliary227.measurable_tsum_cluster_closeAt ∅ 0 (fun y => G (w - y))).pow_const 2
    rw [hc] at h
    exact h
  unfold ssab_diagram
  rw [lintegral_tsum]
  swap
  · exact fun w => (measurable_const.mul (hm w)).aemeasurable
  calc
    _ ≤ ∑' w, K L β w * ∑' v, twoPoint L β v * q (w - v) ^ 2 := by
      refine tsum_le_tsum fun w => ?_
      rw [lintegral_const_mul _ (hm w), sub_zero]
      have h := second L β ∅ 0 (fun y => G (w - y)) (tree ∅ 0)
      rw [hc] at h
      simp only [sub_zero] at h
      refine mul_le_mul_right (h.trans_eq (tsum_congr fun v => ?_)) _
      have hv : (∑' y, G (w - y) * twoPoint L β (v - y)) = q (w - v) := by
        rw [show q = G ⋆ᵣ₊ twoPoint L β from rfl, conv_eq,
          ← (Equiv.subLeft w).tsum_eq (fun y => G y * twoPoint L β (w - v - y))]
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

private theorem ssab_diagram_mean (hβ : (β : ℝ≥0∞) < criticalIntensity L) (G : Kernel) :
    (∫⁻ ω, (∑' a : cluster ω 0, ssab_diagram L β G (cluster ω 0) a) /
        ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) ≤
      ∑' z, D L β z * (G ⋆ᵣ₊ twoPoint L β) z ^ 2 := by
  let F : Set Site × Site → ℝ≥0∞ := fun p => ssab_diagram L β G p.1 p.2 / (p.1.encard : ℝ≥0∞)
  have hi (A : Set Site) (a x : Site) : F ((· + x) '' A, a + x) = F (A, a) := by
    dsimp only [F, ssab_diagram]
    rw [(add_left_injective x).encard_image, ← (Equiv.addRight x).tsum_eq]
    congr 1
    refine tsum_congr fun w => ?_
    simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
    rw [tsum_subtype ((· + x) '' A) (fun y => G (w + x - y)),
      tsum_subtype A (fun y => G (w - y)),
      ← (Equiv.addRight x).tsum_eq (((· + x) '' A).indicator (fun y => G (w + x - y)))]
    congr 2
    exact tsum_congr fun y => by
      simp only [Equiv.coe_addRight, Set.indicator_apply, add_sub_add_right_eq_sub]
      simp [Set.image_add_right]
  have he := lintegral_tsum_cluster_of_invariant hβ F hi
  simp only [F, div_eq_mul_inv, ENNReal.tsum_mul_right] at he
  simp only [div_eq_mul_inv]
  rw [he]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (ssab_root_diagram tree G)
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hw
  rw [mul_left_comm, ENNReal.mul_inv_cancel (zero_lt_one.trans_le
    (one_le_encard_cluster ω)).ne' hw, mul_one]

private theorem ssab_squared (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Kernel) (Y : Block → Block → ℝ≥0∞)
    (hl : ∀ A B, Y A B ≤ 2 * cross k A B) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
        finLift (fun A' => finLift (fun B' => Y A' B' ^ 2) B) A) ≤
      2 ^ 2 * ∑' z, D L β z * ((k ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ twoPoint L β) z ^ 2 := by
  let d : ℝ≥0∞ := 2 ^ 2
  have hd : d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  let Φ := fun (B A : Set Site) => (mergeRate L A B *
    finLift (fun A' => finLift (fun B' => Y A' B' ^ 2) B) A) / (A.encard : ℝ≥0∞)
  have hΦ (B A : Set Site) (hb : ¬ B.Finite) : Φ B A = 0 := by
    by_cases ha : A.Finite <;> simp [Φ, finLift, ha, hb]
  unfold rootBracket
  simp_rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine (Auxiliary227.lintegral_pairs_eq_tsum hβ Φ hΦ).trans_le ?_
  refine le_trans ?_ (mul_le_mul_right (ssab_diagram_mean tree hβ (k ⋆ᵣ₊ twoPoint L β)) d)
  rw [lintegral_comp_cluster_eq_tsum hβ (fun A =>
    (∑' a : A, ssab_diagram L β (k ⋆ᵣ₊ twoPoint L β) A a) / (A.encard : ℝ≥0∞)),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm d]
  refine mul_le_mul_right ?_ _
  by_cases ha : A.Nonempty
  · have ha0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← mul_div_assoc,
      mul_comm d, mul_div_assoc, mul_comm _ (d / _)]
    refine le_trans ?_ (mul_le_mul_right (ssab_second_row tree k A) (d / A.card))
    rw [← lintegral_const_mul' _ _ (ENNReal.div_ne_top hd ha0)]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun B => ?_
    by_cases hb : B.val.Finite
    · obtain ⟨C, hc⟩ := hb.exists_finset_coe
      rw [← hc, Finset.tsum_subtype' C (W k A)]
      simp only [Φ, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      refine le_trans (ENNReal.div_le_div_right (mul_le_mul_right (pow_le_pow_left'
        (hl A C) 2) _) _) ?_
      rw [mul_pow]
      unfold d cross
      simp only [div_eq_mul_inv]
      exact le_of_eq (by ring)
    · rw [hΦ _ _ hb]
      exact zero_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    simp [Φ, mergeRate]

omit tree

theorem squared_bound :
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let Site := Fin 6 → ℤ
      let J := fun z => ENNReal.ofReal (interaction L z)
      let χ := susceptibility L β
      let m₂ := volumeMoment L β 2
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let K2 := J ⋆ᵣ₊ τ2
      let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
      let squaredLoss := (1 / 2 : ℝ≥0∞) * rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
          finLift (fun A' => finLift (fun B' =>
            ENNReal.ofReal (contactLossNum L β 2 A' B' + contactLossNum L β 2 B' A') ^ 2) B) A)
      squaredLoss ≤ 2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) := by
  intro L _ β hβ Site J χ m₂ τ τ2 K2 k₂ squaredLoss
  have tree : ∀ (A : Finset (Fin 6 → ℤ)) (x y z : Fin 6 → ℤ), percolationMeasure L β
      {ω | y ∈ cluster (closeAt A ω) x ∧ z ∈ cluster (closeAt A ω) x} ≤
      ∑' w : Fin 6 → ℤ, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z) :=
    fun A => (tree_graph_bounds L β A).2.1
  have hk : ∀ x, k₂ (-x) = k₂ x := by
    intro x
    have hh : ∀ x, volumeMarkedTwoPoint L β (-x) = volumeMarkedTwoPoint L β x := fun x => by
      simpa using EntrySecondDeletion.marked_symm L β 0 x
    show 2 * (m₂ * (J ⋆ᵣ₊ τ) (-x) + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) (-x)) =
      2 * (m₂ * (J ⋆ᵣ₊ τ) x + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) x)
    rw [even_conv (even_J L) (twoPoint_neg L β), even_conv (even_J L) hh]
  have hl : ∀ A B : Block, ENNReal.ofReal (contactLossNum L β 2 A B + contactLossNum L β 2 B A) ≤
      2 * cross k₂ A B := by
    intro A B
    refine (ENNReal.ofReal_add_le).trans ?_
    have h1 := ssab_loss hβ A B
    have h2 := ssab_loss hβ B A
    rw [ssab_swap_cross hk] at h2
    rw [two_mul]
    exact add_le_add h1 h2
  have h := ssab_squared tree hβ k₂ (fun A B =>
    ENNReal.ofReal (contactLossNum L β 2 A B + contactLossNum L β 2 B A)) hl
  rw [conv_assoc] at h
  calc squaredLoss ≤ (1 / 2 : ℝ≥0∞) * (2 ^ 2 * ∑' z, D L β z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) :=
        mul_le_mul_right h _
    _ = _ := by
        rw [← mul_assoc, show (1 / 2 : ℝ≥0∞) * 2 ^ 2 = 2 by
          rw [one_div, pow_two, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
            one_mul]]

end

end EntrySecondAttachmentSplit
end Z6
