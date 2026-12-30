module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Evolution.DeficitPositivityAux

/-!
# Finiteness of the near terms in quadratic evolution

Bound one merger rate by the size of the root cluster, and sum the other over vertices.
Translation invariance then reduces the estimate to moments of two full clusters at fixed sites.
-/

public section
open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary869

abbrev Site := Fin 6 → ℤ

open Classical

private theorem mass {L : ℕ} (hL : 1 ≤ L) (a : Site) :
    ∑' b, ENNReal.ofReal (interaction L (b - a)) = 1 := by
  refine ((Equiv.subRight a).tsum_eq (fun b => ENNReal.ofReal (interaction L b))).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
    PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]

private theorem rate_le {L : ℕ} (hL : 1 ≤ L) (A B : Set Site) :
    mergeRate L A B ≤ (A.encard : ℝ≥0∞) := by
  rw [mergeRate, ← ENNReal.tsum_set_one]
  refine tsum_le_tsum fun a => ?_
  exact (tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun b => ENNReal.ofReal (interaction L (b - (a : Site))))).trans_eq (mass hL a)

private theorem positive {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < flowG L β := by
  -- The exact cancellation for Y on a single edge rules out G = 0.
  let e : Site := Pi.single 0 1
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h 0
  have h := exterior_deletion_loss_nonneg hL hβ {0} {e}
    (by simpa using he.symm) 1 le_rfl
  have hc := h.2.2.2.2.2.2.1
  have hp : 0 < (mergeRate L ({0} : Finset Site) ({e} : Finset Site)).toReal := by
    apply ENNReal.toReal_pos _ h.2.2.2.2.2.1.ne
    apply ne_of_gt
    unfold mergeRate
    refine lt_of_lt_of_le ?_ (le_tsum _ ⟨0, by simp⟩)
    refine lt_of_lt_of_le ?_ (le_tsum _ ⟨e, by simp⟩)
    simpa [e] using ENNReal.ofReal_pos.mpr (Foundations.interaction_single_pos hL)
  refine lt_of_le_of_ne (flowG_nonneg (by simpa using hβ)) fun hz => ?_
  rw [← hc, ← hz, zero_mul, mul_zero] at hp
  exact lt_irrefl _ hp

private noncomputable def row (L k : ℕ) (ω : Bond → Bool) (a : Site) : ℝ≥0∞ :=
  ∑' b, ENNReal.ofReal (interaction L (b - a)) * ((cluster ω b).encard : ℝ≥0∞) ^ k

private theorem row_meas (L k : ℕ) (a : Site) :
    Measurable fun ω => row L k ω a :=
  Measurable.tsum fun b => measurable_const.mul
    ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster b)).pow_const k)

private theorem row_shift (L k : ℕ) (ω : Bond → Bool) (a : Site) :
    row L k (shiftConfig a ω) a = row L k ω 0 := by
  unfold row
  rw [← (Equiv.addRight a).tsum_eq]
  simp only [Equiv.coe_addRight, cluster_shiftConfig, (add_left_injective a).encard_image,
    add_sub_cancel_right, sub_zero]

-- A family of clusters in a subconfiguration may be summed over its disjoint
-- vertex sets. Each such cluster is contained in the full cluster of each vertex.
private theorem row_bound {η ω : Bond → Bool} (hη : η ≤ ω)
    {S : Set (Set Site)} (hS : S ⊆ clusters η) (L k : ℕ) (A : Set Site) :
    (∑' B : S, ((B : Set Site).encard : ℝ≥0∞) ^ k * mergeRate L A B) ≤
      ∑' a : A, row L k ω a := by
  have heq (B : S) (b : (B : Set Site)) : cluster η b = (B : Set Site) := by
    obtain ⟨x, hx⟩ := hS B.property
    exact (cluster_eq_of_mem (show (b : Site) ∈ cluster η x by rw [hx]; exact b.property)).trans hx
  have hd : Set.univ.PairwiseDisjoint (fun B : S => (B : Set Site)) := by
    intro B _ C _ h
    exact Set.disjoint_left.mpr fun b hb hc =>
      h (Subtype.ext ((heq B ⟨b, hb⟩).symm.trans (heq C ⟨b, hc⟩)))
  simp only [mergeRate, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_le_tsum fun a => ?_
  let f := fun b : Site => ENNReal.ofReal (interaction L (b - a)) *
    ((cluster ω b).encard : ℝ≥0∞) ^ k
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun b => b ∈ ⋃ B : S, (B : Set Site))) f)
  rw [tsum_iUnion hd]
  refine tsum_le_tsum fun B => tsum_le_tsum fun b => ?_
  dsimp [f]
  rw [mul_comm]
  have hb : (B : Set Site) ⊆ cluster ω b := (heq B b).symm.subset.trans (cluster_mono hη b)
  gcongr

private theorem at_site (L : ℕ) (β : ℝ≥0) (k : ℕ) (b : Site) :
    (∫⁻ ω, ((cluster ω b).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) =
      volumeMoment L β k := by
  simpa only [zero_add, (add_left_injective b).encard_image, volumeMoment] using
    lintegral_cluster_add L β 0 b (fun K => (K.encard : ℝ≥0∞) ^ k)

private theorem row_integral {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (k : ℕ) (a : Site) :
    (∫⁻ ω, row L k ω a ∂percolationMeasure L β) = volumeMoment L β k := by
  unfold row
  rw [lintegral_tsum]
  swap
  · intro b
    exact (measurable_const.mul
      ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster b)).pow_const k)).aemeasurable
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, at_site]
  rw [ENNReal.tsum_mul_right, mass hL, one_mul]

-- Move the root to the vertex contributing the row. The old root then ranges
-- over the new root cluster and contributes one more factor of its size.
private theorem transport (L : ℕ) (β : ℝ≥0) (k : ℕ) :
    (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ∑' a : cluster ω 0, row L k ω a
        ∂percolationMeasure L β) =
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 * row L k ω 0 ∂percolationMeasure L β := by
  let F (a b : Site) (ω : Bond → Bool) :=
    if a ∈ cluster ω 0 then ((cluster ω 0).encard : ℝ≥0∞) * row L k ω b else 0
  have hm (a b : Site) : Measurable (F a b) :=
    Measurable.ite (measurableSet_mem_cluster a)
      (measurable_encard_cluster.mul (row_meas L k b)) measurable_const
  have step (a : Site) :
      (∫⁻ ω, F a a ω ∂percolationMeasure L β) = ∫⁻ ω, F (-a) 0 ω ∂percolationMeasure L β := by
    rw [← (measurePreserving_shiftConfig L β a).lintegral_comp_emb
      (shiftConfig a).measurableEmbedding]
    refine lintegral_congr fun ω => ?_
    have hs := cluster_shiftConfig a ω (-a)
    rw [neg_add_cancel] at hs
    have ha : a ∈ cluster (shiftConfig a ω) 0 ↔ -a ∈ cluster ω 0 := by
      rw [hs, Set.image_add_right, Set.mem_preimage, add_neg_cancel, mem_cluster_comm ω (-a)]
    simp only [F, ha]
    simp only [hs, (add_left_injective a).encard_image, row_shift]
    split_ifs with h
    · rw [cluster_eq_of_mem h]
    · rfl
  calc
    _ = ∫⁻ ω, ∑' a, F a a ω ∂percolationMeasure L β := by
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.tsum_mul_left, tsum_subtype (cluster ω 0)
        (fun a => ((cluster ω 0).encard : ℝ≥0∞) * row L k ω a)]
      simp only [F, Set.indicator_apply]
    _ = ∫⁻ ω, ∑' a, F (-a) 0 ω ∂percolationMeasure L β := by
      rw [lintegral_tsum fun a => (hm a a).aemeasurable,
        lintegral_tsum fun a => (hm (-a) 0).aemeasurable]
      exact tsum_congr step
    _ = _ := by
      refine lintegral_congr fun ω => ?_
      rw [sq, mul_assoc, ← ENNReal.tsum_set_one (cluster ω 0), ← ENNReal.tsum_mul_right]
      simp only [one_mul, ENNReal.tsum_set_one]
      rw [tsum_subtype (cluster ω 0)
        (fun _ => ((cluster ω 0).encard : ℝ≥0∞) * row L k ω 0)]
      exact (Equiv.neg Site).tsum_eq (fun a => F a 0 ω)

private theorem row_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ∑' a : cluster ω 0, row L k ω a
      ∂percolationMeasure L β) < ⊤ := by
  rw [transport]
  have young (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
    rw [sq, sq]
    rcases le_total x y with h | h
    · exact le_add_left (mul_le_mul_left h _)
    · exact le_add_right (mul_le_mul_right h _)
  calc
    _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 4 + row L (k * 2) ω 0
          ∂percolationMeasure L β := by
      refine lintegral_mono fun ω => ?_
      let x := ((cluster ω 0).encard : ℝ≥0∞) ^ 2
      have he : ((cluster ω 0).encard : ℝ≥0∞) ^ 4 =
          ∑' b, ENNReal.ofReal (interaction L (b - 0)) * x ^ 2 := by
        rw [ENNReal.tsum_mul_right, mass hL, one_mul]
        exact pow_mul _ 2 2
      dsimp only [row]
      rw [he, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_le_tsum fun b => ?_
      rw [mul_left_comm, pow_mul, ← mul_add]
      gcongr
      exact young _ _
    _ < ⊤ := by
      rw [lintegral_add_left (measurable_encard_cluster.pow_const 4), row_integral hL]
      exact ENNReal.add_lt_top.mpr ⟨volumeMoment_lt_top hβ 4, volumeMoment_lt_top hβ _⟩

private theorem near_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (c : ℝ≥0∞) (hc : c < ⊤)
    (f : Set Site → Set Site → ℝ≥0∞)
    (hf : ∀ A B, (B.encard : ℝ≥0∞) * f A B ≤ (B.encard : ℝ≥0∞) ^ k * c) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B *
          (f A B * (mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)))) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) < ⊤ := by
  have hg := positive hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  let d := ENNReal.ofReal (flowG L β * chiReal L β)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hg hχ)).ne'
  have hcd := ENNReal.div_lt_top hc.ne hd
  refine ENNReal.div_lt_top (ne_of_lt ?_)
    (ENNReal.ofReal_pos.mpr (mul_pos hg (sq_pos_of_pos hχ))).ne'
  calc
    _ ≤ ∫⁻ ω, (c / d) * (((cluster ω 0).encard : ℝ≥0∞) *
          ∑' a : cluster ω 0, row L k ω a) ∂percolationMeasure L β := by
      refine lintegral_mono_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
      let A := cluster ω 0
      let S := {B : Set Site | B ∈ clusters ω ∧ B ≠ A}
      have hs : S ⊆ clusters ω := fun _ hB => hB.1
      have ha : (A.encard : ℝ≥0∞) ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one (one_le_encard_cluster ω)).ne'
      apply (ENNReal.div_le_iff ha h).mpr
      refine le_trans (b := c / d * ((A.encard : ℝ≥0∞) *
        ∑' B : S, ((B : Set Site).encard : ℝ≥0∞) ^ k * mergeRate L A B) *
          (A.encard : ℝ≥0∞)) ?_ ?_
      · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun B => ?_
        let a := (A.encard : ℝ≥0∞)
        let b := ((B : Set Site).encard : ℝ≥0∞)
        let w := mergeRate L A B
        change a * b * w * (f A B * (w / d)) ≤ c / d * (a * (b ^ k * w)) * a
        calc
          _ = (b * f A B) * w * (w / d) * a := by ac_rfl
          _ ≤ (b ^ k * c) * w * (a / d) * a := by
            have hw : w ≤ a := rate_le hL A B
            gcongr ?_ * w * (?_ / d) * a
            exact hf A B
          _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
      · have hr := row_bound (le_refl ω) hs L k A
        gcongr
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ hcd.ne]
      exact ENNReal.mul_lt_top hcd (row_finite hL hβ k)

private theorem mark_le (θ : UnitAddTorus (Fin 6)) (B : Set Site) :
    ‖fourierMark θ B‖ₑ ≤ 1 := by
  by_cases hb : B.Finite
  · obtain ⟨A, rfl⟩ := hb.exists_finset_coe
    rw [← ofReal_norm, ENNReal.ofReal_le_one, fourierMark,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
      Finset.tsum_subtype' A (fun x => mFourier x θ), norm_mul, norm_inv, Complex.norm_real,
      Real.norm_natCast]
    have hsum : ‖∑ x ∈ A, mFourier x θ‖ ≤ (A.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_sum (s := A) (fun x _ =>
        (ContinuousMap.norm_coe_le_norm (mFourier x) θ).trans_eq mFourier_norm)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (A.card : ℝ)⁻¹)).trans
      (by by_cases h : A.card = 0 <;> simp [h])
  · simp [fourierMark, Set.Infinite.encard_eq hb]

private theorem contact_integral {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ‖∫ ω, ∑' B : clustersOff A ω,
      (((B : Set Site).encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A B).toReal : ℂ) *
        fourierMark θ B ∂percolationMeasure L β‖ₑ ≤
        A.card * volumeMoment L β 1 := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc
    _ ≤ ∫⁻ ω, ∑' a : (A : Set Site), row L 1 ω a ∂percolationMeasure L β := by
      refine lintegral_mono fun ω => ?_
      have hη : closeAt A ω ≤ ω := by
        intro e
        simp only [closeAt]
        split_ifs <;> simp
      have hs : clustersOff A ω ⊆ clusters (closeAt A ω) := by
        rintro B ⟨x, -, rfl⟩
        exact ⟨x, rfl⟩
      refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_ (row_bound hη hs L 1 A))
      refine tsum_le_tsum fun B => ?_
      have hreal (x : ℝ≥0∞) : ‖(x.toReal : ℂ)‖ₑ ≤ x := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      rw [eNorm_mul, eNorm_mul, pow_one]
      exact (mul_le_of_le_one_right' (mark_le θ B)).trans (mul_le_mul' (hreal _) (hreal _))
    _ = _ := by
      rw [lintegral_tsum fun a : (A : Set Site) => (row_meas L 1 a).aemeasurable]
      simp [row_integral hL]

private theorem residual_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖markResidual L β θ A‖ₑ ≤ ENNReal.ofReal (flowG L β)⁻¹ + ‖markRayleigh L β θ‖ₑ := by
  unfold markResidual
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · by_cases ha : A.Finite
    · obtain ⟨s, rfl⟩ := ha.exists_finset_coe
      have hg := positive hL hβ
      have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
      have hi := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
        (volumeMoment_lt_top hβ 1).ne) (contact_integral hL β θ s)
      rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_natCast, volumeMoment_one, ← chiReal_coe] at hi
      rw [← ofReal_norm, contactOperator, finLift_coe, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ flowG L β * chiReal L β * s.card)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
      by_cases hs : s.card = 0
      · simp [hs, hg.le]
      · apply le_of_eq
        have hsp : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
        field_simp
    · simp [contactOperator, finLift, ha]
  · rw [eNorm_mul]
    exact mul_le_of_le_one_right' (mark_le θ A)

private theorem second_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (K : Set Site) :
    |finLift (centredD2 L β) K| ≤ (flowG L β)⁻¹ +
      |volumeBiasedReal L β (finLift (attachRate L β 2))| := by
  have hg := positive hL hβ
  by_cases hK : K.Finite
  swap
  · simp only [finLift, hK, ↓reduceDIte, abs_zero]
    positivity
  obtain ⟨A, rfl⟩ := hK.exists_finset_coe
  have hsum : (∑' x, ENNReal.ofReal (attachWeight L A x)) = A.card := by
    simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => Bridge.interaction_nonneg L _),
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), mass hL,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnum : attachMoment L β A 2 ≤ A.card * volumeMoment L β 2 := by
    calc
      _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * offMoment L β A 2 x :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A 2 x)
      _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * volumeMoment L β 2 := by
        refine tsum_le_tsum fun x => ?_
        have hx : offMoment L β A 2 x ≤ volumeMoment L β 2 := by
          refine le_trans (lintegral_mono fun ω => ?_) (at_site L β 2 x).le
          gcongr
          exact Auxiliary47.clusterOff_subset_cluster A ω x
        gcongr
      _ = _ := by rw [ENNReal.tsum_mul_right, hsum]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (volumeMoment_lt_top hβ 2).ne) hnum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at ht
  rw [finLift_coe, centredD2]
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  rw [attachRate, abs_of_nonneg (by positivity)]
  let m := (A.card : ℝ) * (volumeMoment L β 2).toReal
  rw [mul_assoc]
  have hm : 0 ≤ m := by unfold m; positivity
  rcases hm.eq_or_lt with h | h
  · change _ / (flowG L β * m) ≤ _
    simp [← h, hg.le]
  · exact (div_le_iff₀ (mul_pos hg h)).mpr
      (ht.trans_eq (inv_mul_cancel_left₀ hg.ne' m).symm)

private theorem normalized_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (B : Set Site) :
    ENNReal.ofReal (normalizedVolume L β B) ≤ (B.encard : ℝ≥0∞) := by
  have hz : 1 ≤ zetaReal L β := one_le_zetaReal (by simpa using hβ)
  exact (ENNReal.ofReal_le_ofReal (div_le_self ENNReal.toReal_nonneg hz)).trans
    ENNReal.ofReal_toReal_le

end Auxiliary869

set_option linter.unusedVariables false in
theorem mark_variance_evolution_c4 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let N := markResidual L β θ
    let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
    let loss := fun A C => finLift (fun A' => finLift (fun C' =>
      ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
    let far := E (fun A C => ‖N C‖ₑ * loss A C)
    let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
    near < ⊤ := by
  refine Auxiliary869.near_finite hL hβ 1
    (ENNReal.ofReal (flowG L β)⁻¹ + ‖markRayleigh L β θ‖ₑ)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, by finiteness⟩)
    (fun A _ => ‖markResidual L β θ A‖ₑ) ?_
  intro A B
  rw [pow_one]
  exact mul_le_mul_right (Auxiliary869.residual_bound hL hβ θ A) _

set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution_c3 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    near < ⊤ := by
  refine Auxiliary869.near_finite hL hβ 2
    (ENNReal.ofReal ((flowG L β)⁻¹ + |volumeBiasedReal L β (finLift (attachRate L β 2))|))
    ENNReal.ofReal_lt_top
    (fun A C => ENNReal.ofReal (normalizedVolume L β C * |finLift (centredD2 L β) A|)) ?_
  intro A B
  rw [ENNReal.ofReal_mul' (abs_nonneg _), sq, mul_assoc]
  exact mul_le_mul_right (mul_le_mul' (Auxiliary869.normalized_le hβ B)
    (ENNReal.ofReal_le_ofReal (Auxiliary869.second_bound hL hβ A))) _

end Z6
