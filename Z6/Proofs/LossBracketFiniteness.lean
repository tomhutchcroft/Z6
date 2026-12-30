module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Evolution.DeficitPositivityAux

/-!
# Finiteness of the deletion terms in quadratic evolution

We dominate the sum over clusters by a sum over interaction endpoints, then move the first
endpoint to the origin.
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary870

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

variable {L : ℕ} {β : ℝ≥0}

/-- The deletion lemma recovers a strictly positive singleton merger rate
after multiplication by the normalizer, so the nonnegative flow cannot vanish. -/
private theorem positive_G (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < flowG L β := by
  refine (flowG_nonneg (by simpa using hβ)).lt_of_ne ?_
  intro he
  let e : Site := Pi.single 0 1
  have he0 : (0 : Site) ≠ e := fun h => by simpa [e] using congrFun h 0
  have hd : Disjoint ({0} : Finset Site) {e} := by simpa using he0
  have hy := (exterior_deletion_loss_nonneg hL hβ _ _ hd 1 le_rfl).2.2.2.2.2.2.1
  have hr : mergeRate L ({0} : Finset Site) ({e} : Finset Site) =
      ENNReal.ofReal (interaction L e) := by
    simp [mergeRate, tsum_fintype]
  have hp : 0 < interaction L e := Foundations.interaction_single_pos hL
  simp only [← he, hr, ENNReal.toReal_ofReal hp.le, zero_mul, mul_zero] at hy
  exact hp.ne hy

private noncomputable def J (L : ℕ) (z : Site) := ENNReal.ofReal (interaction L z)

private theorem total_J (hL : 1 ≤ L) : ∑' z, J L z = 1 := by
  unfold J
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
    PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]

private noncomputable def vol (ω : Config) (x : Site) : ℝ≥0∞ := (cluster ω x).encard

private theorem measurable_vol (x : Site) : Measurable fun ω => vol ω x :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)

private theorem moment (L : ℕ) (β : ℝ≥0) (k : ℕ) (x : Site) :
    ∫⁻ ω, vol ω x ^ k ∂percolationMeasure L β = volumeMoment L β k := by
  simpa only [zero_add, (add_left_injective x).encard_image, vol, volumeMoment] using
    lintegral_cluster_add L β 0 x (fun K => (K.encard : ℝ≥0∞) ^ k)

private noncomputable def row (L : ℕ) (k : ℕ) (ω : Config) (x : Site) :=
  ∑' z : Site, J L z * vol ω (z + x) ^ k

private theorem measurable_row (L k : ℕ) (x : Site) : Measurable fun ω => row L k ω x :=
  Measurable.tsum fun z => measurable_const.mul ((measurable_vol (z + x)).pow_const k)

private theorem row_mean (hL : 1 ≤ L) (β : ℝ≥0) (k : ℕ) (x : Site) :
    ∫⁻ ω, row L k ω x ∂percolationMeasure L β = volumeMoment L β k := by
  unfold row
  rw [lintegral_tsum (f := fun z ω => J L z * vol ω (z + x) ^ k) fun z =>
    (measurable_const.mul ((measurable_vol (z + x)).pow_const k)).aemeasurable]
  conv_rhs => rw [← one_mul (volumeMoment L β k), ← total_J hL, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun z => ?_
  rw [lintegral_const_mul' (J L z) _ ENNReal.ofReal_ne_top, moment]

/-- Counting each endpoint at most once also applies to clusters off a deleted set. -/
private theorem row_bound (L : ℕ) (ω η : Config) (hle : η ≤ ω)
    (A : Set Site) (S : Set (Set Site)) (hs : S ⊆ clusters η) :
    ∑' C : S, (C.val.encard : ℝ≥0∞) * mergeRate L A C.val ≤
      ∑' a : A, row L 1 ω a := by
  let p : (Σ C : S, ↥C.val) → Site := fun q => q.2.val
  have hp (q : Σ C : S, ↥C.val) : cluster η (p q) = q.1.val := by
    obtain ⟨x, hx⟩ := hs q.1.property
    exact (cluster_eq_of_mem (show p q ∈ cluster η x by rw [hx]; exact q.2.property)).trans hx
  have hi : Function.Injective p := by
    rintro ⟨C, b⟩ ⟨D, d⟩ h
    have hCD : C = D := Subtype.ext ((hp ⟨C, b⟩).symm.trans
      ((congrArg (cluster η) h).trans (hp ⟨D, d⟩)))
    subst D
    exact congrArg (Sigma.mk C) (Subtype.ext h)
  unfold mergeRate
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_le_tsum fun a => ?_
  rw [← tsum_sigma]
  let g := fun b : Site => vol ω b * J L (b - a.val)
  calc
    _ ≤ ∑' q, g (p q) := by
      refine tsum_le_tsum fun q => mul_le_mul_left ?_ _
      rw [← hp q]
      exact ENat.toENNReal_le.mpr (Set.encard_le_encard (cluster_mono hle _))
    _ ≤ ∑' b, g b := tsum_comp_le_tsum_of_injective hi g
    _ = row L 1 ω a := by
      rw [← (Equiv.addRight a.val).tsum_eq g]
      apply tsum_congr
      intro z
      simp [g, mul_comm]

private theorem vol_shift (a : Site) (ω : Config) (x : Site) :
    vol (shiftConfig a ω) (x + a) = vol ω x := by
  simp only [vol, cluster_shiftConfig, (add_left_injective a).encard_image]

private theorem row_shift (L : ℕ) (a : Site) (ω : Config) :
    row L 1 (shiftConfig a ω) a = row L 1 ω 0 := by
  simp only [row, vol_shift, add_zero]

/-- Reroot the row at the first endpoint, keeping the entire configuration. -/
private theorem reroot (L : ℕ) (β : ℝ≥0) :
    ∫⁻ ω, vol ω 0 * ∑' a : cluster ω 0, row L 1 ω a ∂percolationMeasure L β =
      ∫⁻ ω, vol ω 0 ^ 2 * row L 1 ω 0 ∂percolationMeasure L β := by
  classical
  let S := fun a : Site => {ω : Config | a ∈ cluster ω 0}
  have hs (a : Site) : MeasurableSet (S a) :=
    Bridge.measurable_cluster 0 (measurableSet_mem a)
  let F := fun a : Site => (S a).indicator (fun ω => vol ω a * row L 1 ω a)
  let H := fun a : Site => (S (-a)).indicator (fun ω => vol ω 0 * row L 1 ω 0)
  have he (a : Site) :
      ∫⁻ ω, F a ω ∂percolationMeasure L β = ∫⁻ ω, H a ω ∂percolationMeasure L β := by
    rw [← (measurePreserving_shiftConfig L β a).lintegral_comp_emb
      (shiftConfig a).measurableEmbedding]
    refine lintegral_congr fun ω => ?_
    have ha : shiftConfig a ω ∈ S a ↔ ω ∈ S (-a) := by
      simpa only [S, Set.mem_ofPred_eq, zero_add, neg_add_cancel, mem_cluster_comm ω (-a) 0]
        using add_mem_cluster_shiftConfig_iff a ω (-a) 0
    have hv : vol (shiftConfig a ω) a = vol ω 0 := by simpa using vol_shift a ω 0
    simp only [F, H, Set.indicator_apply, ha, hv, row_shift]
  have hf (ω : Config) : vol ω 0 * ∑' a : cluster ω 0, row L 1 ω a = ∑' a, F a ω := by
    rw [← ENNReal.tsum_mul_left, tsum_subtype (cluster ω 0) (fun a => vol ω 0 * row L 1 ω a)]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ cluster ω 0
    · simp [F, S, ha, vol, cluster_eq_of_mem ha]
    · simp [F, S, ha]
  have hh (ω : Config) : vol ω 0 ^ 2 * row L 1 ω 0 = ∑' a, H a ω := by
    rw [sq, mul_assoc, show vol ω 0 * (vol ω 0 * row L 1 ω 0) =
        ∑' _ : cluster ω 0, vol ω 0 * row L 1 ω 0 from (ENNReal.tsum_set_const _ _).symm,
      tsum_subtype (cluster ω 0) (fun _ => vol ω 0 * row L 1 ω 0),
      ← (Equiv.neg Site).tsum_eq]
    simp only [H, S, Set.indicator_apply, Set.mem_ofPred_eq, Equiv.neg_apply]
  simp_rw [hf, hh]
  rw [lintegral_tsum (f := F) fun a =>
        (((measurable_vol a).mul (measurable_row L 1 a)).indicator (hs a)).aemeasurable,
      lintegral_tsum (f := H) fun a =>
        (((measurable_vol 0).mul (measurable_row L 1 0)).indicator (hs (-a))).aemeasurable]
  exact tsum_congr he

/-- After rerooting, each interaction-weighted product of volumes is bounded
by the fourth power at the origin plus the square at the other endpoint. -/
private theorem mixed_finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∫⁻ ω, vol ω 0 * ∑' a : cluster ω 0, row L 1 ω a ∂percolationMeasure L β < ⊤ := by
  rw [reroot]
  calc
    _ ≤ ∫⁻ ω, vol ω 0 ^ 4 + row L 2 ω 0 ∂percolationMeasure L β := by
      refine lintegral_mono fun ω => ?_
      have hb (u v : ℝ≥0∞) : u ^ 2 * v ≤ u ^ 4 + v ^ 2 := by
        rcases le_total v (u ^ 2) with h | h
        · exact (mul_le_mul_right h _).trans (by rw [← pow_add]; exact le_self_add)
        · exact (mul_le_mul_left h _).trans (by rw [← sq]; exact le_add_self)
      unfold row
      rw [← ENNReal.tsum_mul_left]
      conv_rhs =>
        lhs
        rw [← mul_one (vol ω 0 ^ 4), ← total_J hL, ← ENNReal.tsum_mul_left]
      rw [← tsum_add]
      refine tsum_le_tsum fun z => ?_
      rw [pow_one, mul_left_comm, mul_comm (vol ω 0 ^ 4), ← mul_add]
      exact mul_le_mul_right (hb _ _) _
    _ < ⊤ := by
      rw [lintegral_add_left ((measurable_vol 0).pow_const 4), moment, row_mean hL]
      exact ENNReal.add_lt_top.mpr ⟨volumeMoment_lt_top hβ _, volumeMoment_lt_top hβ _⟩

/-- A factor growing at most linearly in the first volume is integrable
under the pair bracket. -/
private theorem pair_finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → Set Site → ℝ≥0∞) {D : ℝ≥0∞} (hD : D < ⊤)
    (hf : ∀ A C, (A : Set Site).Nonempty → (C : Set Site).Nonempty →
      f A C ≤ (A.encard : ℝ≥0∞) * D) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) < ⊤ := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  refine ENNReal.div_lt_top ?_ (ENNReal.ofReal_pos.mpr
    (mul_pos (positive_G hL hβ) (sq_pos_of_pos hχ))).ne'
  suffices rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) ≤
      ∫⁻ ω, (vol ω 0 * ∑' a : cluster ω 0, row L 1 ω a) * D ∂percolationMeasure L β by
    rw [lintegral_mul_const' _ _ hD.ne] at this
    exact (this.trans_lt (ENNReal.mul_lt_top (mixed_finite hL hβ) hD)).ne
  refine lintegral_mono fun ω => ENNReal.div_le_of_le_mul ?_
  let A := cluster ω 0
  let S := {C : Set Site | C ∈ clusters ω ∧ C ≠ A}
  have hrow := row_bound L ω ω le_rfl A S (fun _ h => h.1)
  calc
    _ ≤ ∑' C : S, vol ω 0 * ((C.val.encard : ℝ≥0∞) * mergeRate L A C) * D * vol ω 0 := by
      refine tsum_le_tsum fun C => ?_
      have hc : C.val.Nonempty := by
        obtain ⟨x, hx⟩ := C.property.1
        exact ⟨x, hx ▸ mem_cluster_self ω x⟩
      refine (mul_le_mul_right (hf A C ⟨0, mem_cluster_self ω 0⟩ hc) _).trans_eq ?_
      rw [mul_assoc _ _ (mergeRate L _ _), mul_comm _ D, ← mul_assoc]
      rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hrow _) _) _

/-- A common estimate for the loss numerator and the attachment moment. -/
private theorem weighted_bound (hL : 1 ≤ L) (β : ℝ≥0) (m : ℕ) (A : Finset Site)
    (f : Site → ℝ≥0∞) (hf : ∀ x, f x ≤ offMoment L β A m x) :
    ∑' x, ENNReal.ofReal (attachWeight L A x) * f x ≤ volumeMoment L β m * A.card := by
  have hx (x : Site) : f x ≤ volumeMoment L β m := by
    refine (hf x).trans ?_
    rw [← moment L β m x]
    refine lintegral_mono fun ω => pow_le_pow_left' ?_ _
    exact ENat.toENNReal_le.mpr (Set.encard_le_encard (Auxiliary47.clusterOff_subset_cluster A ω x))
  have hj (a : Site) : ∑' x, J L (x - a) = 1 :=
    ((Equiv.subRight a).tsum_eq (J L)).trans (total_J hL)
  calc
    _ ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) * volumeMoment L β m :=
      tsum_le_tsum fun x => mul_le_mul_right (hx x) _
    _ = _ := by
      rw [ENNReal.tsum_mul_right, mul_comm]
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      change volumeMoment L β m * ∑ a ∈ A, ∑' x, J L (x - a) = _
      simp [hj]

private theorem normalized_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) (A : Finset Site) {u : ℝ≥0∞} (hu : u ≤ volumeMoment L β m * A.card) :
    u / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card) ≤
      ENNReal.ofReal (flowG L β)⁻¹ := by
  have hG := positive_G hL hβ
  apply ENNReal.div_le_of_le_mul
  refine hu.trans_eq ?_
  rw [ENNReal.ofReal_inv_of_pos hG, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hG.le, ENNReal.ofReal_toReal (volumeMoment_lt_top hβ m).ne,
    ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hG).ne' ENNReal.ofReal_ne_top, one_mul]

private theorem lift_bound {R : Type} [Zero R] (f : Finset Site → R)
    (g : R → ℝ≥0∞) {d : ℝ≥0∞} (hg : g 0 = 0) (hf : ∀ A, g (f A) ≤ d) (K : Set Site) :
    g (finLift f K) ≤ d := by
  unfold finLift
  split
  · exact hf _
  · rw [hg]; exact bot_le

private theorem loss_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) (A C : Set Site) :
    finLift (fun A' => finLift (fun C' =>
        (∑' x, ENNReal.ofReal (attachWeight L A' x) *
          (offMoment L β A' m x - offMoment L β (A' ∪ C') m x)) /
          ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A ≤
      ENNReal.ofReal (flowG L β)⁻¹ := by
  refine lift_bound _ id rfl (fun A' => ?_) A
  refine lift_bound _ id rfl (fun C' => ?_) C
  exact normalized_bound hL hβ m A'
    (weighted_bound hL β m A' _ fun _ => tsub_le_self)

private theorem centered_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (C : Set Site) :
    ENNReal.ofReal |finLift (centredD2 L β) C| ≤ ENNReal.ofReal (flowG L β)⁻¹ +
      ENNReal.ofReal |volumeBiasedReal L β (finLift (attachRate L β 2))| := by
  refine lift_bound _ (fun r : ℝ => ENNReal.ofReal |r|) (by simp) (fun A => ?_) C
  unfold centredD2
  refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _))
  have hu : attachMoment L β A 2 ≤ volumeMoment L β 2 * A.card := by
    unfold attachMoment
    exact (tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A 2 x)).trans
        (weighted_bound hL β 2 A _ (fun _ => le_rfl))
  have hG := positive_G hL hβ
  rw [attachRate, abs_of_nonneg (by positivity), mul_right_comm,
    ← ENNReal.toReal_ofReal (show 0 ≤ flowG L β * (volumeMoment L β 2).toReal * A.card by
      positivity), ← ENNReal.toReal_div]
  exact ENNReal.ofReal_toReal_le.trans (normalized_bound hL hβ 2 A hu)

private theorem mark_bound (θ : UnitAddTorus (Fin 6)) (C : Set Site) :
    ‖fourierMark θ C‖ₑ ≤ 1 := by
  have hs : ‖∑' x : C, mFourier (x : Site) θ‖ₑ ≤ (C.encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun x => ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (ContinuousMap.norm_coe_le_norm (mFourier (x : Site)) θ).trans_eq mFourier_norm
  by_cases hc : 0 < (C.encard : ℝ≥0∞).toReal
  · rw [fourierMark, eNorm_mul, ← ofReal_norm, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hc.le, ENNReal.ofReal_inv_of_pos hc]
    refine (mul_le_mul_right hs _).trans_eq ?_
    obtain ⟨h0, ht⟩ := ENNReal.toReal_pos_iff.mp hc
    rw [ENNReal.ofReal_toReal ht.ne, ENNReal.inv_mul_cancel h0.ne' ht.ne]
  · have he := le_antisymm (not_lt.mp hc) ENNReal.toReal_nonneg
    simp [fourierMark, he]

private theorem contact_integral (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site)
    (θ : UnitAddTorus (Fin 6)) :
    ‖∫ ω, ∑' B : clustersOff A ω,
      (((B : Set Site).encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A B).toReal : ℂ) *
        fourierMark θ B ∂percolationMeasure L β‖ₑ ≤ volumeMoment L β 1 * A.card := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc
    _ ≤ ∫⁻ ω, ∑' a : (A : Set Site), row L 1 ω a ∂percolationMeasure L β := by
      refine lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm.trans ?_
      have hsub : clustersOff A ω ⊆ clusters (closeAt A ω) := by
        rintro B ⟨x, _, rfl⟩
        exact ⟨x, rfl⟩
      have hle : closeAt A ω ≤ ω := by
        classical
        intro e
        simp only [closeAt]
        split <;> simp
      refine le_trans (tsum_le_tsum fun B => ?_) (row_bound L ω _ hle A _ hsub)
      rw [eNorm_mul, eNorm_mul]
      simp only [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
        ENNReal.toReal_nonneg]
      rw [ofReal_norm]
      exact (mul_le_mul' (mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le)
        (mark_bound θ B)).trans_eq (mul_one _)
    _ = _ := by
      rw [lintegral_tsum (f := fun a : (A : Set Site) => fun ω => row L 1 ω a)
        fun a => (measurable_row L 1 a).aemeasurable]
      simp_rw [row_mean hL]
      rw [ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, mul_comm]

private theorem residual_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (C : Set Site) :
    ‖markResidual L β θ C‖ₑ ≤ ENNReal.ofReal (flowG L β)⁻¹ + ‖markRayleigh L β θ‖ₑ := by
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · unfold contactOperator
    refine lift_bound _ (fun z : ℂ => ‖z‖ₑ) (by simp) (fun A => ?_) C
    by_cases ha : A.card = 0
    · simp [ha]
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
    have hG := positive_G hL hβ
    have hd : 0 < flowG L β * chiReal L β * A.card := by positivity
    rw [eNorm_mul, ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le,
      ENNReal.ofReal_inv_of_pos hd, mul_comm, ← div_eq_mul_inv, chiReal_coe,
      ← volumeMoment_one]
    exact normalized_bound hL hβ 1 A (contact_integral hL β A θ)
  · rw [eNorm_mul]
    exact (mul_le_mul_right (mark_bound θ C) _).trans_eq (mul_one _)

private theorem size_lower {A : Set Site} (ha : A.Nonempty) : 1 ≤ (A.encard : ℝ≥0∞) := by
  exact_mod_cast ENat.toENNReal_le.mpr (Set.one_le_encard_iff_nonempty.mpr ha)

private theorem extend_bound {A : Set Site} (ha : A.Nonempty) (d : ℝ≥0∞) :
    d ≤ (A.encard : ℝ≥0∞) * d :=
  (one_mul d).symm.le.trans (mul_le_mul_left (size_lower ha) _)

private theorem size_ratio (A : Set Site) {C : Set Site} (hc : C.Nonempty) :
    (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞) ≤ A.encard :=
  ENNReal.div_le_of_le_mul ((extend_bound hc _).trans_eq (mul_comm _ _))

private theorem weighted_centered (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Set Site) :
    ENNReal.ofReal (normalizedVolume L β A * |finLift (centredD2 L β) C|) ≤
      (A.encard : ℝ≥0∞) * (ENNReal.ofReal (flowG L β)⁻¹ +
        ENNReal.ofReal |volumeBiasedReal L β (finLift (attachRate L β 2))|) := by
  have hz : 1 ≤ zetaReal L β := one_le_zetaReal (by simpa using hβ)
  have hz' := zero_lt_one.trans_le hz
  rw [normalizedVolume, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' ((ENNReal.ofReal_le_ofReal
    (div_le_self ENNReal.toReal_nonneg hz)).trans ENNReal.ofReal_toReal_le)
      (centered_bound hL hβ C)

end Auxiliary870

open Auxiliary870

set_option linter.unusedVariables false in
theorem mark_variance_evolution_c3 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
    far < ⊤ := by
  intro Site N Avar E ℓ loss
  refine pair_finite hL hβ (fun A C => ‖N C‖ₑ * loss A C)
    (D := (ENNReal.ofReal (flowG L β)⁻¹ + ‖markRayleigh L β θ‖ₑ) *
      ENNReal.ofReal (flowG L β)⁻¹) ?_ ?_
  · exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, eNorm_lt_top⟩) ENNReal.ofReal_lt_top
  intro A C ha _
  exact (mul_le_mul' (residual_bound hL hβ θ C)
    (loss_bound hL hβ 1 A C)).trans (extend_bound ha _)

set_option linter.unusedVariables false in
theorem mark_variance_evolution_c5 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
    sq < ⊤ := by
  intro Site N Avar E ℓ loss
  refine pair_finite hL hβ (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
    (D := ENNReal.ofReal (flowG L β)⁻¹ ^ 2)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ?_
  intro A C _ hc
  exact mul_le_mul' (size_ratio A hc) (pow_le_pow_left' (loss_bound hL hβ 1 A C) _)

set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution_c4 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
    far < ⊤ := by
  intro Site n₁ n₂ Tn₂ Z eta E ℓ loss
  refine pair_finite hL hβ (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    (D := (ENNReal.ofReal (flowG L β)⁻¹ +
      ENNReal.ofReal |volumeBiasedReal L β (finLift (attachRate L β 2))|) *
      ENNReal.ofReal (flowG L β)⁻¹) ?_ ?_
  · exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top
  intro A C ha _
  exact (mul_le_mul' (centered_bound hL hβ C)
    (loss_bound hL hβ 2 A C)).trans (extend_bound ha _)

set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution_c5 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
    far₁ < ⊤ := by
  intro Site n₁ n₂ Tn₂ Z eta E ℓ loss
  refine pair_finite hL hβ (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    (D := (ENNReal.ofReal (flowG L β)⁻¹ +
      ENNReal.ofReal |volumeBiasedReal L β (finLift (attachRate L β 2))|) *
      ENNReal.ofReal (flowG L β)⁻¹) ?_ ?_
  · exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top
  intro A C _ _
  rw [← mul_assoc (A.encard : ℝ≥0∞)]
  exact mul_le_mul' (weighted_centered hL hβ A C) (loss_bound hL hβ 1 A C)

set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution_c6 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
    sq < ⊤ := by
  intro Site n₁ n₂ Tn₂ Z eta E ℓ loss
  refine pair_finite hL hβ (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    (D := ENNReal.ofReal (flowG L β)⁻¹ ^ 2)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ?_
  intro A C _ hc
  exact mul_le_mul' (size_ratio A hc) (pow_le_pow_left' (loss_bound hL hβ 2 A C) _)

end Z6
