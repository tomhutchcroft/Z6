module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Proofs.MomentGenerator
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# From the deletion square to a marked contact loss

Condition on the root cluster, use Harris with the volume-marked loss, then restore the pair
normalization.
-/

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary1039
open Auxiliary270

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def ell (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Finset Site) :=
  ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
    (offMoment L β A m x - offMoment L β (A ∪ C) m x)

private theorem ell_bound (hL : 1 ≤ L) (β : ℝ≥0) (m : ℕ) (hm : 1 ≤ m)
    (A C : Finset Site) : ell L β m A C ≤ A.card * volumeMoment L β m := by
  calc
    _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * volumeMoment L β m := by
      refine tsum_le_tsum fun x => mul_le_mul_right (tsub_le_self.trans ?_) _
      by_cases hx : x ∈ A
      · rw [offMoment_of_mem L β hx (by omega : m ≠ 0)]
        exact zero_le
      · exact Auxiliary49.offMoment_le_volumeMoment L β A m x hx
    _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary243.weight_sum hL]

/-- The infinite-set value preserves monotonicity and is invisible below criticality. -/
private noncomputable def test (L : ℕ) (β : ℝ≥0) (j m : ℕ) (A : Finset Site)
    (C : Set Site) : ℝ≥0∞ :=
  if C.Finite then (C.encard : ℝ≥0∞) ^ j * finLift (ell L β m A) C else ⊤

private theorem test_meas (L : ℕ) (β : ℝ≥0) (j m : ℕ) (A : Finset Site) :
    Measurable (test L β j m A) := by
  have hc : {C : Set Site | C.Finite}.Countable := by
    apply (Set.countable_range (fun B : Finset Site => (B : Set Site))).mono
    intro C h
    exact ⟨h.toFinset, h.coe_toFinset⟩
  exact Measurable.ite hc.measurableSet
    ((Bridge.measurable_coe_encard.pow_const j).mul (Auxiliary59.measurable_finLift_ennreal _))
    measurable_const

private theorem test_mono (j m : ℕ) (A : Finset Site)
    (hoff : ∀ U D : Finset Site, Disjoint U D → ∀ x,
      offMoment L β (U ∪ D) m x ≤ offMoment L β U m x) :
    Monotone (test L β j m A) := by
  intro C B h
  by_cases hb : B.Finite
  · have hc := hb.subset h
    simp only [test, ite_eq_left hb, ite_eq_left hc, finLift, dite_eq_left hb, dite_eq_left hc]
    refine mul_le_mul' (pow_le_pow_left' (ENat.toENNReal_le.mpr (encard_le_encard h)) j) ?_
    have hs : A ∪ hc.toFinset ⊆ A ∪ hb.toFinset :=
      Finset.union_subset_union (Finset.Subset.refl A) (Set.Finite.toFinset_mono h)
    unfold ell
    refine tsum_le_tsum fun x => mul_le_mul_right (tsub_le_tsub_left ?_ _) _
    rw [← Finset.union_sdiff_of_subset hs]
    exact hoff _ _ Finset.disjoint_sdiff x
  · simp [test, hb]

private theorem test_finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (j m : ℕ) (hm : 1 ≤ m) (A : Finset Site) {C : Set Site} (hc : C.Finite) :
    test L β j m A C ≠ ⊤ := by
  simp only [test, ite_eq_left hc, finLift, dite_eq_left hc]
  have hc' : (C.encard : ℝ≥0∞) ≠ ⊤ := by exact_mod_cast Set.encard_ne_top_iff.mpr hc
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hc')
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (volumeMoment_lt_top hβ m).ne) (ell_bound hL β m hm A _))

private theorem cov_sign (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (m : ℕ) {f : Set Site → ℝ≥0∞}
    (hf : Monotone f) (hfm : Measurable f) (hfin : ∀ {C}, C.Finite → f C ≠ ⊤)
    (u v : Site) (hu : u ∉ A) (hv : v ∉ A)
    (hint : Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m)
        (percolationMeasure L β) ∧
      Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal *
        (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m) (percolationMeasure L β)) :
    0 ≤ covOff L β A f m u v := by
  have hX := hfm.comp (measurable_clusterOff A u)
  have hY := (Bridge.measurable_coe_encard.comp (measurable_clusterOff A v)).pow_const m
  have h1 : ∀ᵐ ω ∂percolationMeasure L β, f (cluster (closeAt A ω) u) ≠ ⊤ := by
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
    exact hfin (hω ⟨_, u, hu, rfl⟩)
  have h2 : ∀ᵐ ω ∂percolationMeasure L β,
      ((cluster (closeAt A ω) v).encard : ℝ≥0∞) ^ m ≠ ⊤ := by
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
    apply ENNReal.pow_ne_top
    have he := Set.encard_ne_top_iff.mpr (hω ⟨_, v, hv, rfl⟩)
    exact_mod_cast he
  apply covOff_nonneg L β A m hf hfm u v
  · exact (integrable_toReal_iff hX.aemeasurable h1).mp hint.1
  · apply (integrable_toReal_iff hY.aemeasurable h2).mp
    simpa only [Function.comp_apply, ENNReal.toReal_pow] using hint.2.1
  · apply (integrable_toReal_iff (hX.mul hY).aemeasurable
      ((h1.and h2).mono fun _ h => ENNReal.mul_ne_top h.1 h.2)).mp
    simpa only [Pi.mul_apply, Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_pow]
      using hint.2.2

private theorem row_moment (L : ℕ) (β : ℝ≥0) (A : Finset Site) (k : ℕ) :
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * (C.val.encard : ℝ≥0∞) ^ k
      ∂percolationMeasure L β) = attachMoment L β A k := by
  let H (C : Set Site) := (C.encard : ℝ≥0∞) ^ k
  have hm (x : {x : Site // x ∉ A}) :
      Measurable fun ω => H (cluster (closeAt A ω) x) :=
    (Bridge.measurable_coe_encard.comp (measurable_clusterOff A x)).pow_const k
  change (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * H C ∂percolationMeasure L β) = _
  simp_rw [cluster_weight_eq_site L A _ H]
  rw [lintegral_tsum (f := fun (x : {x : Site // x ∉ A}) ω =>
    ENNReal.ofReal (attachWeight L A x) * H (cluster (closeAt A ω) x))
    fun x => (measurable_const.mul (hm x)).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_const_mul _ (hm x)]
  simp only [offMoment, clusterOff_of_notMem x.2, H]

private noncomputable def diag (L : ℕ) (β : ℝ≥0) (j m : ℕ) (A : Finset Site) :=
  ∫⁻ ω, ∑' C : clustersOff A ω,
    mergeRate L A C ^ 2 * test L β j m A C * (C.val.encard : ℝ≥0∞) ^ m ∂percolationMeasure L β

private noncomputable def square (L : ℕ) (β : ℝ≥0) (j m : ℕ) (A : Finset Site) :=
  ∫⁻ ω, ∑' C : clustersOff A ω,
    mergeRate L A C * test L β j m A C * finLift (ell L β m A) C ∂percolationMeasure L β

/-- Bound one merger rate by the size of A, the loss by the total attachment
moment bound, and sum the remaining merger rate using the moment of order j+m. -/
private theorem diag_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (j m : ℕ) (hm : 1 ≤ m) (A : Finset Site) :
    diag L β j m A ≤ (A.card : ℝ≥0∞) ^ 3 * (volumeMoment L β m * volumeMoment L β (j+m)) := by
  let d := (A.card : ℝ≥0∞) * (A.card * volumeMoment L β m)
  have hd : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (volumeMoment_lt_top hβ _).ne)
  calc
    _ ≤ ∫⁻ ω, d * ∑' C : clustersOff A ω, mergeRate L A C * (C.val.encard : ℝ≥0∞) ^ (j+m)
          ∂percolationMeasure L β := by
      apply lintegral_mono_ae
      filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun C => ?_
      simp only [test, ite_eq_left (hω C), finLift, dite_eq_left (hω C)]
      rw [pow_add, sq]
      calc
        _ = (mergeRate L A C * ell L β m A (hω C).toFinset) *
            (mergeRate L A C * ((C.val.encard : ℝ≥0∞) ^ j * (C.val.encard : ℝ≥0∞) ^ m)) := by
              ac_rfl
        _ ≤ _ := mul_le_mul_left (mul_le_mul' (Auxiliary243.mergeRate_le_card hL A C)
          (ell_bound hL β m hm A _)) _
    _ = d * attachMoment L β A (j+m) := by
      rw [lintegral_const_mul' _ _ hd, row_moment]
    _ ≤ d * (A.card * volumeMoment L β (j+m)) :=
      mul_le_mul_right (Auxiliary49.attachMoment_le hL β A _) _
    _ = _ := by
      unfold d
      ring

private theorem diag_finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (j m : ℕ) (hm : 1 ≤ m) (A : Finset Site) : diag L β j m A < ⊤ :=
  (diag_bound hL hβ j m hm A).trans_lt (ENNReal.mul_lt_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)).lt_top
    (ENNReal.mul_lt_top (volumeMoment_lt_top hβ _) (volumeMoment_lt_top hβ _)))

private noncomputable def row (L : ℕ) (β : ℝ≥0) (F : Set Site → Set Site → ℝ≥0∞)
    (A : Finset Site) :=
  ∫⁻ ω, ∑' C : clustersOff A ω, (C.val.encard : ℝ≥0∞) * mergeRate L A C * F A C
    ∂percolationMeasure L β

private noncomputable def pair (L : ℕ) (β : ℝ≥0) (F : Set Site → Set Site → ℝ≥0∞) :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * F A C)

/-- Condition on the finite root cluster and average the exterior row. -/
private theorem pair_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hind : CondInd L β)
    (F : Set Site → Set Site → ℝ≥0∞) (hF : ∀ A C, ¬ C.Finite → F A C = 0) :
    pair L β F = ∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
      row L β F A := by
  let H (A C : Set Site) := (C.encard : ℝ≥0∞) * mergeRate L A C * F A C
  let Q (A : Finset Site) (ω : Config) := ∑' C : clustersOff A ω, H A C
  have hQ (A : Finset Site) : Measurable (Q A) :=
    Auxiliary45.measurable_tsum_clustersOff A (H A) fun C hc => by simp [H, hF A C hc]
  have hroot : (fun ω => ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      H (cluster ω 0) C) =ᵐ[percolationMeasure L β] fun ω =>
      ∑' A : Finset Site, {η : Config | cluster η 0 = (A : Set Site)}.indicator (Q A) ω := by
    refine (ae_eq_tsum_indicator_cluster hβ (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, H A C)).trans ?_
    refine Eventually.of_forall fun ω => tsum_congr fun A => ?_
    by_cases h : cluster ω 0 = (A : Set Site)
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_true, Q]
      rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω A h]
      rfl
    · simp [Set.indicator, h]
  unfold pair
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ F, lintegral_congr_ae hroot,
    lintegral_tsum fun A => ((hQ A).indicator (measurableSet_cluster_eq 0 _)).aemeasurable]
  refine tsum_congr fun A => ?_
  have hclose (ω : Config) : Q A (closeAt A ω) = Q A ω := by
    dsimp only [Q]
    rw [Auxiliary45.clustersOff_closeAt]
  have hi := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0 (hind A 0) (Q A) (hQ A)
  simp_rw [hclose] at hi
  rw [mul_comm, ← show (∫⁻ ω, Q A ω ∂percolationMeasure L β) = row L β F A from rfl, ← hi]
  refine lintegral_congr fun ω => ?_
  by_cases hc : cluster ω 0 = (A : Set Site) <;> simp [Set.indicator, hc]

private noncomputable def avg (L : ℕ) (β : ℝ≥0) (i : ℕ) (w : ℝ≥0∞) (g : Finset Site → ℝ≥0∞) :=
  ∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
    ((A.card : ℝ≥0∞) ^ i * (A.card : ℝ≥0∞)⁻¹ * w * g A)

private theorem pair_scaled (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hind : CondInd L β)
    (i : ℕ) (w : ℝ≥0∞) (hw : w ≠ ⊤)
    (F : Set Site → Set Site → ℝ≥0∞) (hF : ∀ A C, ¬ C.Finite → F A C = 0)
    (H : Finset Site → Set Site → ℝ≥0∞)
    (heq : ∀ A : Finset Site, A.Nonempty → ∀ C : Set Site, C.Nonempty → C.Finite →
      (C.encard : ℝ≥0∞) * mergeRate L A C * F A C =
        (A.card : ℝ≥0∞) ^ i * (A.card : ℝ≥0∞)⁻¹ * w * H A C) :
    pair L β F = avg L β i w (fun A =>
      ∫⁻ ω, ∑' C : clustersOff A ω, H A C ∂percolationMeasure L β) := by
  rw [pair_sum hβ hind F hF]
  refine tsum_congr fun A => ?_
  by_cases hA : A.Nonempty
  · have ha : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hA
    have ht : (A.card : ℝ≥0∞) ^ i * (A.card : ℝ≥0∞)⁻¹ * w ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (ENNReal.inv_ne_top.mpr ha)) hw
    rw [← lintegral_const_mul' _ _ ht]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun C => heq A hA C ?_ (hω C)
    obtain ⟨x, _, hx⟩ := C.property
    rw [hx]
    exact ⟨x, mem_cluster_self _ _⟩
  · have hempty : {ω : Config | cluster ω 0 = (A : Set Site)} = ∅ := by
      ext ω
      exact iff_of_false (fun h => hA ⟨0, show 0 ∈ (A : Set Site) from
        (show cluster ω 0 = (A : Set Site) from h) ▸ mem_cluster_self ω 0⟩) id
    rw [hempty, measure_empty, zero_mul, zero_mul]

private theorem avg_finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (i j m : ℕ) (hm : 1 ≤ m) (w : ℝ≥0∞) (hw : w ≠ ⊤) :
    avg L β i w (diag L β j m) < ⊤ := by
  let d := w * (volumeMoment L β m * volumeMoment L β (j+m))
  have hd : d ≠ ⊤ := ENNReal.mul_ne_top hw (ENNReal.mul_ne_top (volumeMoment_lt_top hβ _).ne
    (volumeMoment_lt_top hβ _).ne)
  have heq : volumeMoment L β (i+2) = ∑' A : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} * (A.card : ℝ≥0∞) ^ (i+2) := by
    simpa only [volumeMoment, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
      lintegral_comp_cluster_eq_tsum hβ (fun C => (C.encard : ℝ≥0∞) ^ (i+2))
  refine lt_of_le_of_lt (b := volumeMoment L β (i+2) * d) ?_
    (ENNReal.mul_lt_top (volumeMoment_lt_top hβ _) hd.lt_top)
  rw [heq, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => ?_
  conv_rhs => rw [mul_assoc]
  refine mul_le_mul_right ((mul_le_mul_right (diag_bound hL hβ j m hm A) _).trans ?_) _
  by_cases ha : (A.card : ℝ≥0∞) = 0
  · simp [ha]
  · have hcancel := ENNReal.mul_inv_cancel ha (ENNReal.natCast_ne_top _)
    apply le_of_eq
    calc
      _ = ((A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ((A.card : ℝ≥0∞) ^ (i+2) * d) := by
        unfold d
        ring
      _ = _ := by rw [hcancel, one_mul]

/-- Common coefficient after extracting the root weight a^i / a from each row.
Here z is ζ and r is Gχ, so r times z^(m-1) is G times the m-th moment. -/
private noncomputable def factor (i j m : ℕ) (z r : ℝ≥0∞) :=
  (z⁻¹) ^ (i+j) * (r⁻¹ * (z⁻¹) ^ (m-1)) ^ 2

private theorem factor_finite (i j m : ℕ) {z r : ℝ≥0∞} (hz : z ≠ 0) (hr : r ≠ 0) :
    factor i j m z r ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hz))
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hr)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hz))))

private theorem normalizer_inv (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A : Finset Site) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card))⁻¹ =
      (ENNReal.ofReal (flowG L β * chiReal L β))⁻¹ *
        (ENNReal.ofReal (zetaReal L β))⁻¹ ^ (m-1) * (A.card : ℝ≥0∞)⁻¹ := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hr := mul_pos hG (chiReal_pos hb)
  rw [ENNReal.ofReal_mul (mul_nonneg hG.le ENNReal.toReal_nonneg), ENNReal.ofReal_natCast,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl ENNReal.ofReal_ne_top)]
  rcases hm with rfl | rfl
  · simp [volumeMoment_one, chiReal]
  · rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ, ← mul_assoc,
      ENNReal.ofReal_mul hr.le,
      ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top)]
    simp

private theorem square_alg (i j m : ℕ) (a b W e z r n : ℝ≥0∞)
    (ha : a ≠ 0) (hat : a ≠ ⊤) (hb : b ≠ 0) (hbt : b ≠ ⊤)
    (hn : n⁻¹ = r⁻¹ * (z⁻¹) ^ (m-1) * a⁻¹) :
    b * W * ((a / z) ^ i * (b / z) ^ j * (a / b) * (e / n) ^ 2) =
      a ^ i * a⁻¹ * factor i j m z r * (W * (b ^ j * e) * e) := by
  simp only [div_eq_mul_inv, hn, factor]
  calc
    _ = (b * b⁻¹) * (a * a⁻¹) *
        (a ^ i * a⁻¹ * ((z⁻¹) ^ (i+j) * (r⁻¹ * (z⁻¹) ^ (m-1)) ^ 2) *
          (W * (b ^ j * e) * e)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel ha hat, ENNReal.mul_inv_cancel hb hbt, one_mul, one_mul]

private theorem diag_alg (i j m : ℕ) (hm : 1 ≤ m) (a b W e z r n : ℝ≥0∞)
    (hn : n⁻¹ = r⁻¹ * (z⁻¹) ^ (m-1) * a⁻¹) :
    b * W * ((a / z) ^ i * (b / z) ^ (j+m-1) * (W / r) * (e / n)) =
      a ^ i * a⁻¹ * factor i j m z r * (W ^ 2 * (b ^ j * e) * b ^ m) := by
  rw [show j+m-1 = j+(m-1) by omega, show b ^ m = b ^ (m-1) * b by
    rw [← pow_succ, Nat.sub_add_cancel hm]]
  simp only [div_eq_mul_inv, hn, factor]
  ring

private noncomputable def loss (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Set Site) :=
  finLift (fun A' => finLift (fun C' => ell L β m A' C' /
    ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A

private theorem loss_infinite (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Set Site) (hc : ¬ C.Finite) :
    loss L β m A C = 0 := by simp [loss, finLift, hc]

private theorem loss_eq (L : ℕ) (β : ℝ≥0) (m : ℕ) (A : Finset Site) (C : Set Site)
    (hc : C.Finite) :
    loss L β m A C = finLift (ell L β m A) C /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card) := by
  rw [loss, finLift_coe]
  simp only [finLift, dite_eq_left hc]

private theorem normalized (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hind : CondInd L β) (hG : 0 < flowG L β)
    (i j m : ℕ) (hm : m = 1 ∨ m = 2)
    (hcompare : ∀ A, square L β j m A ≤ diag L β j m A) :
    let z := ENNReal.ofReal (zetaReal L β)
    let r := ENNReal.ofReal (flowG L β * chiReal L β)
    let d := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let Z (A : Set Site) := (A.encard : ℝ≥0∞) / z
    let rhs := pair L β (fun A C => Z A ^ i * Z C ^ (j+m-1) *
      (mergeRate L A C / r) * loss L β m A C) / d
    rhs < ⊤ ∧ pair L β (fun A C => Z A ^ i * Z C ^ j *
      ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss L β m A C ^ 2) / d ≤ rhs := by
  intro z r d Z rhs
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hz : z ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (one_le_zetaReal hb))).ne'
  have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG (chiReal_pos hb))).ne'
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos (chiReal_pos hb) 2))).ne'
  have hm' : 1 ≤ m := by omega
  let w := factor i j m z r
  have hw : w ≠ ⊤ := factor_finite i j m hz hr
  have hright : rhs = avg L β i w (diag L β j m) / d := by
    unfold rhs
    congr 1
    refine pair_scaled hβ hind i w hw _ (fun A C hc => by simp [loss_infinite L β m A C hc])
      (fun A C => mergeRate L A C ^ 2 * test L β j m A C * (C.encard : ℝ≥0∞) ^ m) ?_
    intro A _ C _ hc
    rw [loss_eq L β m A C hc, test, ite_eq_left hc]
    simp only [Z, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact diag_alg i j m hm' _ _ _ _ z r _ (normalizer_inv hβ hG A m hm)
  have hleft : pair L β (fun A C => Z A ^ i * Z C ^ j *
      ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss L β m A C ^ 2) =
      avg L β i w (square L β j m) := by
    refine pair_scaled hβ hind i w hw _ (fun A C hc => by simp [loss_infinite L β m A C hc])
      (fun A C => mergeRate L A C * test L β j m A C * finLift (ell L β m A) C) ?_
    intro A hA C hC hc
    rw [loss_eq L β m A C hc, test, ite_eq_left hc]
    simp only [Z, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact square_alg i j m _ _ _ _ z r _ (by exact_mod_cast Finset.card_ne_zero.mpr hA)
      (ENNReal.natCast_ne_top _) (by exact_mod_cast encard_ne_zero.mpr hC)
      (by exact_mod_cast encard_ne_top_iff.mpr hc) (normalizer_inv hβ hG A m hm)
  rw [hright, hleft]
  refine ⟨ENNReal.div_lt_top (avg_finite hL hβ i j m hm' w hw).ne hd,
    ENNReal.div_le_div_right ?_ _⟩
  exact tsum_le_tsum fun A => mul_le_mul_right (mul_le_mul_right (hcompare A) _) _

end Auxiliary1039

open Auxiliary1039

set_option linter.unusedVariables false in
theorem pair_deletion_square_le_marked_contact_loss_of_inputs
    (h_attachment_deletion_covariance_identity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m) (f : Set (Fin 6 → ℤ) → ℝ≥0∞),
    let Site := Fin 6 → ℤ
    let j := attachWeight L A
    let ell (C : Finset Site) :=
      ∑' x : Site, ENNReal.ofReal (j x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let lhs := ∫⁻ ω, ∑' C : clustersOff A ω,
      mergeRate L A C * f C * finLift ell C ∂percolationMeasure L β
    let diag := ∫⁻ ω, ∑' C : clustersOff A ω,
      mergeRate L A C ^ 2 * f C * ((C : Set Site).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β
    let roots := {x : Site // x ∉ A ∧ 0 < j x}
    let cov (u v : roots) := j u * j v * covOff L β A f m u v
    diag < ⊤ →
      (∀ u v : roots,
        Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal) (percolationMeasure L β) ∧
        Integrable (fun ω => (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m)
          (percolationMeasure L β) ∧
        Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal *
          (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m) (percolationMeasure L β)) ∧
      (∀ u : roots, Summable (cov u)) ∧ Summable (fun u : roots => ∑' v : roots, cov u v) ∧
      lhs < ⊤ ∧ lhs.toReal = diag.toReal - ∑' u : roots, ∑' v : roots, cov u v)
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
    let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
    let Lm := ℓ.toReal / normalizer
    let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
    (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
    ℓ < ⊤ ∧
    Summable (fun x => attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
    ℓ.toReal = ∑' x, attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
    0 ≤ ℓ.toReal ∧
    mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
    (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (i j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
                  let rhs := E (fun A C => mark i (j + m - 1) A C * Y A C * loss m A C)
                  rhs < ⊤ ∧ E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤ rhs := by
  refine ⟨1, ?_⟩
  intro L hL T _ β hβ _ _ Site G χ ζ E Y Z ell loss ratio mark m hm
  have hG := Auxiliary818.flowG_pos_of_normalization hβ (h_moment_generator L hL β hβ).2.1
  refine normalized hL hβ (h_cluster_conditioning_indep L β) hG i j m hm ?_
  intro A
  have hm' : 1 ≤ m := by omega
  have hd := diag_finite hL hβ j m hm' A
  have hmono : Monotone (test L β j m A) :=
    test_mono j m A fun U D hUD x =>
      ((h_exterior_deletion_loss_nonneg L hL β hβ U D hUD m hm').1 x).1
  obtain ⟨hint, _, _, hs, he⟩ := h_attachment_deletion_covariance_identity
    L hL β hβ A m hm' (test L β j m A) hd
  apply (ENNReal.toReal_le_toReal hs.ne hd.ne).mp
  rw [he]
  refine sub_le_self _ (tsum_nonneg fun u => tsum_nonneg fun v => ?_)
  exact mul_nonneg (mul_nonneg u.property.2.le v.property.2.le)
    (cov_sign hβ A m hmono (test_meas L β j m A) (test_finite hL hβ j m hm' A)
      u v u.property.1 v.property.1 (hint u v))

end Z6
