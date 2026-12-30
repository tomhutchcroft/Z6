module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.Rerooting

/-!
# Finiteness of the two subcritical variances

We bound both exterior sums using full clusters at the attachment sites. The factor of the seed
size then cancels in the normalization.
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary868

private abbrev Site := Fin 6 → ℤ

private theorem biased_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ≥0∞) (c : ℝ)
    (hf : ∀ A : Finset Site, f A ≤ ENNReal.ofReal c) :
    volumeBiased L β f < ⊤ := by
  apply ENNReal.div_lt_top _ (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  refine ne_of_lt (lt_of_le_of_lt ?_
    (ENNReal.mul_lt_top (susceptibility_lt_top hβ) (show ENNReal.ofReal c < ⊤ from
      ENNReal.ofReal_lt_top)))
  unfold susceptibility
  rw [← lintegral_mul_const _ measurable_encard_cluster]
  apply lintegral_mono_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have hfin := Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp (lt_top_iff_ne_top.mpr hω))
  exact mul_le_mul_right (by simpa using hf hfin.toFinset) _

-- Translation invariance removes the dependence of each full moment on the site.
private theorem full_attachment {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) (k : ℕ) :
    (∫⁻ ω, ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
      ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) =
      A.card * volumeMoment L β k := by
  have hm (x : Site) : Measurable fun ω : Bond → Bool =>
      ((cluster ω x).encard : ℝ≥0∞) ^ k :=
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const k
  rw [lintegral_tsum]
  swap
  · exact fun x => (measurable_const.mul (hm x)).aemeasurable
  calc
    _ = ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k := by
      refine tsum_congr fun x => ?_
      rw [lintegral_const_mul _ (hm x)]
      congr 1
      simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using
        lintegral_cluster_add L β 0 x (fun K => (K.encard : ℝ≥0∞) ^ k)
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      congr 1
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _)]
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      conv_rhs => rw [← mul_one (A.card : ℝ≥0∞), ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine ((Equiv.subRight a).tsum_eq (fun z => ENNReal.ofReal (interaction L z))).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
        PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]

private theorem mark_bound (θ : UnitAddTorus (Fin 6)) (B : Set Site) :
    ‖fourierMark θ B‖ ≤ 1 := by
  rw [fourierMark, norm_mul, norm_inv, Complex.norm_of_nonneg ENNReal.toReal_nonneg]
  by_cases hb : (B.encard : ℝ≥0∞).toReal = 0
  · simp [hb]
  have hfin : B.Finite := Set.encard_ne_top_iff.mp (fun h => hb (by simp [h]))
  let varianceFinitenessC2Fintype := hfin.fintype
  rw [inv_mul_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)), mul_one,
    tsum_fintype, Set.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Set.toFinset_card]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : B, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [mFourier_norm] using ContinuousMap.norm_coe_le_norm (mFourier x.val) θ
    _ = _ := by simp

-- A vertex determines its exterior cluster, so extending the sum to all sites
-- and restoring the deleted edges gives an upper bound.
private theorem exterior_bound (L : ℕ) (A : Finset Site) (ω : Bond → Bool) :
    (∑' B : clustersOff A ω, (B.val.encard : ℝ≥0∞) * mergeRate L A B) ≤
      ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * (cluster ω x).encard := by
  let vertex : (Σ B : clustersOff A ω, B.val) → Site := fun p => p.2.val
  have hblock (p : Σ B : clustersOff A ω, B.val) :
      cluster (closeAt A ω) (vertex p) = p.1.val := by
    have hp : vertex p ∈ p.1.val := p.2.property
    obtain ⟨x, _, h⟩ := p.1.property
    rw [h] at hp ⊢
    exact cluster_eq_of_mem hp
  have hinj : Function.Injective vertex := by
    intro p q hpq
    have he : p.1 = q.1 := Subtype.ext (by rw [← hblock p, hpq, hblock q])
    rcases p with ⟨B, x⟩
    rcases q with ⟨C, y⟩
    change B = C at he
    subst C
    exact congrArg (Sigma.mk B) (Subtype.ext hpq)
  calc
    _ = ∑' p : Σ B : clustersOff A ω, B.val,
        ENNReal.ofReal (attachWeight L A (vertex p)) * (p.1.val.encard : ℝ≥0∞) := by
      rw [tsum_sigma']
      refine tsum_congr fun B => ?_
      change _ = ∑' x : B.val, ENNReal.ofReal (attachWeight L A x) * (B.val.encard : ℝ≥0∞)
      rw [ENNReal.tsum_mul_right, mul_comm, mergeRate, tsum_comm]
      congr 1
      refine tsum_congr fun x => ?_
      rw [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
      exact Finset.tsum_subtype A (fun a => ENNReal.ofReal (interaction L (x.val - a)))
    _ ≤ _ := by
      refine le_trans (tsum_le_tsum ?_) (tsum_comp_le_tsum_of_injective hinj
        (fun x => ENNReal.ofReal (attachWeight L A x) * (cluster ω x).encard))
      intro p
      obtain ⟨x, hx, he⟩ := p.1.property
      have hs : p.1.val ⊆ cluster ω x := by
        rw [he, ← clusterOff_of_notMem hx]
        exact Auxiliary47.clusterOff_subset_cluster A ω x
      have hv : vertex p ∈ cluster ω x := hs p.2.property
      dsimp only
      rw [cluster_eq_of_mem hv]
      exact mul_le_mul_right (ENat.toENNReal_le.mpr (Set.encard_le_encard hs)) _

private theorem mark_integral_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ‖∫ ω, ∑' B : clustersOff A ω, (((B.val.encard : ℝ≥0∞).toReal : ℂ) *
      ((mergeRate L A B).toReal : ℂ) * fourierMark θ B) ∂percolationMeasure L β‖ ≤
      A.card * (volumeMoment L β 1).toReal := by
  have htop := ENNReal.mul_lt_top (ENNReal.natCast_lt_top A.card) (volumeMoment_lt_top hβ 1)
  rw [← ENNReal.toReal_natCast, ← ENNReal.toReal_mul, ← toReal_eNorm]
  apply ENNReal.toReal_mono htop.ne
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← full_attachment hL]
  apply lintegral_mono
  intro ω
  simp only [pow_one]
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans (tsum_le_tsum ?_) (exterior_bound L A ω))
  intro B
  dsimp only
  have hmark : ‖fourierMark θ B‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (mark_bound θ B)).trans_eq ENNReal.ofReal_one
  rw [eNorm_mul, eNorm_mul, ← ofReal_norm, ← ofReal_norm,
    Complex.norm_of_nonneg ENNReal.toReal_nonneg, Complex.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (mul_le_of_le_one_right zero_le hmark).trans
    (mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le)

private theorem second_moment_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (attachMoment L β A 2).toReal ≤ A.card * (volumeMoment L β 2).toReal := by
  have htop := ENNReal.mul_lt_top (ENNReal.natCast_lt_top A.card) (volumeMoment_lt_top hβ 2)
  rw [← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono htop.ne
  rw [← full_attachment hL, attachMoment, lintegral_tsum]
  · refine le_trans (tsum_le_tsum ?_) (tsum_comp_le_tsum_of_injective
      (Subtype.val_injective (p := fun x : Site => x ∉ A)) _)
    intro x
    dsimp only
    rw [lintegral_const_mul _ (show Measurable (fun ω : Bond → Bool =>
      ((cluster ω x).encard : ℝ≥0∞) ^ 2) from
        (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const 2)]
    unfold offMoment
    apply mul_le_mul_right
    refine lintegral_mono fun ω => ?_
    gcongr
    exact Auxiliary47.clusterOff_subset_cluster A ω x
  · exact fun x => (measurable_const.mul ((Bridge.measurable_coe_encard.comp
      (Bridge.measurable_cluster x)).pow_const 2)).aemeasurable

-- The bound also holds for the empty seed, with Lean's total division.
private theorem normalized_bound {x m : ℝ} {n : ℕ} (h : x ≤ n * m) (hm : 0 ≤ m) (g : ℝ) :
    x / |g * n| ≤ m / |g| := by
  rw [abs_mul, Nat.abs_cast, mul_comm, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg g)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hm
  · exact (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by rwa [mul_comm])

end Auxiliary868

-- Some of the local definitions below are not used in this statement.
set_option linter.unusedVariables false in
theorem mark_variance_evolution_c2 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
    markVariance L β θ < ⊤ := by
  change markVariance L β θ < ⊤
  let c := (volumeMoment L β 1).toReal / |flowG L β * chiReal L β| + ‖markRayleigh L β θ‖
  apply Auxiliary868.biased_finite hβ _ (c ^ 2)
  intro A
  have hc : ‖contactOperator L β (fourierMark θ) A‖ ≤
      (volumeMoment L β 1).toReal / |flowG L β * chiReal L β| := by
    rw [contactOperator, finLift_coe, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      inv_mul_eq_div]
    exact Auxiliary868.normalized_bound (Auxiliary868.mark_integral_bound hL hβ θ A)
      ENNReal.toReal_nonneg _
  have hN : ‖markResidual L β θ A‖ ≤ c := by
    unfold markResidual
    refine (norm_sub_le _ _).trans (add_le_add hc ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary868.mark_bound θ A)
  change ‖markResidual L β θ A‖ₑ ^ 2 ≤ _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hN 2)

-- Some of the local definitions below are not used in this statement.
set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution_c2 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
    eta2 L β < ⊤ := by
  change eta2 L β < ⊤
  let m := (volumeMoment L β 2).toReal
  let c := m / |flowG L β * m| + |volumeBiasedReal L β (finLift (attachRate L β 2))|
  apply Auxiliary868.biased_finite hβ _ (c ^ 2)
  intro A
  have ha : |attachRate L β 2 A| ≤ m / |flowG L β * m| := by
    rw [attachRate, abs_div, abs_of_nonneg ENNReal.toReal_nonneg, mul_right_comm]
    exact Auxiliary868.normalized_bound (Auxiliary868.second_moment_bound hL hβ A) ENNReal.toReal_nonneg _
  have hn : |centredD2 L β A| ≤ c :=
    (abs_sub _ _).trans (add_le_add_left ha _)
  rw [finLift_coe]
  apply ENNReal.ofReal_le_ofReal
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hn 2

end Z6
