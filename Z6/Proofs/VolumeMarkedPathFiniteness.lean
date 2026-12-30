module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.PeelingActualContactPathsAux
import Z6.Proofs.PhasedOuterIntegrabilityAux2
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux

/-!
# Finiteness of volume-marked paths

Peeling controls the moments of each position on the open path. The closing edge costs at most the
size of its initial cluster. The two residual kernels have polynomial growth, so the subcritical
path integrability estimate applies.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary889

private abbrev Site := Fin 6 → ℤ
private abbrev Shape := Finset Site
private abbrev Tuple (n : ℕ) := Fin n → Shape
private abbrev Config := Bond → Bool
variable {L : ℕ} {β : ℝ≥0}

open Auxiliary151 in
private theorem marginal (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (F : Set Site → ℝ≥0∞)
    (hs : ∀ z A, F ((· + z) '' A) = F A) (n : ℕ) (i : Fin (n+1)) :
    mass L β n (fun p => F (p i)) ≤
      ENNReal.ofReal (flowG L β)⁻¹ ^ n * volumeBiased L β F := by
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  induction n with
  | zero => simpa [show i = 0 by omega] using (mass_zero hb F).le
  | succ n ih =>
    have step (j : Fin (n+1)) (k : Fin (n+1)) :
        mass L β n (fun p => ENNReal.ofReal (D L β (p k)) * F (p j)) ≤
          ENNReal.ofReal (flowG L β)⁻¹ ^ (n+1) * volumeBiased L β F := by
      rw [pow_succ', mul_assoc]
      refine le_trans (b := mass L β n (fun p => ENNReal.ofReal (flowG L β)⁻¹ * F (p j)))
        (mass_mono fun p => mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (Auxiliary49.finLift_attachRate_one_bounds hL hb hG (p k)).2) _) ?_
      rw [mass_const_mul hb _ (fun p => F (p j))]
      exact mul_le_mul_right (ih j) _
    cases i using Fin.cases with
    | zero => exact (peel_right hL hb hG hχ n (fun p => F (p 0))).trans (step 0 _)
    | succ j => exact (peel_left hL hb hG hχ n (fun p => F (p j)) (fun z p => hs z _)).trans (step j _)

open Auxiliary151 in
private theorem cycle_finite (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {m : ℕ} (a : Fin (m+1) → ℕ) : cycleSum L β (m+1) a < ⊤ := by
  have hg := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  let F (K : Set Site) := (K.encard : ℝ≥0∞) ^ (∑ i, a i)
  have hs : volumeBiased L β F ≠ ⊤ := by
    simp only [volumeBiased, F, ← pow_succ']
    exact (ENNReal.div_lt_top (volumeMoment_lt_top hb _).ne
      (zero_lt_one.trans_le (one_le_susceptibility L β)).ne').ne
  -- Sum the one-position bounds before comparing the cycle integrands.
  have hsum (s : Finset (Fin (m+1))) :
      mass L β m (fun p => ∑ i ∈ s, F (p i)) < ⊤ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mass, rootBracket, mul_zero, tsum_zero, ENNReal.zero_div,
        lintegral_zero, ENNReal.zero_lt_top]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [mass_add hb (fun p => F (p i)) (fun p => ∑ j ∈ s, F (p j))]
      exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (marginal hL hb hg F
        (fun z K => by simp only [F, (add_left_injective z).encard_image]) m i)
        (by finiteness), ih⟩
  have hu : 0 < ENNReal.ofReal (cycleUnitT L β m) := by unfold cycleUnitT; positivity
  have ht := ENNReal.mul_lt_top (hsum Finset.univ)
    (ENNReal.ofReal_lt_top (r := cycleUnitT L β m))
  unfold mass at ht
  rw [ENNReal.div_mul_cancel hu.ne' ENNReal.ofReal_ne_top] at ht
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ht
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  apply ENNReal.div_le_div_right
  refine tsum_le_tsum fun A => mul_le_mul' ?_ ?_
  · have hr (i : Fin m) : finRotate (m+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [cycleWeight, Fin.prod_univ_castSucc, mul_comm]
    simp only [hr]
    apply mul_le_mul_left
    refine le_trans ?_ (le_mul_of_one_le_left (by simp) (one_le_encard_cluster ω))
    obtain ⟨x, hx⟩ := A.property.1 (Fin.last m)
    have hf : (A.val (Fin.last m)).Finite := hx ▸ hω x
    simpa only [hf.coe_toFinset, hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe] using
      Auxiliary243.mergeRate_le_card hL hf.toFinset (A.val (finRotate (m+1) (Fin.last m)))
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun j => (A.val j).encard) Finset.univ_nonempty
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => F (A.val j)) (by intros; simp) hi)
    unfold F
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun j hj => pow_le_pow_left' (ENat.toENNReal_le.mpr (hmax j hj)) _

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private def Poly (f : Tuple n → ℝ) : Prop :=
  ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ A, ∀ Q : ℝ, 1 ≤ Q →
    (∀ i, ((A i).card : ℝ) ≤ Q) → |f A| ≤ C * Q ^ p

-- Restrict the complex test to nonempty roots so that even the empty window
-- satisfies the size bound. All tuples contributing to the sum have such a root.
private theorem poly_integ (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {f : Tuple n → ℝ} (hf : Poly f) :
    Integrable (fun ω => F16.pathSum L n f ω (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) := by
  obtain ⟨p, C, hC, hf⟩ := hf
  let g (A : Tuple n) : ℂ := if (A 0).Nonempty then (f A : ℂ) else 0
  have h (Q : Shape) (A : Tuple n) (ha : ∀ i, A i ⊆ Q) : ‖g A‖ ≤ C * (Q.card : ℝ)^p := by
    unfold g
    split_ifs with h0
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hf A _ (by exact_mod_cast (h0.mono (ha 0)).card_pos)
        fun i => by exact_mod_cast Finset.card_le_card (ha i)
    · rw [norm_zero]; positivity
  apply (Integrable.iff_ofReal (𝕜 := ℂ)).mpr
  refine (Auxiliary877.integrable_path_row hL hb g hC p h).congr (Eventually.of_forall fun ω => ?_)
  dsimp only
  change _ = ((F16.pathSum L n f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ)
  rw [Complex.ofReal_div]
  congr 1
  unfold F16.pathSum finLift
  split_ifs with he
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun A => ?_
    have h0 : (A.val 0).Nonempty := by
      refine ⟨0, show (0 : Site) ∈ (A.val 0 : Set Site) from ?_⟩
      rw [show (A.val 0 : Set Site) = (he.toFinset : Set Site) from A.property.2.2,
        he.coe_toFinset]
      exact mem_cluster_self _ _
    simp [g, h0, Complex.real_smul]
  · simp

private theorem weighted {ι : Type} (hL : 1 ≤ L) (A : Shape) {x : ι → Site}
    (hx : Function.Injective x) (f : ι → ℝ) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) :
    |∑' i, attachWeight L A (x i) * f i| ≤ A.card * C := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  have hu := tsum_comp_le_tsum_of_injective hx (fun a => ENNReal.ofReal (attachWeight L A a))
  refine le_trans ?_ (mul_le_mul_left (hu.trans_eq (Auxiliary243.weight_sum hL A)) (ENNReal.ofReal C))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i => ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (attachWeight_nonneg ..),
    Real.eNorm_eq_ofReal_abs]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hf i)) _

private theorem weighted₂ {ι : Type} (hL : 1 ≤ L) (A B : Shape) {x : ι → Site}
    (hx : Function.Injective x) (f : ι → ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i j, |f i j| ≤ C) :
    |∑' i, ∑' j, attachWeight L A (x i) * attachWeight L B (x j) * f i j| ≤
      A.card * (B.card * C) := by
  simp_rw [mul_assoc, tsum_mul_left]
  exact weighted hL A hx _ (by positivity) fun i => weighted hL B hx _ hc (hf i)

private theorem deficit_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (A B U : Shape) :
    |pathEndDeficit L β A B U 1 m| ≤ A.card * (B.card *
      ((volumeMoment L β 1).toReal * (volumeMoment L β m).toReal)) := by
  apply weighted₂ hL A B (Function.injective_id) (offDeficit L β U 1 m) (by positivity)
  intro u v
  refine le_trans (abs_of_nonneg (Auxiliary47.offDeficit_nonneg hb U 1 m le_rfl m.property u v)).le ?_
  exact Auxiliary271.offDeficit_le hb _ _ _ le_rfl m.property u v

private theorem delta_bound (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (U B : Shape) (x : Site) :
    |momentDeletionIncrement L β U B m x| ≤ (volumeMoment L β m).toReal := by
  have h (D : Shape) : (offMoment L β D m x).toReal ≤ (volumeMoment L β m).toReal :=
    ENNReal.toReal_mono (volumeMoment_lt_top hb _).ne
      (Auxiliary271.offMoment_le_vol β D m m.ne_zero x)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h U),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (h _)⟩

-- Both the attachment and deletion numerators are bounded by the same
-- multiple of the cluster size. This estimate also covers an empty cluster.
private theorem normalized {x b : ℝ} {k : ℕ} (d : ℝ) (hb : 0 ≤ b)
    (hx : |x| ≤ k * b) : |x / (d * k)| ≤ b / |d| := by
  rw [abs_div, abs_mul, Nat.abs_cast]
  by_cases hk : (k : ℝ) = 0
  · rw [hk, mul_zero, div_zero]; positivity
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans_eq ?_
  rw [mul_comm (k : ℝ), mul_div_mul_right _ _ hk]

private theorem residual_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : Shape, |contactResidual L β m A B| ≤ C := by
  let M := (volumeMoment L β m).toReal
  have hm : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨(M / |flowG L β * M| + |volumeBiasedReal L β (finLift (attachRate L β m))|) +
    M / |flowG L β * chiReal L β * zetaReal L β ^ ((m : ℕ) - 1)|, by positivity, fun A B => ?_⟩
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add_left ?_ _)) ?_)
  · rw [attachRate, mul_right_comm]
    apply normalized _ hm
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (volumeMoment_lt_top hb _).ne)
      (Auxiliary49.attachMoment_le hL β A m)
    simpa only [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, M] using ht
  exact normalized _ hm (weighted hL A Function.injective_id (momentDeletionIncrement L β A B m)
    hm (delta_bound hb m A B))

private theorem lift_bound {D : ℝ} (hd : 0 ≤ D) {k : ℕ} {f : Shape → ℝ}
    (hf : ∀ B, |f B| ≤ D * (B.card : ℝ) ^ k) (B : Set Site) :
    ‖finLift f B‖ₑ ≤ ENNReal.ofReal D * (B.encard : ℝ≥0∞) ^ k := by
  unfold finLift
  split_ifs with h
  · rw [Real.eNorm_eq_ofReal_abs, h.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hd]
    exact ENNReal.ofReal_le_ofReal (hf _)
  simp

private theorem root_pair_bound (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Shape) (u v : Site) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) {f g : Shape → ℝ}
    (hf : ∀ B, |f B| ≤ C * (B.card : ℝ) ^ 2) (hg : ∀ B, |g B| ≤ D * (B.card : ℝ) ^ 2) :
    |∫ ω, finLift f (clusterOff U ω u) + finLift g (clusterOff U ω v) ∂percolationMeasure L β| ≤
      (C + D) * (volumeMoment L β 2).toReal := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hc hd,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hb _).ne, add_mul]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun ω =>
    (eNorm_add_le _ _).trans (add_le_add (lift_bound hc hf _) (lift_bound hd hg _))).trans ?_)
  have hm (x : Site) : Measurable fun ω => ((clusterOff U ω x).encard : ℝ≥0∞) ^ 2 :=
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)).pow_const 2
  have hm' : Measurable fun ω => ENNReal.ofReal C * ((clusterOff U ω u).encard : ℝ≥0∞) ^ 2 :=
    measurable_const.mul (hm u)
  rw [lintegral_add_left hm', lintegral_const_mul _ (hm u), lintegral_const_mul _ (hm v)]
  exact add_le_add (mul_le_mul_right (Auxiliary271.offMoment_le_vol β U 2 (by decide) u) _)
    (mul_le_mul_right (Auxiliary271.offMoment_le_vol β U 2 (by decide) v) _)

-- Rewrite the exterior sum over clusters as a sum over their vertices.
private theorem row_data (hL : 1 ≤ L) (β : ℝ≥0) (U W : Shape) (k : ℕ) :
    let R := fun ω => ∑' Y : clustersOff U ω, mergeRate L W Y * (Y.val.encard : ℝ≥0∞) ^ k
    Measurable R ∧
    (∫⁻ ω, R ω ∂percolationMeasure L β) ≤ W.card * volumeMoment L β k := by
  dsimp only
  let w (x : {x : Site // x ∉ U}) := ENNReal.ofReal (attachWeight L W x)
  have h (ω : Config) : (∑' Y : clustersOff U ω,
        mergeRate L W Y * (Y.val.encard : ℝ≥0∞) ^ k) =
      ∑' x : {x : Site // x ∉ U}, w x * ((clusterOff U ω x).encard : ℝ≥0∞) ^ k := by
    simp_rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
    rw [Auxiliary49.tsum_clustersOff_vertices U ω (fun B x => ENNReal.ofReal (attachWeight L W x) *
      (B.encard : ℝ≥0∞) ^ k)]
    exact tsum_congr fun x => by rw [clusterOff_of_notMem x.property]
  have hm (x : {x : Site // x ∉ U}) : Measurable fun ω =>
      w x * ((clusterOff U ω x).encard : ℝ≥0∞) ^ k :=
    measurable_const.mul ((Auxiliary49.measurable_off_cluster_card U x).pow_const k)
  simp_rw [h]
  refine ⟨Measurable.tsum hm, ?_⟩
  rw [lintegral_tsum (fun x => (hm x).aemeasurable)]
  have hw := tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x => x ∉ U))
    (fun a => ENNReal.ofReal (attachWeight L W a))
  refine le_trans ?_ (mul_le_mul_left (hw.trans_eq (Auxiliary243.weight_sum hL W)) (volumeMoment L β k))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [lintegral_const_mul _ ((Auxiliary49.measurable_off_cluster_card U x).pow_const k)]
  exact mul_le_mul_right (Auxiliary49.offMoment_le_volumeMoment L β U k x x.property) _

private theorem domain_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U W : Shape) (k : ℕ) (f : Shape → ℝ) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ B, |f B| ≤ C) :
    |∫ ω, ∑' Y : clustersOff U ω, ((mergeRate L W Y).toReal *
      ((Y.val.encard : ℝ≥0∞).toReal) ^ k) * finLift f Y ∂percolationMeasure L β| ≤
      W.card * (volumeMoment L β k).toReal * C := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hb _).ne]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans (b :=
    ∫⁻ ω, (∑' Y : clustersOff U ω, mergeRate L W Y * (Y.val.encard : ℝ≥0∞) ^ k) *
        ENNReal.ofReal C ∂percolationMeasure L β) (lintegral_mono fun ω => ?_) ?_)
  · rw [← ENNReal.tsum_mul_right]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun Y => ?_)
    rw [eNorm_mul, ← ENNReal.toReal_pow, ← ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul' ENNReal.ofReal_toReal_le ?_
    simpa using lift_bound hc (k := 0) (f := f) (by simpa using hf) Y
  obtain ⟨hm, ht⟩ := row_data hL β U W k
  rw [lintegral_mul_const _ hm]
  exact mul_le_mul_left ht _

section
omit [NeZero n]

private theorem poly_mul {f g : Tuple n → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun A => f A * g A) := by
  obtain ⟨p, C, hc, hf⟩ := hf
  obtain ⟨q, D, hd, hg⟩ := hg
  refine ⟨p+q, C * D, by positivity, fun A Q hQ ha => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hf A Q hQ ha) (hg A Q hQ ha) (abs_nonneg _) ((abs_nonneg _).trans (hf A Q hQ ha))

private theorem poly_add {f g : Tuple n → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun A => f A + g A) := by
  obtain ⟨p, C, hc, hf⟩ := hf
  obtain ⟨q, D, hd, hg⟩ := hg
  refine ⟨p+q, C + D, by positivity, fun A Q hQ ha => ?_⟩
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hf A Q hQ ha).trans ?_) ((hg A Q hQ ha).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by omega)) hc
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by omega)) hd

private theorem poly_sub {f g : Tuple n → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun A => f A - g A) := by
  simp_rw [sub_eq_add_neg]
  apply poly_add hf
  simpa only [Poly, abs_neg] using hg

private theorem poly_card (i : Fin n) : Poly (fun A : Tuple n => ((A i).card : ℝ)) :=
  ⟨1, 1, zero_le_one, fun A Q _ h => by simpa using h i⟩

private theorem poly_chord (hL : 1 ≤ L) :
    Poly (fun A : Tuple n =>
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal) := by
  refine ⟨1, n * (n : ℝ), by positivity, fun A Q hQ ha => ?_⟩
  have hq := zero_le_one.trans hQ
  rw [abs_of_nonneg (by positivity), pow_one, mul_assoc]
  refine (Finset.sum_le_card_nsmul _ _ (n * Q) fun j _ => ?_).trans_eq (by simp)
  refine (Finset.sum_le_card_nsmul _ _ Q fun l _ => ?_).trans ?_
  · have ht := ENNReal.toReal_mono (by finiteness) (Auxiliary243.mergeRate_le_card hL (A j) (A l))
    rw [ENNReal.toReal_natCast] at ht
    exact ht.trans (ha j)
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hq
  exact_mod_cast (Finset.card_le_univ (Finset.univ.filter (j < ·))).trans_eq (Fintype.card_fin n)
end

private theorem poly_end (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) :
    Poly (fun A : Tuple n => pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 m) := by
  let D := (volumeMoment L β 1).toReal * (volumeMoment L β m).toReal
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨2, D, hd, fun A Q hQ ha => (deficit_bound hL hb m _ _ _).trans ?_⟩
  rw [sq, mul_comm D, mul_assoc]
  have hq := zero_le_one.trans hQ
  exact mul_le_mul (ha _) (mul_le_mul_of_nonneg_right (ha _) hd) (by positivity) hq

-- Use exponent zero for the union rate and one for the marked position.
private theorem poly_dm (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (i : Option (Fin n)) :
    Poly (fun A : Tuple n =>
      let U := pathUnion A
      let F (D : Shape) := pathEndDeficit L β (A 0) (A (Fin.rev 0)) D 1 m
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => F (U ∪ Y') - F U) Y ∂percolationMeasure L β) := by
  let W (A : Tuple n) := i.elim (pathUnion A) A
  let k := i.elim 0 (fun _ => 1)
  let D := (volumeMoment L β 1).toReal * (volumeMoment L β m).toReal
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨3, n * (volumeMoment L β k).toReal * (2 * D), by positivity, fun A Q hQ ha => ?_⟩
  have hq := zero_le_one.trans hQ
  have hw : ((W A).card : ℝ) ≤ n * Q := by
    have hu : ((pathUnion A).card : ℝ) ≤ n * Q := by
      have ht : (pathUnion A).card ≤ ∑ j, (A j).card := Finset.card_biUnion_le
      refine le_trans (by exact_mod_cast ht : ((pathUnion A).card : ℝ) ≤
        ↑(∑ j, (A j).card)) ?_
      rw [Nat.cast_sum]
      exact (Finset.sum_le_card_nsmul _ _ Q fun j _ => ha j).trans_eq (by simp)
    unfold W
    cases i with
    | none => exact hu
    | some j => exact (ha j).trans (le_mul_of_one_le_left hq
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)))
  let F (U : Shape) := pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
  have hf (U) : |F U| ≤ Q * (Q * D) := (deficit_bound hL hb m _ _ _).trans
    (mul_le_mul (ha _) (mul_le_mul_of_nonneg_right (ha _) hd) (by positivity) hq)
  have h := domain_bound hL hb (pathUnion A) (W A) k
    (fun B => F (pathUnion A ∪ B) - F (pathUnion A)) (by positivity : 0 ≤ Q * (Q * D) + Q * (Q * D))
    (fun _ => (abs_sub _ _).trans (add_le_add (hf _) (hf _)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (ENNReal.toReal_nonneg (a := volumeMoment L β k)))
    (by positivity : 0 ≤ Q * (Q * D) + Q * (Q * D))).trans_eq (by ring))
  cases i <;> simpa only [W, k, Option.elim, pow_zero, pow_one, mul_one, F] using h

private theorem poly_root (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (gx : ℝ) (f g : Shape → Site → Shape → ℝ) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hf : ∀ U v B, |f U v B| ≤ C * (B.card : ℝ) ^ 2)
    (hg : ∀ U u B, |g U u B| ≤ D * (B.card : ℝ) ^ 2) :
    Poly (fun A : Tuple n =>
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v *
          ∫ ω, finLift (f U v) (clusterOff U ω u) +
            finLift (g U u) (clusterOff U ω v) ∂percolationMeasure L β) := by
  let R := (C + D) * (volumeMoment L β 2).toReal
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨2, |gx| * R, by positivity, fun A Q hQ ha => ?_⟩
  have hq := zero_le_one.trans hQ
  rw [abs_mul, mul_assoc, sq, mul_comm R, mul_assoc Q]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul (ha 0)
    (mul_le_mul_of_nonneg_right (ha (Fin.rev 0)) hr) (by positivity) hq)
  refine weighted₂ hL _ _ Subtype.val_injective _ hr fun u v => ?_
  exact root_pair_bound hb _ _ _ hc hd (hf _ _) (hg _ _)

private theorem simple_root (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) {C : ℝ} (hc : 0 ≤ C) (hr : ∀ B U : Shape, |contactResidual L β 1 B U| ≤ C)
    (U : Shape) (v : Site) (B : Shape) :
    |(B.card : ℝ) * contactResidual L β 1 B U * momentDeletionIncrement L β U B m v| ≤
      C * (volumeMoment L β m).toReal * (B.card : ℝ) ^ 2 := by
  have hB : (B.card : ℝ) ≤ (B.card : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) B.card
  rw [abs_mul, abs_mul, Nat.abs_cast]
  refine (mul_le_mul (mul_le_mul hB (hr _ _) (abs_nonneg _) (by positivity))
    (delta_bound hb m U B v) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

private theorem squared_root (hb : (β : ℝ≥0∞) < criticalIntensity L) (ζ : ℝ)
    {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hr : ∀ B U : Shape, |contactResidual L β 1 B U| ≤ C)
    (hs : ∀ B U : Shape, |contactResidual L β 2 B U| ≤ D)
    (U : Shape) (u : Site) (B : Shape) :
    |(2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u| ≤
      (2 * C + |ζ| * D) * (volumeMoment L β 1).toReal * (B.card : ℝ) ^ 2 := by
  have hB : (B.card : ℝ) ≤ (B.card : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) B.card
  rw [abs_mul]
  refine (mul_le_mul ((abs_add_le _ _).trans ?_) (delta_bound hb 1 U B u)
    (abs_nonneg _) (by positivity : 0 ≤ (2 * C + |ζ| * D) * (B.card : ℝ)^2)).trans_eq (by ring_nf; rfl)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (B.card : ℝ) ^ 2), abs_mul, abs_mul,
    Nat.abs_cast]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hr B U) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hB (abs_nonneg ζ)) (hs B U)
      (abs_nonneg _) (by positivity))).trans_eq (by ring)

end Auxiliary889

open Auxiliary889

set_option linter.unusedVariables false in
theorem volume_marked_deficit_path_derivatives_c1_1
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    (∀ i : Fin n, Cthree i.succ.succ < ⊤) := by
  exact fun i => cycle_finite hL hβ (markVector [0, 1, i.succ.succ])

set_option linter.unusedVariables false in
theorem volume_marked_deficit_path_derivatives_c1_2
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    (∀ i : Fin n, integ (EA i)) := by
  intro Site Space μ gx chordRates ζ Fr res₁ res₂ endSum dm rmk EA EK branch br integ Cthree i
  obtain ⟨C, hc, hr⟩ := residual_bound hL hβ 1
  have r := simple_root hβ 1 hc hr
  have hA : Poly (fun A => endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω)) :=
    poly_root hL hβ gx _ _ (by positivity) (by positivity) r r
  have hrmk : Poly (rmk i) := by
    have h0 : Poly (fun _ : Tuple n => gx) :=
      ⟨0, |gx|, abs_nonneg _, fun _ _ _ _ => by simp⟩
    have h1 : Poly (fun A : Tuple n => contactResidual L β 1 (A i) (otherClustersUnion A i)) :=
      ⟨0, C, hc, fun A _ _ _ => by simpa using hr (A i) (otherClustersUnion A i)⟩
    exact poly_mul (poly_mul (poly_mul h0 (poly_card i)) h1) (poly_end hL hβ 1)
  have hch : Poly chordRates := poly_chord hL
  have h := poly_add (poly_sub hA (poly_mul hch (poly_end hL hβ 1))) (poly_dm hL hβ 1 none)
  exact poly_integ hL hβ
    (poly_add (poly_add (poly_mul (poly_card i) h) hrmk) (poly_dm hL hβ 1 (some i)))

set_option linter.unusedVariables false in
theorem volume_marked_deficit_path_derivatives_c2
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    Cthree 1 < ⊤ := by
  exact cycle_finite hL hβ (m := n+1) (markVector [0, 1, 1])

set_option linter.unusedVariables false in
theorem volume_marked_deficit_path_derivatives_c3
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    integ EK := by
  intro Site Space μ gx chordRates ζ Fr res₁ res₂ endSum dm rmk EA EK branch br integ Cthree
  obtain ⟨C, hc, hr⟩ := residual_bound hL hβ 1
  obtain ⟨D, hd, hs⟩ := residual_bound hL hβ 2
  have hK : Poly (fun A => endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω)) :=
    poly_root hL hβ gx _ _ (by positivity) (by positivity)
      (simple_root hβ 2 hc hr) (squared_root hβ ζ hc hd hr hs)
  have hch : Poly chordRates := poly_chord hL
  exact poly_integ hL hβ
    (poly_add (poly_sub hK (poly_mul hch (poly_end hL hβ 2))) (poly_dm hL hβ 2 none))

end Z6
