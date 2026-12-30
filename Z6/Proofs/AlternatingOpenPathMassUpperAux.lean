module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
import all Z6.Proofs.CommonBoundaryMiddleClusterMarginal
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.FourierVarianceThresholds
import Z6.Foundations.TreeGraphBounds
import all Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
public import Z6.Proofs.CutoffCyclePositiveSandwichAux

/-!
# Positive kernels for alternating paths

All spatial sums use nonnegative weights. The row bound and a positive majorant for the ordinary
iterates replace the volume cutoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6.Auxiliary2985.AlternatingOpenPathMassUpper
open Auxiliary93
abbrev X := Finset Site
abbrev V := X → ℝ≥0∞
abbrev Mark := Set Site → ℂ
variable {L : ℕ} {b : ℝ≥0}
structure Valid (L : ℕ) (b : ℝ≥0) : Prop where
  hl : 1 ≤ L
  hb : (b : ℝ≥0∞) < criticalIntensity L
variable (h : Valid L b)
variable (L b) in
def r := ENNReal.ofReal (flowG L b * chiReal L b)
variable (L b) in
def z (A : X) := ENNReal.ofReal (normalizedVolume L b A)
variable (L b) in
def D (j : ℕ) (A : X) := ENNReal.ofReal (attachRate L b (j+1) A)
variable (L b) in
def avg (f : V) := (∑' A, rootedMass L b A * f A) / susceptibility L b
variable (L b) in
def T (f : V) (A : X) := (∑' C, edge L b A C * f C) / (r L b * A.card)
variable (L b) in
def Kp (j : ℕ) := Auxiliary170.Kpos L b j (fun _ => 1)
variable (L b) in
def B (j : ℕ) (f : V) (A : X) :=
  (∑' C : X, shapeProb L b ∅ C * C.card * Kp L b j A C * f C) / (r L b ^ 2 * A.card)
def InvF (f : V) := ∀ (A : X) (x : Site), f (A.image (· + x)) = f A
def Rep (f : V) (g : Mark) := ∀ A : X, g A = (↑(f A).toReal : ℂ)
variable {f g : V}
include h
theorem gp : 0 < flowG L b := Auxiliary243.flowG_pos h.hl h.hb
theorem cp : 0 < chiReal L b := chiReal_pos (by simpa using h.hb)
theorem rp : r L b ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (gp h) (cp h))).ne'
theorem zp : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal (by simpa using h.hb))
theorem vb (F : Set Site → ℝ≥0∞) : volumeBiased L b F = avg L b (fun A => F A) := by
  rw [volumeBiased, root_mass_lintegral h.hb]; rfl
theorem mass : avg L b 1 = 1 := by
  simpa only [vb h] using! Auxiliary265.volumeBiased_one h.hb

theorem off (A : X) (F : Set Site → ℝ≥0∞) :
    (∫⁻ ω, ∑' E : clustersOff A ω, F E ∂percolationMeasure L b) =
      ∑' C : X, shapeProb L b A C * F C := by
  exact exterior_lintegral_eq_tsum h.hb A F
theorem row (A : X) (k : ℕ) :
    (∑' C : X, edge L b A C * (C.card : ℝ≥0∞)^k) = attachMoment L b A (k+1) := by
  let F (C : Set Site) := mergeRate L A C * (C.encard : ℝ≥0∞)^(k+1)
  have e (ω : Config) : (∑' C : clustersOff A ω, F C) = ∑' x : {x : Site // x ∉ A},
      ENNReal.ofReal (attachWeight L A x) * ((clusterOff A ω x).encard : ℝ≥0∞)^(k+1) := by
    simp only [F, Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
    rw [Auxiliary49.tsum_clustersOff_vertices A ω (fun C x => ENNReal.ofReal (attachWeight L A x) *
      (C.encard : ℝ≥0∞)^(k+1))]
    exact tsum_congr fun x => by rw [Z6.clusterOff_of_notMem x.2]
  have m x := (Auxiliary49.measurable_off_cluster_card A x).pow_const (k+1)
  have a := off h A F
  simp_rw [e] at a
  rw [lintegral_tsum fun x => ((m x).const_mul _).aemeasurable] at a
  simp_rw [lintegral_const_mul _ (m _)] at a
  refine Eq.trans ?_ a.symm
  exact tsum_congr fun C => by simp only [F, edge, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, pow_succ]; ac_rfl
theorem nz (A : X) : z L b A = A.card / ENNReal.ofReal (zetaReal L b) := by
  simp [z, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENNReal.ofReal_div_of_pos (zp h)]
theorem Dr {j : ℕ} (hj : j ≤ 1) (A : X) : T L b (z L b ^ j) A = D L b j A := by
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card)
    (volumeMoment_lt_top h.hb (j+1)).ne) (Auxiliary49.attachMoment_le h.hl b A (j+1))
  have hm : (volumeMoment L b (j+1)).toReal = chiReal L b * zetaReal L b ^ j := by
    interval_cases j
    · simp [volumeMoment_one, chiReal_coe]
    · simpa [volumeMoment_two] using volumeSecondMoment_toReal_eq h.hb
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp [T, D, edge, mergeRate, attachRate]
  have ca : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hg := gp h
  have hc := cp h
  have hz := zp h
  simp only [T, Pi.pow_apply, nz h, div_eq_mul_inv, mul_pow, ← mul_assoc,
    ENNReal.tsum_mul_right, row h]
  rw [D, attachRate, hm]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal hfin,
    show flowG L b * A.card * (chiReal L b * zetaReal L b ^ j) =
      zetaReal L b ^ j * (flowG L b * chiReal L b * A.card) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hz.le, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.mul_inv (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hz).ne')) (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)), mul_assoc]
  interval_cases j <;> simp [r]

theorem Dle (j : ℕ) (A : X) : D L b j A ≤ ENNReal.ofReal (flowG L b)⁻¹ := by
  apply ENNReal.ofReal_le_ofReal
  have hg := gp h
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card)
    (volumeMoment_lt_top h.hb (j+1)).ne) (Auxiliary49.attachMoment_le h.hl b A (j+1))
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hu
  unfold attachRate
  rw [mul_assoc]
  generalize (A.card : ℝ) * _ = x at hu ⊢
  rcases (ENNReal.toReal_nonneg.trans hu).eq_or_lt with e|e
  · rw [← e]; simp [hg.le]
  rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul]
  exact hu
theorem Rrow (j : ℕ) (hj : j ≤ 1) (A : X) :
    attachmentRow L b (fun _ C => ENNReal.ofReal (normalizedVolume L b C ^ j)) A = D L b j A := by
  rw [attachmentRow_coe, off h A (fun C => (C.encard : ℝ≥0∞) * mergeRate L A C *
    ENNReal.ofReal (normalizedVolume L b C ^ j)), ← Dr h hj, T,
    ENNReal.ofReal_mul (mul_pos (gp h) (cp h)).le, ENNReal.ofReal_natCast]
  congr 1
  refine tsum_congr fun C => ?_
  simp only [edge, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Pi.pow_apply, z,
    ENNReal.ofReal_pow (Auxiliary1207.vol_nn L b C), mul_assoc]
omit h in
theorem Ti (hf : InvF f) : InvF (T L b f) := by
  intro A x
  unfold T
  rw [← (Auxiliary93.translate x).tsum_eq, Finset.card_image_of_injective _ (add_left_injective _)]
  simp only [translate_apply, edge_shift, hf _ _]
theorem zi (j : ℕ) : InvF (z L b ^ j) := by
  intro A x
  simp only [Pi.pow_apply, nz h, Finset.card_image_of_injective _ (add_left_injective x)]
theorem Di {j : ℕ} (hj : j ≤ 1) : InvF (D L b j) := by
  simpa only [InvF, Dr h hj] using (Ti (L := L) (b := b) (zi h j))
omit h in
theorem Bi (j : ℕ) (hf : InvF f) : InvF (B L b j f) := by
  intro A x
  unfold B
  rw [← (Auxiliary93.translate x).tsum_eq]
  have e (C : X) := shapeProb_shift L b ∅ C x
  simp only [Finset.image_empty] at e
  simp only [translate_apply, hf _ _, e, Finset.card_image_of_injective _ (add_left_injective x),
    Kp, Auxiliary170.Kpos_shift]
omit h in
theorem expandK (j : ℕ) (A C : X) : Kp L b j A C =
    ∑' E : X, z L b E ^ j * (mergeRate L A E * mergeRate L E C * shapeProb L b (A ∪ C) E) := by
  have ho (E : X) (x y : Site) :
      (∫⁻ ω, Auxiliary170.offTest (A ∪ C) E (fun _ => 1) x y ω ∂percolationMeasure L b) =
        shapeProb L b (A ∪ C) E := by
    rw [shapeProb, ← lintegral_indicator_one (Auxiliary45.measurableSet_mem_clustersOff _ E)]
    simp [Auxiliary170.offTest, Set.indicator_apply]
  have hn (E : X) : 0 ≤ normalizedVolume L b E :=
    div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simp only [Kp, Auxiliary170.Kpos, Auxiliary170.J, ho, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    Auxiliary170.sum_edge, z, ENNReal.ofReal_pow (hn _)]
omit h in
theorem swapK (j : ℕ) (A C : X) : Kp L b j A C = Kp L b j C A := by
  rw [expandK, expandK, Finset.union_comm]
  exact tsum_congr fun E => by rw [Auxiliary45.mergeRate_symm L (A : Set Site) E,
    Auxiliary45.mergeRate_symm L (E : Set Site) C, mul_comm (mergeRate L E A)]
omit h in
theorem emptyK (j : ℕ) (C : X) : Kp L b j ∅ C = 0 := by simp [expandK, mergeRate]
theorem weaken (A C E : X) : shapeProb L b ∅ C * shapeProb L b (A ∪ C) E ≤
    shapeProb L b A E * shapeProb L b E C := by
  by_cases he : Disjoint E (A ∪ C)
  · obtain ⟨ha,hc⟩ := Finset.disjoint_union_right.mp he
    have hh (U : X) (hu : Disjoint E U) : shapeProb L b ∅ E =
        closedFactor L b E U * shapeProb L b U E := shapeProb_delete h.hl b hu
    have ht := (hh A ha).symm.trans (hh _ he)
    apply (ENNReal.mul_le_mul_iff_right
      (show closedFactor L b E A ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      ENNReal.ofReal_ne_top).mp
    rw [shapeProb_delete h.hl b hc.symm, Auxiliary45.mergeRate_symm L (C : Set Site) E, ← mul_assoc]
    change closedFactor L b E A * (closedFactor L b E C * _) * _ ≤ _
    rw [← mul_assoc, closedFactor_union_inter h.hl, ← Finset.coe_union, ← mul_assoc, ht]
    have hi : closedFactor L b E ((A : Set Site) ∩ C) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.coe_nonneg) ENNReal.toReal_nonneg))
    grw [hi]; rw [mul_one]; exact le_of_eq (by ac_rfl)
  rw [shapeProb_eq_zero he, mul_zero]; exact bot_le

theorem tm (f : V) (A : X) : r L b * A.card * T L b f A = ∑' C, edge L b A C * f C := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp [edge, mergeRate]
  exact ENNReal.mul_div_cancel (mul_ne_zero (rp h) (by exact_mod_cast ha.card_ne_zero))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
theorem bm (j : ℕ) (f : V) (A : X) : r L b ^ 2 * A.card * B L b j f A =
    ∑' C : X, shapeProb L b ∅ C * C.card * Kp L b j A C * f C := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp [emptyK]
  exact ENNReal.mul_div_cancel (mul_ne_zero (pow_ne_zero _ (rp h)) (by exact_mod_cast ha.card_ne_zero))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (by simp))
theorem meanT (hf : InvF f) : avg L b (T L b f) = avg L b (f * D L b 0) := by
  unfold avg
  congr 1
  apply (ENNReal.mul_right_inj (rp h) ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ ((pair_marginal h.hl b f hf).trans ?_)
  · exact tsum_congr fun A => by rw [← tm h, rootedMass]; ac_rfl
  · refine tsum_congr fun C => ?_
    have e := tm h 1 C
    simp only [Pi.one_apply, mul_one] at e
    rw [← e, Pi.mul_apply, ← Dr h (Nat.zero_le 1), pow_zero, rootedMass]; ac_rfl
theorem major (j : ℕ) : B L b j 1 ≤ T L b (z L b ^ j * D L b 0) := by
  intro A
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp [B, emptyK]
  apply (ENNReal.mul_le_mul_iff_right (mul_ne_zero (pow_ne_zero 2 (rp h))
    (show (A.card : ℝ≥0∞) ≠ 0 by exact_mod_cast ha.card_ne_zero))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (by simp))).mp
  rw [bm h, sq, mul_assoc (r L b), mul_assoc (r L b), tm h]
  simp only [Pi.one_apply, mul_one, expandK, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_le_tsum fun E => ?_
  have e := tm h 1 E
  simp only [Pi.one_apply, mul_one, show T L b 1 = D L b 0 by
    simpa using funext (Dr h (Nat.zero_le 1))] at e
  by_cases hn : E = ∅
  · simp [hn]
  have he : (E.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
  simp only [Pi.mul_apply, Pi.pow_apply]
  unfold edge
  rw [show r L b * (_ * (z L b E ^ j * D L b 0 E)) =
      (shapeProb L b A E * mergeRate L A E * z L b E ^ j) * (r L b * E.card * D L b 0 E) by ac_rfl,
    e, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  exact le_trans (le_of_eq (show _ = shapeProb L b ∅ C * shapeProb L b (A ∪ C) E *
    (C.card * z L b E ^ j * mergeRate L A E * mergeRate L E C) by ac_rfl))
    ((mul_le_mul_left (weaken h A C E) _).trans_eq (by unfold edge; ac_rfl))
theorem flip (hf : InvF f) (hg : InvF g) (j : ℕ) :
    avg L b (f * B L b j g) = avg L b (g * B L b j f) := by
  let H A C := shapeProb L b ∅ A * shapeProb L b ∅ C * Kp L b j A C * f A * g C
  have hr := reroot_pair_ennreal H (by
    intro A C x
    have e (Y : X) := shapeProb_shift L b ∅ Y x
    simp only [Finset.image_empty] at e
    simp only [H, e, Kp, Auxiliary170.Kpos_shift, hf _ _, hg _ _])
  unfold avg
  congr 1
  apply (ENNReal.mul_right_inj (pow_ne_zero 2 (rp h)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ (hr.trans ?_)
  all_goals
    refine tsum_congr fun A => ?_
    simp only [rootedMass, rootProb, rootProb_eq, Pi.mul_apply, H]
    by_cases ha : 0 ∈ A
    · simp only [ha, ite_true]
      rw [show ∀ u v : V, r L b ^ 2 * (shapeProb L b ∅ A * A.card * (u A * B L b j v A)) =
        shapeProb L b ∅ A * u A * (r L b ^ 2 * A.card * B L b j v A) from fun u v => by ac_rfl,
        bm h, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun C => ?_
      try rw [swapK (L := L) (b := b) j C A]
      ac_rfl
    · simp [ha]

omit h in
theorem shifted (F : X → ℝ≥0∞) :
    (∑' A, rootProb L b A * ∑' x : Site, F (x +ᵥ A)) =
      ∑' A : X, shapeProb L b ∅ A * A.card * F A := by
  let W (p : X × Site) := if p.2 ∈ p.1 then shapeProb L b ∅ p.1 * F p.1 else 0
  have hw A x : rootProb L b A * F (x +ᵥ A) = W (shiftPair (A,x)) := by
    have e := shapeProb_shift L b ∅ A x
    simp only [Finset.image_empty] at e
    have hx : x ∈ A.image (· + x) ↔ 0 ∈ A := by
      simpa only [zero_add] using (show 0 + x ∈ A.image (· + x) ↔ 0 ∈ A by simp)
    change _ = if x ∈ Auxiliary93.translate x A then shapeProb L b ∅ (Auxiliary93.translate x A) *
      F (Auxiliary93.translate x A) else 0
    simp only [rootProb, rootProb_eq, translate_apply, e, hx, ← Auxiliary170.image_eq_vadd]
    split_ifs <;> simp
  simp_rw [← ENNReal.tsum_mul_left, hw]
  rw [← tsum_prod' (f := fun p => W (shiftPair p)), shiftPair.tsum_eq, tsum_prod' (f := W)]
  refine tsum_congr fun A => ?_
  change (∑' x : Site, if x ∈ A then _ else _) = _
  rw [tsum_eq_sum (s := A) (fun x hx => ite_eq_right hx)]
  simp [nsmul_eq_mul, mul_left_comm, mul_comm]
omit h in
def den (L : ℕ) (b : ℝ≥0) (A C : X) := flowG L b ^ 2 * chiReal L b * A.card * C.card
omit h in
def U (L : ℕ) (b : ℝ≥0) (j : ℕ) (A C : X) :=
  (∑' x : Site, Kp L b j A (x +ᵥ C)) / ENNReal.ofReal (den L b A C)
theorem translateB (hf : InvF f) (j : ℕ) (A : X) :
    B L b j f A = avg L b (U L b j A * f) := by
  have hg := gp h
  have hc := cp h
  have he : susceptibility L b * ENNReal.ofReal (flowG L b ^ 2 * chiReal L b * A.card) =
      r L b ^ 2 * A.card := by
    rw [← Auxiliary214.ofReal_chiReal h.hb, ← ENNReal.ofReal_mul hc.le, r, ← ENNReal.ofReal_pow (by positivity),
      show chiReal L b * _ = (flowG L b * chiReal L b)^2 * A.card by ring,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_natCast]
  simp only [B, mul_assoc (shapeProb L b ∅ _ * _)]
  rw [← shifted (fun C => Kp L b j A C * f C), ← he, avg, div_eq_mul_inv,
    ENNReal.mul_inv (.inl (zero_lt_one.trans_le (one_le_susceptibility L b)).ne')
      (.inl (susceptibility_lt_top h.hb).ne), mul_comm (susceptibility L b)⁻¹, ← mul_assoc,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  congr 1
  refine tsum_congr fun C => ?_
  rcases C.eq_empty_or_nonempty with rfl|hn
  · simp only [rootedMass, rootProb, rootProb_eq, Finset.notMem_empty, ite_false, zero_mul]
  have e (x : Site) : f (x +ᵥ C) = f C := by rw [← Auxiliary170.image_eq_vadd, hf C x]
  simp only [e, ENNReal.tsum_mul_right, Pi.mul_apply, U, den, ENNReal.ofReal_mul (show
    0 ≤ flowG L b ^ 2 * chiReal L b * A.card by positivity), ENNReal.ofReal_natCast, rootedMass]
  rw [div_eq_mul_inv, ENNReal.mul_inv (.inr (by simp)) (.inr (by exact_mod_cast hn.card_ne_zero))]
  rw [show ∀ a d y c v : ℝ≥0∞, a * c * (y * (d * c⁻¹) * v) = a * (y * v) * d * (c * c⁻¹)
    from fun _ _ _ _ _ => by ac_rfl, ENNReal.mul_inv_cancel (by exact_mod_cast hn.card_ne_zero)
      (by simp), mul_one]

omit h in
def Cap (L : ℕ) (b : ℝ≥0) (j : ℕ) :=
  ∀ A C : X, U L b j A C ≤ ENNReal.ofReal (flowG L b)⁻¹ * D L b j A
theorem cap {j : ℕ} (hj : j ≤ 1) : Cap L b j := by
  intro A C
  rcases C.eq_empty_or_nonempty with rfl|hc
  · simp [U, swapK (A := A), emptyK]
  refine (ENNReal.div_le_div_right (Auxiliary1207.K_sum h.hl h.hb j A C) _).trans_eq ?_
  rw [← Rrow h j hj, Auxiliary1207.row_eq h.hb, den, show flowG L b ^ 2 * chiReal L b * A.card =
    flowG L b * (flowG L b * chiReal L b * A.card) by ring]
  exact Auxiliary1207.cancel_card (gp h) hc.card_ne_zero _

omit h in
theorem amono (he : f ≤ g) : avg L b f ≤ avg L b g :=
  ENNReal.div_le_div_right (tsum_le_tsum fun A => mul_le_mul_right (he A) _) _
omit h in
theorem aadd (f g : V) : avg L b (f + g) = avg L b f + avg L b g := by
  simp only [avg, Pi.add_apply, mul_add, tsum_add, ENNReal.add_div]
omit h in
theorem ascale (a : ℝ≥0∞) (f : V) : avg L b (a • f) = a * avg L b f := by
  simp only [avg, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ENNReal.tsum_mul_left, mul_div_assoc]
omit h in
theorem bmono (j : ℕ) (he : f ≤ g) : B L b j f ≤ B L b j g :=
  fun _ => ENNReal.div_le_div_right (tsum_le_tsum fun A => mul_le_mul_right (he A) _) _
omit h in
theorem badd (j : ℕ) (f g : V) : B L b j (f + g) = B L b j f + B L b j g := by
  ext1 A
  simp only [B, Pi.add_apply, mul_add, tsum_add, ENNReal.add_div]
omit h in
theorem bscale (j : ℕ) (a : ℝ≥0∞) (f : V) : B L b j (a • f) = a • B L b j f := by
  ext1 A
  simp only [B, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ENNReal.tsum_mul_left, mul_div_assoc]

theorem bcap {j : ℕ} (hj : j ≤ 1) (hf : InvF f) (A : X) :
    B L b j f A ≤ ENNReal.ofReal (flowG L b)⁻¹ * D L b j A * avg L b f := by
  rw [translateB h hf, ← ascale]
  exact amono fun C => mul_le_mul_left (cap h hj A C) _

omit h in
def Bdd (f : V) := ∃ a : ℝ≥0∞, a ≠ ⊤ ∧ ∀ A, f A ≤ a

omit h in
theorem Bdd.fin (hf : Bdd f) (A : X) : f A ≠ ⊤ := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ne_top_of_le_ne_top ha (hf A)
theorem afin (hf : Bdd f) : avg L b f ≠ ⊤ := by
  obtain ⟨a,ha,hf⟩ := hf
  have he : f ≤ a • (1 : V) := fun A => by simpa using hf A
  exact ne_top_of_le_ne_top (by rwa [ascale, mass h, mul_one]) (amono he)
theorem bfinite {j : ℕ} (hj : j ≤ 1) (hf : InvF f) (hf' : Bdd f) : Bdd (B L b j f) :=
  ⟨_, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (afin h hf'), fun A => (bcap h hj hf A).trans
      (mul_le_mul_left (mul_le_mul_right (Dle h j A) _) _)⟩

theorem dnn (j : ℕ) (A : X) : 0 ≤ attachRate L b j A := by
  have := gp h
  unfold attachRate
  positivity
theorem avgD (j : ℕ) :
    avg L b (D L b j) = ENNReal.ofReal (volumeBiasedReal L b (finLift (attachRate L b (j+1)))) := by
  rw [Auxiliary49.volumeBiasedReal_eq_toReal h.hb _ (by
    intro A
    unfold finLift
    split
    · exact dnn h _ _
    · exact le_rfl), vb h]
  simp only [finLift_coe]
  exact (ENNReal.ofReal_toReal (afin h (f := D L b j)
    ⟨_, ENNReal.ofReal_ne_top, Dle h j⟩)).symm

theorem complex_avg {u : Mark} (hf : ∀ A, f A ≠ ⊤) (hu : Rep f u) :
    volumeBiasedComplex L b (fun _ => u) = ((avg L b f).toReal : ℂ) := by
  let v : Set Site → ℝ := finLift fun A => (f A).toReal
  have hv : ∀ K, 0 ≤ v K := by
    intro K
    simp only [v, finLift]
    split <;> simp
  have he : volumeBiasedComplex L b (fun _ => u) =
      volumeBiasedComplex L b (fun _ K => (v K : ℂ)) := by
    unfold volumeBiasedComplex
    congr 1
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite h.hb] with ω hw
    rw [← (hw 0).coe_toFinset, hu _, show v ((hw 0).toFinset : Set Site) = _ from finLift_coe _ _]
  rw [he, volumeBiasedComplex_ofReal, Auxiliary49.volumeBiasedReal_eq_toReal h.hb v hv, vb h]
  simp only [v, finLift_coe, ENNReal.ofReal_toReal (hf _)]

theorem inner {u v : Mark} (hf : Bdd f) (hg : Bdd g) (hu : Rep f u) (hv : Rep g v) :
    (clusterInner L b u v).re = (avg L b (f * g)).toReal := by
  unfold clusterInner
  rw [complex_avg h (f := f * g) (fun A => ENNReal.mul_ne_top (hf.fin A) (hg.fin A)) (by
    intro A
    simp only [hu A, hv A, Pi.mul_apply, ENNReal.toReal_mul, Complex.ofReal_mul, Complex.conj_ofReal])]
  rfl

theorem kernel (j : ℕ) (A C : X) :
    markedContactKernel L b (fun _ E _ _ => (normalizedVolume L b E : ℂ)^j) A C =
      ((Kp L b j A C).toReal : ℂ) := by
  refine Eq.trans ?_ (Auxiliary170.Kpos_kernel h.hl h.hb j (fun _ => 1) (fun _ => le_rfl) A C)
  unfold markedContactKernel
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite h.hb] with ω hw
  refine tsum_congr fun E => ?_
  have he : (E : Set Site).Finite := by
    obtain ⟨E,x,_,rfl⟩ := E
    exact (hw x).subset fun _ hy => isUpperSet_connection _ _ (Auxiliary13.closeAt_le _ ω) hy
  simp only [finLift, he, dite_true, Set.Finite.coe_toFinset, NNReal.coe_one, Complex.ofReal_one, mul_one]

omit h in
structure Realizes (f : V) (u : Mark) : Prop where
  inv : InvF f
  bd : Bdd f
  rep : Rep f u

variable {u v : Mark}
theorem block {j : ℕ} (hj : j ≤ 1) (hf : Realizes f u) :
    Realizes (B L b j f) (markedBlock L b (fun _ E _ _ => (normalizedVolume L b E : ℂ)^j) u) := by
  refine ⟨Bi j hf.inv, bfinite h hj hf.inv hf.bd, ?_⟩
  intro A
  rw [markedBlock, finLift_coe, translateB h hf.inv]
  apply complex_avg h
  · intro C
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (cap h hj A C)) (hf.bd.fin C)
  intro C
  have he (x : Site) : f (x +ᵥ C) = f C := by rw [← Auxiliary170.image_eq_vadd, hf.inv C x]
  have hd : 0 ≤ den L b A C := by have := cp h; unfold den; positivity
  have hn (x : Site) : Kp L b j A (x +ᵥ C) ≠ ⊤ :=
    (Auxiliary170.Kpos_finite h.hl h.hb j (fun _ => 1) (fun _ => le_rfl) _ _).ne
  rw [finLift_coe, Pi.mul_apply, U, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hd, ENNReal.tsum_toReal_eq hn]
  simp only [kernel h, hf.rep _, he, tsum_mul_right, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_tsum, den]
  ring

omit h in
theorem ones : Realizes 1 (fun _ => 1) :=
  ⟨fun _ _ => rfl, ⟨1, ENNReal.one_ne_top, fun _ => le_rfl⟩, fun _ => by simp⟩

omit h in
abbrev DC (L : ℕ) (b : ℝ≥0) (j : ℕ) : Mark :=
  finLift (fun A => (attachRate L b (j+1) A : ℂ))

theorem endpoint {j : ℕ} (hj : j ≤ 1) : Realizes (D L b j) (DC L b j) :=
  ⟨Di h hj, ⟨_, ENNReal.ofReal_ne_top, Dle h j⟩, fun A => by
    rw [DC, finLift_coe, D, ENNReal.toReal_ofReal (dnn h _ _)]⟩

theorem step (hf : Realizes f u) :
    Realizes (B L b 0 f) (markedBlock L b (fun _ _ _ _ => 1) u) := by
  simpa only [pow_zero] using block h (Nat.zero_le 1) hf

theorem marked (hf : Realizes f u) :
    Realizes (B L b 1 f) (markedBlock L b (fun _ A _ _ => (normalizedVolume L b A : ℂ)) u) := by
  simpa only [pow_one] using block h le_rfl hf

theorem iter (hf : Realizes f u) (n : ℕ) :
    Realizes ((B L b 0)^[n] f) ((markedBlock L b (fun _ _ _ _ => 1))^[n] u) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step h ih

theorem coeff (hf : Realizes f u) (hg : Realizes g v) :
    (avg L b (f * g)).toReal = (clusterInner L b u v).re :=
  (inner h hf.bd hg.bd hf.rep hg.rep).symm

omit h in
theorem iter_inv (hf : InvF f) (n : ℕ) : InvF ((B L b 0)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Bi _ ih

theorem iter_flip (hf : InvF f) (hg : InvF g) (n : ℕ) :
    avg L b (f * (B L b 0)^[n] g) = avg L b (((B L b 0)^[n] f) * g) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', flip h hf (iter_inv hg _) 0, mul_comm, ih (Bi _ hf),
      Function.iterate_succ_apply]

end Z6.Auxiliary2985.AlternatingOpenPathMassUpper

namespace Z6.Auxiliary2985.AlternatingOpenPathMassUpper

variable {L : ℕ} {b : ℝ≥0} {n : ℕ} {f g : V}

def err (L : ℕ) (b : ℝ≥0) : V := fun A => D L b 0 A - 1
def slack (L : ℕ) (b : ℝ≥0) : V := err L b + T L b (err L b)
def env (L : ℕ) (b : ℝ≥0) : V := 1 + slack L b
abbrev invG (L : ℕ) (b : ℝ≥0) := ENNReal.ofReal (flowG L b)⁻¹

variable {q s : ℝ≥0∞}
structure Control (L : ℕ) (b : ℝ≥0) (q : ℝ≥0∞) : Prop where
  d0 : avg L b (D L b 0) ≤ 1
  d1 : avg L b (D L b 1) ≤ 1
  small : avg L b (slack L b) ≤ q
  row : invG L b * avg L b (slack L b) ≤ q
  vol : invG L b * avg L b (z L b * err L b) ≤ q

theorem de : D L b 0 ≤ 1 + err L b :=
  fun A => by rw [Pi.add_apply, Pi.one_apply, add_comm]; exact le_tsub_add

theorem dEnv : D L b 0 ≤ env L b :=
  de.trans (add_le_add_right le_self_add _)

theorem oneEnv : (1 : V) ≤ env L b := le_self_add

theorem tmono (he : f ≤ g) : T L b f ≤ T L b g :=
  fun _ => ENNReal.div_le_div_right (tsum_le_tsum fun A => mul_le_mul_right (he A) _) _

theorem tadd (f g : V) : T L b (f + g) = T L b f + T L b g := by
  ext1 A
  simp only [T, Pi.add_apply, mul_add, tsum_add, ENNReal.add_div]

theorem inv_one : InvF 1 := fun _ _ => rfl
variable (h : Valid L b)
include h

theorem inv_err : InvF (err L b) := by
  intro A x
  simp only [err, Di h (Nat.zero_le 1) A x]

theorem inv_slack : InvF (slack L b) := by
  intro A x
  simp only [slack, Pi.add_apply, inv_err h A x, Ti (L := L) (b := b) (inv_err h) A x]

theorem err_sq (hd : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    avg L b (err L b ^ 2) ≤ eta1 L b := by
  rw [eta1, hd, vb h]
  apply amono
  intro A
  simp only [Pi.pow_apply, finLift_coe, err]
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  apply pow_le_pow_left'
  apply tsub_le_iff_right.mpr
  rw [D, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (abs_nonneg _) zero_le_one]
  exact ENNReal.ofReal_le_ofReal (by simp only [Nat.zero_add]; linarith [le_abs_self (attachRate L b 1 A - 1)])

omit h in
theorem young (hs : s ≠ 0) (hs' : s ≠ ⊤) (he : avg L b (err L b ^ 2) ≤ s^2)
    (f : V) : avg L b (f * err L b) ≤ s * (avg L b (f^2) + 1) := by
  apply (ENNReal.mul_le_mul_iff_right hs hs').mp
  rw [← ascale, ← mul_assoc, ← sq, mul_add, mul_one]
  refine le_trans (amono (g := s^2 • (f^2) + err L b ^ 2) ?_) ?_
  · intro A
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      ← mul_assoc, ← mul_pow]
    exact Auxiliary416.mul_le_sq_add_sq _ _
  rw [aadd, ascale]
  exact add_le_add le_rfl he

theorem slack_le (hs : s ≠ 0) (hs' : s ≠ ⊤) (hs1 : s ≤ 1)
    (he : avg L b (err L b ^ 2) ≤ s^2) :
    avg L b (slack L b) ≤ 5 * s := by
  have he1 := young hs hs' he 1
  rw [one_mul, one_pow, mass h] at he1
  have hp : err L b * D L b 0 ≤ err L b + err L b ^ 2 := by
    simpa only [mul_add, mul_one, sq] using mul_le_mul_right de (err L b)
  rw [slack, aadd, meanT h (inv_err h)]
  refine (add_le_add he1 (amono hp)).trans ?_
  rw [aadd]
  have hsq : s^2 ≤ s := by rw [sq]; exact mul_le_of_le_one_right' hs1
  refine (add_le_add le_rfl (add_le_add he1 (he.trans hsq))).trans_eq ?_
  ring

end Z6.Auxiliary2985.AlternatingOpenPathMassUpper
