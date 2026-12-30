module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Proofs.CommonBoundaryMiddleClusterMarginal
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Assembly.PhiBounds
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux
import all Z6.Proofs.StoppedFourierSquareSublevel
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# A Schur estimate for the alternating operator

Dropping the overlap factor bounds the positive row by two successive attachment steps.
Exceptional rows are controlled by η₁, using the shifted root sum and the pair marginal. The Schur
weight is one plus the positive part of the row mass above the squared cutoff.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2974.GlobalOperatorNormAndSquareIntegral

private abbrev Site := Fin 6 → ℤ
private abbrev Torus := UnitAddTorus (Fin 6)
open Auxiliary1208 (Shape prob)
open Auxiliary93 (rootProb shapeProb edge kernel)
open scoped Pointwise

private theorem schur_weighted {ι : Type} (p : ι → ℝ≥0∞) (k : ι → ι → ℝ≥0∞)
    (x y w : ι → ℝ≥0∞) (a : ℝ≥0∞) (hs : ∀ i j, k i j = k j i)
    (hw : ∀ i, w i ≠ 0) (hf : ∀ i, w i ≠ ⊤)
    (hr : ∀ i, 0 < p i → ∑' j, p j * k i j * w j ≤ a * w i)
    (hy : ∀ i, y i ≤ ∑' j, p j * k i j * x j) :
    (∑' i, p i * y i ^ 2) ≤ a ^ 2 * ∑' i, p i * x i ^ 2 := by
  let z i := x i / w i
  have hz (i) : w i * z i = x i := ENNReal.mul_div_cancel (hw i) (hf i)
  calc
    _ ≤ ∑' i, a * ∑' j, (p i * k i j * w i) * (p j * w j * z j ^ 2) := by
      refine tsum_le_tsum fun i => ?_
      rcases eq_or_ne (p i) 0 with h | h
      · simp [h]
      have H := Auxiliary93.weighted_schwarz (fun j => p j * k i j * w j) z
      simp only [mul_assoc _ (w _) (z _), hz] at H
      refine (mul_le_mul_right ((pow_le_pow_left' (hy i) 2).trans
        (H.trans (mul_le_mul_left (hr i (pos_iff_ne_zero.mpr h)) _))) _).trans_eq ?_
      simp only [← ENNReal.tsum_mul_left]
      exact tsum_congr fun j => by ac_rfl
    _ = a * ∑' j, (∑' i, p i * k j i * w i) * (p j * w j * z j ^ 2) := by
      rw [ENNReal.tsum_mul_left, tsum_comm]
      congr 1
      refine tsum_congr fun j => ?_
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun i => by rw [hs i j]
    _ ≤ _ := by
      rw [sq, mul_assoc, ← ENNReal.tsum_mul_left (a := a) (f := fun i => p i * x i ^ 2)]
      apply mul_le_mul_right
      refine tsum_le_tsum fun j => ?_
      rcases eq_or_ne (p j) 0 with h | h
      · simp [h]
      refine (mul_le_mul_left (hr j (pos_iff_ne_zero.mpr h)) _).trans_eq ?_
      rw [← hz j, sq, sq]
      ac_rfl

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def absKernel (L : ℕ) (β : ℝ≥0) (A C : Shape) : ℝ≥0∞ :=
  (∑' z : Site, kernel L β A.1 (C.1.image (· + z))) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card)

private theorem absKernel_symm (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    absKernel L β A C = absKernel L β C A := by
  unfold absKernel
  rw [mul_right_comm _ (A.1.card : ℝ)]
  congr 1
  rw [← (Equiv.neg Site).tsum_eq (fun z => kernel L β C.1 (A.1.image (· + z)))]
  refine tsum_congr fun z => ?_
  rw [Auxiliary93.kernel_expand hβ, Auxiliary93.kernel_expand hβ, ← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun E => ?_
  have ht : (A.1.image (· + -z)).image (· + z) = A.1 := by
    rw [Finset.image_image]
    simp only [Function.comp_def, neg_add_cancel_right, Finset.image_id']
  simp only [Auxiliary93.translate_apply, Equiv.neg_apply, Finset.union_comm C.1,
    ← Auxiliary93.shapeProb_shift L β (A.1.image (· + -z) ∪ C.1) E z, Finset.image_union, ht]
  have hm := Auxiliary45.mergeRate_shift L (A.1.image (· + -z)) E z
  rw [← Finset.coe_image, ← Finset.coe_image, ht] at hm
  rw [hm, mul_comm (mergeRate L (C.1 : Set Site) _)]
  simp only [Finset.coe_image, Auxiliary45.mergeRate_shift]

private theorem absKernel_cap (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    absKernel L β A C ≤ ENNReal.ofReal (1 / flowG L β ^ 2) := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hA : 0 < (A.1.card : ℝ) := by exact_mod_cast A.2.card_pos
  have hC : 0 < (C.1.card : ℝ) := by exact_mod_cast C.2.card_pos
  have h := Auxiliary93.kernel_shift_majorant hL hβ A.1 C.1
  have he (z : Site) : ‖((kernel L β A.1 (C.1.image (· + z))).toReal : ℂ)‖ₑ =
      kernel L β A.1 (C.1.image (· + z)) := by
    rw [Auxiliary93.enorm_real _]
    rw [Auxiliary93.kernel_expand hβ]
    exact Auxiliary1208.kernel_finite hβ _ _
  simp_rw [he] at h
  refine (ENNReal.div_le_div_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

private theorem block_majorized (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Torus} (f : clusterHilbert L β θ) (A : Shape) :
    ‖markedBlock L β (fun _ _ _ _ => 1) f.1 A.1‖ₑ ≤
      ∑' C, prob L β C * absKernel L β A C * ‖f.1 C.1‖ₑ := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [Auxiliary1208.block_sum hL hβ (f := fun _ => 1) (b := 1) (fun _ => by simp) f.2.1 f.2.2]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun C => ?_)
  rw [eNorm_mul, eNorm_mul, Auxiliary93.enorm_real _ (Auxiliary1208.prob_ne_top hβ C)]
  apply mul_le_mul_left
  apply mul_le_mul_right
  have hA : 0 < (A.1.card : ℝ) := by exact_mod_cast A.2.card_pos
  have hC : 0 < (C.1.card : ℝ) := by exact_mod_cast C.2.card_pos
  rw [Auxiliary1208.coef, Auxiliary140.enorm_div_real _ (by positivity)]
  apply ENNReal.div_le_div_right
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun z => ?_)
  rw [eNorm_mul, ← ofReal_norm (mFourier z θ), Auxiliary257.norm_mFourier_eq_one,
    ENNReal.ofReal_one, one_mul, Auxiliary257.finset_vadd_eq_image, Auxiliary257.markedContactKernel_one,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private abbrev Pieces := Finset Site
private noncomputable def scale (L : ℕ) (β : ℝ≥0) :=
  ENNReal.ofReal (flowG L β * chiReal L β)
private noncomputable def avgEdge (L : ℕ) (β : ℝ≥0) (A : Pieces) (F : Pieces → ℝ≥0∞) :=
  (∑' E, edge L β A E * F E) / (scale L β * A.card)
private noncomputable def rate (L : ℕ) (β : ℝ≥0) (A : Pieces) :=
  ENNReal.ofReal (attachRate L β 1 A)

private theorem scale_pos (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    scale L β ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (mul_pos (Auxiliary243.flowG_pos hL hβ) (chiReal_pos (by simpa using hβ)))).ne'

private theorem edge_mass (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Pieces) : (∑' E, edge L β A E) = rate L β A * (scale L β * A.card) := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [edge, mergeRate]
  have h := exterior_univ_eq_attachRate hL hβ hG A
  rw [exterior_lintegral_eq_tsum hβ A (fun B => B.encard * mergeRate L A B)] at h
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.ofReal_mul (mul_pos hG hx).le, ENNReal.ofReal_natCast] at h
  change (∑' E, edge L β A E) / (scale L β * A.card) = rate L β A at h
  rw [← h, ENNReal.div_mul_cancel (mul_ne_zero (scale_pos hL hβ)
    (Nat.cast_ne_zero.mpr hA.card_pos.ne')) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]

private theorem avg_marginal (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Pieces → ℝ≥0∞) (hF : ∀ A z, F (A.image (· + z)) = F A) :
    (∑' A : Shape, prob L β A * avgEdge L β A.1 F) =
      ∑' A : Shape, prob L β A * (rate L β A.1 * F A.1) := by
  let p (A : Pieces) := (A.card * rootProb L β A) / susceptibility L β
  change (∑' A : Shape, p A.1 * avgEdge L β A.1 F) =
    ∑' A : Shape, p A.1 * (rate L β A.1 * F A.1)
  rw [Auxiliary1208.sum_shape (fun A => p A * avgEdge L β A F) (by simp [p]),
    Auxiliary1208.sum_shape (fun A => p A * (rate L β A * F A)) (by simp [p])]
  have h := congrArg (fun x : ℝ≥0∞ => x / scale L β / susceptibility L β)
    (Auxiliary93.pair_marginal hL β F hF)
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right, edge_mass hL hβ] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine tsum_congr fun A => ?_
    obtain rfl | ha := A.eq_empty_or_nonempty
    · rw [rootProb, Auxiliary93.rootProb_eq]; simp [p]
    have hn : (A.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ha.card_pos.ne'
    unfold p avgEdge
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (.inl (scale_pos hL hβ)) (.inr hn)]
    conv_rhs => rw [← one_mul (_ * _ * _ * _), ← ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _)]
    ring
  · refine tsum_congr fun A => ?_
    unfold p
    rw [div_eq_mul_inv]
    conv_rhs => rw [← one_mul (_ * _), ← ENNReal.mul_inv_cancel (scale_pos hL hβ) ENNReal.ofReal_ne_top]
    ring

private theorem rooted_shifts (L : ℕ) (β : ℝ≥0) (H : Pieces → ℝ≥0∞) :
    (∑' B, rootProb L β B * ∑' z : Site, H (B.image (· + z))) =
      ∑' B, shapeProb L β ∅ B * B.card * H B := by
  let S (p : Pieces × Site) :=
    if p.2 ∈ p.1 then shapeProb L β ∅ p.1 * H p.1 else 0
  have hs (B : Pieces) (z : Site) :
      rootProb L β B * H (B.image (· + z)) = S (Auxiliary93.shiftPair (B,z)) := by
    change _ = if z ∈ Auxiliary93.translate z B then
      shapeProb L β ∅ (Auxiliary93.translate z B) * H (Auxiliary93.translate z B) else 0
    have hp := Auxiliary93.shapeProb_shift L β ∅ B z
    simp only [Finset.image_empty] at hp
    have hm : z ∈ B.image (· + z) ↔ 0 ∈ B := by
      simpa only [zero_add] using (show 0 + z ∈ B.image (· + z) ↔ 0 ∈ B by simp)
    simp only [Auxiliary93.translate_apply, hp, hm, rootProb, Auxiliary93.rootProb_eq]
    split_ifs <;> simp
  simp_rw [← ENNReal.tsum_mul_left, hs]
  rw [← tsum_prod (f := fun B z => S (Auxiliary93.shiftPair (B,z))), Auxiliary93.shiftPair.tsum_eq, tsum_prod']
  refine tsum_congr fun B => ?_
  change (∑' z : Site, if z ∈ B then shapeProb L β ∅ B * H B else 0) = _
  rw [tsum_eq_sum (s := B) (fun z hz => ite_eq_right hz)]
  rw [Finset.sum_congr rfl fun z hz => ite_eq_left hz, Finset.sum_const, nsmul_eq_mul]
  ac_rfl

private theorem path_dom (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Shape) (hp : 0 < prob L β A) :
    (∑' C, shapeProb L β ∅ C * C.card * kernel L β A.1 C) ≤
      (∑' E, edge L β A.1 E * rate L β E) * scale L β := by
  have ha : shapeProb L β ∅ A.1 ≠ 0 := by
    intro he
    simp [prob, Auxiliary93.rootProb_eq, he] at hp
  have ht : shapeProb L β ∅ A.1 ≠ ⊤ := measure_ne_top _ _
  have step (C E : Pieces) : shapeProb L β ∅ C * shapeProb L β (A.1 ∪ C) E ≤
      shapeProb L β A.1 E * shapeProb L β E C := by
    apply (ENNReal.mul_le_mul_iff_right ha ht).mp
    rw [← mul_assoc, Auxiliary93.triple_prob_factor hL, ← mul_assoc, Auxiliary93.pair_prob_swap hL β A.1 E]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr β.coe_nonneg) ENNReal.toReal_nonneg)))
  simp_rw [Auxiliary93.kernel_expand hβ, ← ENNReal.tsum_mul_left]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun E => ?_
  calc
    _ ≤ (shapeProb L β A.1 E * mergeRate L A.1 E) * ∑' C, edge L β E C := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun C => ?_
      rw [edge, Auxiliary45.mergeRate_symm L (E : Set Site) C]
      refine le_trans (b := (shapeProb L β ∅ C * shapeProb L β (A.1 ∪ C) E) *
        (C.card * (mergeRate L A.1 E * mergeRate L C E))) (le_of_eq (by ring)) ?_
      exact (mul_le_mul_left (step C E) _).trans_eq (by ac_rfl)
    _ = _ := by rw [edge_mass hL hβ, edge]; ac_rfl

private theorem row_le (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Shape) (hp : 0 < prob L β A) :
    (∑' C, prob L β C * absKernel L β A C) ≤ avgEdge L β A.1 (rate L β) := by
  let D := scale L β * A.1.card
  have hD : D ≠ 0 := mul_ne_zero (scale_pos hL hβ) (Nat.cast_ne_zero.mpr A.2.card_pos.ne')
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have hG := Auxiliary243.flowG_pos hL hβ
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  let K := kernel L β A.1
  have he (C : Shape) : prob L β C * absKernel L β A C =
      (rootProb L β C.1 * ∑' z : Site, K (C.1.image (· + z))) / scale L β / D := by
    let d := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β * A.1.card)
    have hC : (C.1.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr C.2.card_pos.ne'
    have hc : susceptibility L β * d = scale L β * D := by
      have hx' : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
        rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
      rw [hx']
      simp only [d, D, scale, ENNReal.ofReal_mul (by positivity : 0 ≤ flowG L β ^ 2 * chiReal L β),
        ENNReal.ofReal_mul (by positivity : 0 ≤ flowG L β ^ 2), ENNReal.ofReal_pow hG.le,
        ENNReal.ofReal_mul hG.le, ENNReal.ofReal_natCast]
      ring
    unfold prob absKernel
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ flowG L β ^ 2 * chiReal L β * A.1.card),
      ENNReal.ofReal_natCast]
    change (C.1.card * rootProb L β C.1 / susceptibility L β) *
      ((∑' z : Site, K (C.1.image (· + z))) / (d * C.1.card)) = _
    simp only [div_eq_mul_inv, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inr hC)]
    rw [mul_assoc _ (scale L β)⁻¹, ← ENNReal.mul_inv (.inl (scale_pos hL hβ)) (.inr hD),
      ← hc, ENNReal.mul_inv (.inr (show d ≠ ⊤ from ENNReal.ofReal_ne_top))
        (.inl (susceptibility_lt_top hβ).ne)]
    conv_rhs => rw [← one_mul (_ * _), ← ENNReal.mul_inv_cancel hC (ENNReal.natCast_ne_top _)]
    ring
  simp_rw [he, div_eq_mul_inv, ENNReal.tsum_mul_right]
  have e := Auxiliary1208.sum_shape (fun B => rootProb L β B * ∑' z : Site, K (B.image (· + z)))
    (by rw [rootProb, Auxiliary93.rootProb_eq]; simp)
  rw [e, rooted_shifts L β K]
  refine (mul_le_mul_left (mul_le_mul_left (path_dom hL hβ A hp) _) _).trans_eq ?_
  rw [mul_assoc _ (scale L β), ENNReal.mul_inv_cancel (scale_pos hL hβ) ENNReal.ofReal_ne_top,
    mul_one]
  rfl

private noncomputable def cut := ENNReal.ofReal (129 / 128)
private noncomputable def excess (L : ℕ) (β : ℝ≥0) (A : Pieces) :=
  if 129 / 128 < attachRate L β 1 A then rate L β A else 0

private theorem split_rate (L : ℕ) (β : ℝ≥0) (A : Pieces) :
    rate L β A ≤ cut + excess L β A := by
  unfold excess
  split
  · exact le_add_self
  · rename_i h
    rw [add_zero]
    exact ENNReal.ofReal_le_ofReal (le_of_not_gt h)

private theorem excess_sq (L : ℕ) (β : ℝ≥0) (A : Pieces) :
    cut * excess L β A + rate L β A * excess L β A ≤
      ENNReal.ofReal 40000 * ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2) := by
  unfold excess
  split
  · rename_i h
    have ha : 0 ≤ attachRate L β 1 A := by linarith
    unfold cut rate
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 129 / 128), ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (128 * attachRate L β 1 A - 129)]
  · simp

private noncomputable def rowMass (L : ℕ) (β : ℝ≥0) (A : Shape) :=
  ∑' C, prob L β C * absKernel L β A C

private theorem row_excess (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Shape) (hp : 0 < prob L β A) :
    rowMass L β A - cut ^ 2 ≤ cut * excess L β A.1 + avgEdge L β A.1 (excess L β) := by
  have hA : (A.1.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr A.2.card_pos.ne'
  have hn := mul_ne_zero (scale_pos hL hβ) hA
  have hf : scale L β * A.1.card ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  rw [tsub_le_iff_left]
  refine (row_le hL hβ A hp).trans ?_
  calc
    _ ≤ avgEdge L β A.1 (fun C => cut + excess L β C) :=
      ENNReal.div_le_div_right (tsum_le_tsum fun C => mul_le_mul_right (split_rate L β C) _) _
    _ = cut * rate L β A.1 + avgEdge L β A.1 (excess L β) := by
      simp only [avgEdge, mul_add, tsum_add, ENNReal.tsum_mul_right, edge_mass hL hβ, div_eq_mul_inv,
        add_mul]
      rw [mul_right_comm _ cut, mul_assoc (rate L β A.1), ENNReal.mul_inv_cancel hn hf,
        mul_one, mul_comm _ cut]
    _ ≤ cut * (cut + excess L β A.1) + avgEdge L β A.1 (excess L β) :=
      add_le_add_left (mul_le_mul_right (split_rate L β A.1) _) _
    _ = _ := by rw [sq, mul_add, add_assoc]

private theorem mean_excess (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A : Shape, prob L β A * (rowMass L β A - cut ^ 2)) ≤
      ENNReal.ofReal 40000 * eta1 L β := by
  calc
    _ ≤ ∑' A : Shape, prob L β A * (cut * excess L β A.1 + avgEdge L β A.1 (excess L β)) := by
      refine tsum_le_tsum fun A => ?_
      rcases eq_or_ne (prob L β A) 0 with h | h
      · simp [h]
      exact mul_le_mul_right (row_excess hL hβ A (pos_iff_ne_zero.mpr h)) _
    _ = ∑' A : Shape, prob L β A * (cut * excess L β A.1 + rate L β A.1 * excess L β A.1) := by
      have hi (A : Pieces) (z : Site) : excess L β (A.image (· + z)) = excess L β A := by
        simp only [excess, rate, Auxiliary150.attach_one_shift]
      simp only [mul_add, tsum_add, avg_marginal hL hβ _ hi]
    _ ≤ _ := by
      rw [← Auxiliary154.rate_variance hL hβ, Auxiliary1208.volume_sum hβ, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun A => ?_
      rw [finLift_coe, mul_left_comm (ENNReal.ofReal 40000)]
      exact mul_le_mul_right (excess_sq L β A.1) _

private theorem weighted_row (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hvar : ENNReal.ofReal (1 / flowG L β ^ 2) * (ENNReal.ofReal 40000 * eta1 L β) ≤
      ENNReal.ofReal (1 / 128))
    (A : Shape) (_hp : 0 < prob L β A) :
    (∑' C, prob L β C * absKernel L β A C * (1 + (rowMass L β C - cut ^ 2))) ≤
      (33 / 32) * (1 + (rowMass L β A - cut ^ 2)) := by
  let e (C : Shape) := rowMass L β C - cut ^ 2
  have ht : cut ^ 2 + ENNReal.ofReal (1 / 128) ≤ 33 / 32 := by
    unfold cut
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (q := 33 / 32) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have ha : (1 : ℝ≥0∞) ≤ 33 / 32 := by
    refine le_trans ?_ ht
    exact le_add_right (one_le_pow₀ (ENNReal.one_le_ofReal.mpr (by norm_num)))
  simp only [mul_add, mul_one, tsum_add]
  calc
    _ ≤ rowMass L β A + ENNReal.ofReal (1 / 128) := by
      refine add_le_add le_rfl (le_trans ?_ hvar)
      refine le_trans ?_ (mul_le_mul_right (mean_excess hL hβ) _)
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun C => ?_
      rw [mul_comm (prob L β C), mul_assoc]
      exact mul_le_mul_left (absKernel_cap hL hβ A C) _
    _ ≤ e A + cut ^ 2 + ENNReal.ofReal (1 / 128) := add_le_add (le_tsub_add) le_rfl
    _ ≤ _ := by
      rw [add_assoc, add_comm (e A)]
      exact add_le_add ht (le_mul_of_one_le_left' ha)

/-- The variance controls exceptional rows, uniformly in the frequency. -/
theorem norm_from_variance (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hvar : ENNReal.ofReal (1 / flowG L β ^ 2) * (ENNReal.ofReal 40000 * eta1 L β) ≤
      ENNReal.ofReal (1 / 128)) (θ : UnitAddTorus (Fin 6)) :
    F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33 / 32 := by
  let w (A : Shape) := 1 + (rowMass L β A - cut ^ 2)
  have hw (A : Shape) : w A ≠ 0 := by simp [w]
  have hf (A : Shape) : w A ≠ ⊤ := by
    have hr : rowMass L β A ≤ ENNReal.ofReal (1 / flowG L β ^ 2) := by
      refine (tsum_le_tsum fun C => mul_le_mul_right (absKernel_cap hL hβ A C) _).trans_eq ?_
      rw [ENNReal.tsum_mul_right, Auxiliary1208.prob_total hβ, one_mul]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsub_le_self.trans hr)⟩
  refine iSup_le fun f => iSup_le fun h => ?_
  have sq_le {x y : ℝ≥0∞} : x ^ (1 / 2 : ℝ) ≤ y ↔ x ≤ y ^ 2 := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), ← ENNReal.rpow_mul]
    norm_num [ENNReal.rpow_two]
  apply sq_le.mpr
  have hi := sq_le.mp h
  rw [one_pow, Auxiliary1208.volume_sum hβ] at hi
  rw [Auxiliary1208.volume_sum hβ]
  exact (schur_weighted (prob L β) (absKernel L β) (fun A => ‖f.1 A.1‖ₑ)
    (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) f.1 A.1‖ₑ)
    w (33 / 32) (absKernel_symm hβ) hw hf (weighted_row hL hβ hvar) (block_majorized hL hβ f)).trans
      (mul_le_of_le_one_right' hi)

private theorem small_ratio {c : ℝ} (hc : 0 < c) :
    ∃ ε > (0 : ℝ), ∀ d G : ℝ, 0 < d → d ≤ ε → c * d ^ (0.287 : ℝ) ≤ G →
      1 / G ^ 2 * (40000 * d) ≤ 1 / 128 := by
  have lim : Tendsto (fun d : ℝ => 40000 / c ^ 2 * d ^ (0.426 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0 : ℝ) 0.426
      (Or.inr (by norm_num))).tendsto.const_mul (40000 / c ^ 2)
    simpa only [Real.zero_rpow (by norm_num : (0.426 : ℝ) ≠ 0), mul_zero] using h
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    (lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 128)))
  refine ⟨r / 2, by positivity, fun d G hd hε hG => ?_⟩
  have hs := hr' (y := d) (by rw [Real.dist_eq, sub_zero, abs_of_pos hd]; linarith)
  calc
    _ ≤ 1 / (c * d ^ (0.287 : ℝ)) ^ 2 * (40000 * d) := by gcongr
    _ = 40000 / c ^ 2 * d ^ (0.426 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hd.le]
      field_simp
      rw [← Real.rpow_add hd]
      norm_num
    _ ≤ _ := hs.le

/-- The norm half of eq:operator-global, using the full range of provisional bounds. -/
theorem stopped_norm (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ, F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ 33 / 32 := by
  obtain ⟨c, hc, _, _, _, _, _, _, N, hN⟩ :=
    stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₁
  obtain ⟨ε, he, hsmall⟩ := small_ratio hc
  refine ⟨max 1 (max N ⌈c₀⁻¹ / ε⌉₊), ?_⟩
  intro L hL T H β hβ ht hT
  obtain ⟨hL, hNle, hε⟩ := (max_le_iff.mp hL).imp_right max_le_iff.mp
  have hh := (half_le_self (sq_nonneg (entryR L))).trans ht
  have hG := ((hN L hNle T H).2.2 β hβ hh hT).2.2.2.1
  obtain ⟨hd, hd'⟩ := Auxiliary154.small_coupling hL H he hε hβ ht hT
  apply norm_from_variance hL hβ
  have hv := Auxiliary154.eta_le H hβ hh hT
  refine (mul_le_mul_right (mul_le_mul_right hv _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hsmall _ _ hd hd' hG)

end Auxiliary2974.GlobalOperatorNormAndSquareIntegral

end Z6
