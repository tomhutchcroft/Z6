module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.CommonBoundaryRootedRowReduction
import all Z6.Proofs.CommonBoundaryRootedRowReductionAux
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Assembly.BetaLeFlowB
import Z6.Concentration.FirstEdge
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.LatticeWeakConvolutionPowerBound
import Z6.External.YoungConvolution
import Z6.External.WeakLp
import Z6.Evolution.MarkResidualAndKernelIdentities

/-!
# Common-boundary mass on the coarse entry interval

We expand the contact boundary form over finite cluster triples. The two independent ends give two
marked arms. Rerooting at the shared vertex and applying the three-arm estimate gives the sum of
K₁ K₃².

On this window the coarse weak L^(3/2) bound and unit mass give a strong L^(7/5) bound for the
scaled smoothed kernel. Young's inequality twice and Hölder yield the required sum. This uses only
the marked tree, boundary form and coarse regime inputs. The two dyadic inputs and the stopped
intensity range are hypotheses but are not used.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary1338

open Auxiliary523

private theorem two_ends (L : ℕ) (β : ℝ≥0) (C : Finset Site) :
    (∑' A : Finset Site, ∑' B : Finset Site, Auxiliary93.edge L β C A *
      (Auxiliary93.edge L β C B * mergeRate L C ((A : Set Site) ∩ B))) ≤
    ∑' w, Auxiliary259.attach L C w * Auxiliary259.markedArm L β C w ^ 2 := by
  let g (w : Site) := Auxiliary259.attach L C w * Auxiliary259.markedArm L β C w
  calc
    _ ≤ ∑' A : Finset Site, ∑' w, Auxiliary93.edge L β C A * (if w ∈ A then g w else 0) := by
      refine tsum_le_tsum fun A => ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_indicator_eq_sum]
      exact mul_le_mul_right (Auxiliary259.exterior_overlap_le L β C A) _
    _ ≤ _ := by
      rw [tsum_comm]
      refine tsum_le_tsum fun w => ?_
      rw [pow_two, ← mul_assoc]
      refine (le_of_eq ?_).trans (mul_le_mul_right (Auxiliary259.exterior_marked_le L β C w) (g w))
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun A => by
        by_cases hw : w ∈ A <;> simp only [Auxiliary93.edge, hw, ite_true, ite_false, mul_zero]
        ac_rfl

-- Move the root from a uniformly chosen site in C to the common boundary site w.
private theorem shift_root (L : ℕ) (β : ℝ≥0) (F : Finset Site → Site → ℝ≥0∞)
    (hf : ∀ C w, F (C.image (· + w)) w = F C 0) :
    (∑' C : Finset Site, Auxiliary93.rootProb L β C / C.card * ∑' w, F C w) =
      ∑' C : Finset Site, Auxiliary93.shapeProb L β ∅ C * F C 0 := by
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  calc
    _ = ∑' w : Site, ∑' C : Finset Site, if -w ∈ C then
        Auxiliary93.shapeProb L β ∅ C / C.card * F C 0 else 0 := by
      refine tsum_congr fun w => ?_
      rw [← (Auxiliary93.translate w).tsum_eq]
      refine tsum_congr fun C => ?_
      have hs := Auxiliary93.shapeProb_shift L β ∅ C w
      rw [Finset.image_empty] at hs
      rw [Auxiliary93.translate_apply, hf, Auxiliary93.rootProb, Auxiliary93.rootProb_eq, hs,
        Finset.card_image_of_injective _ (add_left_injective w)]
      by_cases h : -w ∈ C <;> simp [h]
    _ = _ := by
      rw [tsum_comm]
      refine tsum_congr fun C => ?_
      let a := Auxiliary93.shapeProb L β ∅ C / C.card * F C 0
      refine ((Equiv.neg Site).tsum_eq (fun w => if w ∈ C then a else 0)).trans ?_
      rw [tsum_indicator_eq_sum C (fun _ => a), Finset.sum_const, nsmul_eq_mul]
      obtain rfl | hC := C.eq_empty_or_nonempty
      · simp
      have hc : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.card_ne_zero
      unfold a
      rw [← mul_assoc, mul_comm (C.card : ℝ≥0∞), ENNReal.div_mul_cancel hc (ENNReal.natCast_ne_top _)]

private theorem middle (L : ℕ) (β : ℝ≥0)
    (hm : ∀ z, volumeMarkedTwoPoint L β z ≤
      susceptibility L β * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z) :
    let τ := twoPoint L β
    let K := j L ⋆ᵣ₊ τ
    (∑' C : Finset Site, Auxiliary93.shapeProb L β ∅ C *
      (Auxiliary259.attach L C 0 * Auxiliary259.markedArm L β C 0 ^ 2)) ≤
      susceptibility L β ^ 2 * ∑' z, K z * (K ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z ^ 2 := by
  intro τ K
  let g (c : Site) := ∑' v, j L (v - c) * volumeMarkedTwoPoint L β (v - 0)
  have ha (C : Finset Site) : Auxiliary259.markedArm L β C 0 = ∑ c ∈ C, g c := by
    simp only [g, Auxiliary259.markedArm, attach_finset, Finset.sum_mul,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hk (z : Site) : rawIncoming L β z = K z := (conv_eq _ _ _).symm
  have hd (z : Site) : (∑' c, g c * τ (z - c)) ≤
      susceptibility L β * (K ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z := by
    rw [distal_arm L β z 0, sub_zero, conv_eq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun v => ?_
    rw [hk, mul_left_comm]
    exact mul_le_mul_right (hm _) _
  simp only [ha, attach_finset, pow_two, ← mul_assoc]
  refine (middle_weight_le L β ∅ (fun a => j L (0-a)) g g).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  have h1 : (∑' a, j L (0 - a) * twoPointOff L β ∅ a z) ≤ K z := by
    refine (tsum_le_tsum fun a => mul_le_mul_right (Auxiliary227.twoPointOff_le_twoPoint L β ∅ a z)
      (j L (0-a))).trans_eq ?_
    rw [incoming_arm, sub_zero, hk]
  exact (mul_le_mul' (mul_le_mul' h1 (hd z)) (hd z)).trans_eq (by ac_rfl)

private theorem raw_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : boundaryMass L β = ∫⁻ q, overlapFactor L β q ∂boundaryMeasure L β)
    (hm : ∀ z, volumeMarkedTwoPoint L β z ≤
      susceptibility L β * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z) :
    let τ := twoPoint L β
    let K := j L ⋆ᵣ₊ τ
    boundaryMass L β ≤ (β : ℝ≥0∞) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) *
      (susceptibility L β ^ 2 * ∑' z, K z * (K ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z ^ 2) := by
  intro τ K
  let Z := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
  let F (C : Finset Site) (w : Site) := Auxiliary259.attach L C w * Auxiliary259.markedArm L β C w ^ 2
  have hs (C : Finset Site) (w : Site) : F (C.image (· + w)) w = F C 0 := by
    have ha := Auxiliary259.attach_shift L C w 0
    have hm' := Auxiliary259.markedArm_shift L β C w 0
    simp only [zero_add] at ha hm'
    simp only [F, ha, hm']
  rw [hb, Auxiliary93.boundary_atoms hβ, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  calc
    _ ≤ ((β : ℝ≥0∞) / Z) * ∑' p : Auxiliary93.Triple, Auxiliary93.raw L β p *
        mergeRate L p.1 ((p.2.1 : Set Site) ∩ p.2.2) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun p => ?_
      refine (mul_le_mul_right (Auxiliary259.overlapFactor_le_rate L β (Auxiliary93.asBoundary p))
        (Auxiliary93.raw L β p / Z)).trans_eq ?_
      simp only [Auxiliary93.asBoundary, div_eq_mul_inv]
      ac_rfl
    _ ≤ ((β : ℝ≥0∞) / Z) * ∑' C : Finset Site, Auxiliary93.rootProb L β C / C.card * ∑' w, F C w := by
      apply mul_le_mul_right
      rw [tsum_prod']
      refine tsum_le_tsum fun C => ?_
      rw [tsum_prod']
      simp only [Auxiliary93.raw, mul_assoc, ENNReal.tsum_mul_left]
      apply mul_le_mul_right
      simpa only [ENNReal.tsum_mul_left] using two_ends L β C
    _ ≤ _ := by
      rw [shift_root L β F hs]
      exact mul_le_mul_right (middle L β hm) _

-- Interpolation at the exponent required by the seven factors in K₁ K₃².
-- Use the layer-cake argument of Z6.Proofs.LatticeWeakConvolutionPowerBound at 7/5.
private theorem interpolate {m : Measure Site} [SigmaFinite m] {f : Site → ℝ}
    {C : ℝ} (hc : 0 < C) (hm : eLpNorm f 1 m = 1)
    (hw : weakN m (3/2) f ≤ ENNReal.ofReal C) :
    (∫⁻ x, ENNReal.ofReal (|f x| ^ (7/5 : ℝ)) ∂m) ≤
      ENNReal.ofReal (7/5 * (5/2 + C ^ (3/2 : ℝ) * 10)) := by
  have hf := measurable_of_countable f
  have hk := (Auxiliary24.weakK_le_weakN (by norm_num) hf).trans hw
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal hc.le] at ht
  let F (t : ℝ) := m {x | t < |f x|} * ENNReal.ofReal (t ^ (7/5 - 1 : ℝ))
  have hlo (t : ℝ) (h : t ∈ Ioc (0 : ℝ) 1) : F t ≤ ENNReal.ofReal (t ^ (-3/5 : ℝ)) := by
    have ht0 := h.1
    have h1 := Auxiliary220.meas_lt_le_markov hf (m := m) (by rw [hm]; exact ENNReal.one_ne_top) ht0
    rw [hm, ENNReal.toReal_one] at h1
    refine (mul_le_mul_left h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), one_div, ← Real.rpow_neg_one,
      ← Real.rpow_add ht0]
    norm_num
  have hhi (t : ℝ) (h : t ∈ Ioi (1 : ℝ)) :
      F t ≤ ENNReal.ofReal (C ^ (3/2 : ℝ) * t ^ (-11/10 : ℝ)) := by
    have ht0 := zero_lt_one.trans h
    have h1 := Auxiliary24.meas_lt_le_of_weakK (by norm_num) (hk.trans_lt ENNReal.ofReal_lt_top).ne ht0
    refine (mul_le_mul_left h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ht0,
      show -(3/2) + (7/5 - 1 : ℝ) = -11/10 by norm_num]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ENNReal.toReal_nonneg ht (by norm_num)) (by positivity))
  have hi₁ : IntegrableOn (fun t : ℝ => t ^ (-3/5 : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hi₂ : IntegrableOn (fun t : ℝ => t ^ (-11/10 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul m (Eventually.of_forall fun x => abs_nonneg _)
    hf.abs.aemeasurable (by norm_num : (0 : ℝ) < 7/5), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7/5)]
  apply mul_le_mul_right
  change (∫⁻ t in Ioi (0 : ℝ), F t) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine (lintegral_union_le _ _ _).trans ((add_le_add
    (setLIntegral_mono' measurableSet_Ioc hlo) (setLIntegral_mono' measurableSet_Ioi hhi)).trans_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hi₁ (ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht => Real.rpow_nonneg ht.1.le _),
    ← ofReal_integral_eq_lintegral_ofReal (hi₂.const_mul (C ^ (3/2 : ℝ)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (by positivity) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), Real.one_rpow, Real.one_rpow]
  norm_num [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 5/2) (by positivity :
    (0 : ℝ) ≤ C ^ (3/2 : ℝ) * 10)]

private theorem smooth_link {L : ℕ} {β : ℝ≥0} (hc : 0 < chiReal L β) (X : ℝ) (hx : 0 < X)
    (z : Site) :
    ENNReal.ofReal |X * ∑' y, interaction L y * normalizedTwoPoint L β (z - y)| =
      ENNReal.ofReal (X / chiReal L β) * (j L ⋆ᵣ₊ twoPoint L β) z := by
  let g (y : Site) := interaction L y * (twoPoint L β (z-y)).toReal
  have hn (y : Site) : 0 ≤ g y := mul_nonneg (Bridge.interaction_nonneg _ _) ENNReal.toReal_nonneg
  have hs : Summable g := Summable.of_nonneg_of_le hn (fun y => mul_le_of_le_one_right
    (Bridge.interaction_nonneg L y) (by simpa using (ENNReal.toReal_mono ENNReal.one_ne_top
      (twoPoint_le_one L β (z-y))))) (Auxiliary17.summable_interaction L)
  have he : X * (∑' y, interaction L y * normalizedTwoPoint L β (z-y)) =
      X / chiReal L β * ∑' y, g y := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun y => by unfold normalizedTwoPoint g; ring
  rw [he, abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg hn)),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_tsum_of_nonneg hn hs, conv_eq]
  congr 1
  exact tsum_congr fun y => by
    unfold g
    rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _),
      ENNReal.ofReal_toReal (twoPoint_ne_top L β _)]
    rfl

private theorem scaled_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hc : 0 < chiReal L β)
    (X : ℝ) (hx : 0 < X) {C : ℝ} (hC : 0 < C)
    (hw : weakN (ENNReal.ofReal X⁻¹ • Measure.count) (3/2) (fun z =>
      X * ∑' y, interaction L y * normalizedTwoPoint L β (z - y)) ≤ ENNReal.ofReal C) :
    (∑' x, (j L ⋆ᵣ₊ twoPoint L β) x ^ (7/5 : ℝ)) ≤
      ENNReal.ofReal ((7/5 * (5/2 + C ^ (3/2 : ℝ) * 10)) /
        (X⁻¹ * (X / chiReal L β) ^ (7/5 : ℝ))) := by
  let f (z : Site) := X * ∑' y, interaction L y * normalizedTwoPoint L β (z - y)
  let m := Real.toNNReal X⁻¹ • (Measure.count : Measure Site)
  have : SigmaFinite m := MeasureTheory.SMul.sigmaFinite _
  have hm : eLpNorm f 1 m = 1 := by
    change eLpNorm f 1 (ENNReal.ofReal X⁻¹ • Measure.count) = 1
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable f).aestronglyMeasurable,
      lintegral_smul_measure, smul_eq_mul, lintegral_count]
    simp only [Real.eNorm_eq_ofReal_abs, f, smooth_link hc X hx, ENNReal.tsum_mul_left]
    rw [tsum_conv, j_mass hL, one_mul, tsum_twoPoint,
      ← show ENNReal.ofReal (chiReal L β) = susceptibility L β by
        rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hc.ne', inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one]
  have h := interpolate (m := m) hC hm hw
  change (∫⁻ x, ENNReal.ofReal (|f x| ^ (7/5 : ℝ)) ∂(ENNReal.ofReal X⁻¹ • Measure.count)) ≤ _ at h
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_count] at h
  simp only [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/5),
    f, smooth_link hc X hx, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 7/5),
    ENNReal.tsum_mul_left] at h
  rw [ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    mul_assoc]
  exact h

private theorem young_bound (K τ : Site → ℝ≥0∞) {B : ℝ≥0∞}
    (hk : ∑' z, K z ^ (7/5 : ℝ) ≤ B) (ht : ∑' z, τ z ^ (7/5 : ℝ) ≤ B) :
    ∑' z, K z * (K ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z ^ 2 ≤ B ^ 5 := by
  let N (p : ℝ) (f : Site → ℝ≥0∞) := (∑' z, f z ^ p) ^ (1/p)
  let H := K ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
  let b := B ^ (1/(7/5) : ℝ)
  have hk' : N (7/5) K ≤ b := ENNReal.rpow_le_rpow hk (by norm_num)
  have ht' : N (7/5) τ ≤ b := ENNReal.rpow_le_rpow ht (by norm_num)
  have h2 : N (7/3) (τ ⋆ᵣ₊ τ) ≤ b * b := by
    refine le_trans ?_ (mul_le_mul' ht' ht')
    simp only [N, conv_eq]
    exact young_tsum_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) τ τ
  have h3 : N 7 H ≤ b * (b * b) := by
    refine le_trans ?_ (mul_le_mul' hk' h2)
    unfold H N
    simp only [conv_eq K]
    exact young_tsum_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) K (τ ⋆ᵣ₊ τ)
  have h := tsum_mul_rpow_three_le (fun z => K z ^ (7/5 : ℝ)) (fun z => H z ^ (7 : ℝ))
    (fun z => H z ^ (7 : ℝ)) (α := 1/(7/5)) (β := 1/7) (γ := 1/7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [← ENNReal.rpow_mul, show 7/5 * (1/(7/5)) = (1 : ℝ) by norm_num,
    show 7 * (1/7) = (1 : ℝ) by norm_num, ENNReal.rpow_one, mul_assoc] at h
  simp only [pow_two]
  refine (h.trans (mul_le_mul' hk' (mul_le_mul' h3 h3))).trans_eq ?_
  calc
    _ = b ^ 7 := by ring
    _ = _ := by
      unfold b
      rw [← ENNReal.rpow_mul_natCast, show 1/(7/5) * ((7 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast]

private theorem first_edge_bound {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ) ≤ 2)
    {T : ℝ} (hk : (∑' z, (j L ⋆ᵣ₊ twoPoint L β) z ^ (7/5 : ℝ)) ≤ ENNReal.ofReal T) :
    let τ := twoPoint L β
    let K := j L ⋆ᵣ₊ τ
    ∑' z, K z * (K ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z ^ 2 ≤
      ENNReal.ofReal (((1 + 2 ^ (7/5 : ℝ)) * max 1 T) ^ 5) := by
  intro τ K
  have hT : 1 ≤ max 1 T := le_max_left _ _
  have hp := zero_lt_one.trans_le hT
  rw [ENNReal.ofReal_pow (by positivity)]
  apply young_bound
  · exact hk.trans (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans
      (le_mul_of_one_le_left hp.le (le_add_of_nonneg_right (by positivity)))))
  have he (z : Site) : τ z ^ (7/5 : ℝ) ≤
      atm z + ENNReal.ofReal (2 ^ (7/5 : ℝ)) * K z ^ (7/5 : ℝ) := by
    by_cases hz : z = 0
    · apply le_add_right
      simpa [atm, hz] using ENNReal.rpow_le_rpow (twoPoint_le_one L β z)
        (by norm_num : (0 : ℝ) ≤ 7/5)
    apply le_add_left
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    refine (Auxiliary17.twoPoint_le_firstEdge L β hz).trans ?_
    refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) (K z))
    unfold K
    rw [conv_eq, ← ENNReal.tsum_mul_left]
    exact le_of_eq (tsum_congr fun y => by rw [ENNReal.ofReal_mul β.coe_nonneg, mul_assoc]; rfl)
  refine (tsum_le_tsum he).trans ?_
  rw [tsum_add, tsum_atm, ENNReal.tsum_mul_left, add_mul, one_mul,
    ENNReal.ofReal_add hp.le (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact add_le_add (by simp)
    (mul_le_mul_right (hk.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) _)

private theorem unscale {D c j χ X : ℝ} (hD : 0 < D) (hc : 0 < c) (hj : 0 < j)
    (hχ : 0 < χ) (hx : 0 < X) (hl : 1 ≤ j ^ 2 * χ) (hs : c * χ ^ 3 ≤ 8 * j * X) :
    ((1 + 2 ^ (7/5 : ℝ)) * max 1 (D / (X⁻¹ * (X / χ) ^ (7/5 : ℝ)))) ^ 5 ≤
      ((1 + 2 ^ (7/5 : ℝ)) ^ 5 * max 1 (D ^ 5 * (8/c) ^ 2)) * j ^ 2 * χ := by
  have hr : χ ^ 3 / X ≤ 8/c * j := by
    field_simp
    linarith
  rw [mul_pow, mul_assoc _ (j ^ 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (D / (X⁻¹ * (X / χ) ^ (7/5 : ℝ))) 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hl
  rw [max_eq_right h, div_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show 7/5 * ((5 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ = D ^ 5 * (χ ^ 3 / X) ^ 2 * χ := by field_simp
    _ ≤ D ^ 5 * (8/c * j) ^ 2 * χ := by gcongr
    _ = D ^ 5 * (8/c) ^ 2 * (j ^ 2 * χ) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

private theorem normalize {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hχ : 0 < chiReal L β) (hg : 1/2 ≤ flowG L β) (hb : (β : ℝ) ≤ 2)
    {A : ℝ} (ha : 0 < A) {S : ℝ≥0∞}
    (hs : S ≤ ENNReal.ofReal (A * entryJ L ^ 2 * chiReal L β)) :
    (β : ℝ≥0∞) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) *
      (susceptibility L β ^ 2 * S) ≤ ENNReal.ofReal (8 * A * entryJ L ^ 2) := by
  have hg' : 0 < flowG L β := by linarith
  have he : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  refine (mul_le_mul_right (mul_le_mul_right hs _) _).trans ?_
  rw [he, ← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 / ((1/2 : ℝ) ^ 2 * chiReal L β ^ 3) *
        (chiReal L β ^ 2 * (A * entryJ L ^ 2 * chiReal L β)) := by gcongr
    _ = _ := by field_simp; ring

end Auxiliary1338

open Auxiliary1338

set_option linter.unusedVariables false in
theorem entry_operator_common_boundary_mass_of_inputs
    (h_contact_operator_boundary_form : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
    (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤),
    let G := flowG L β
    let χ := chiReal L β
    let kernel (A B : Finset (Fin 6 → ℤ)) :=
      ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
        ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
          ENNReal.ofReal (attachWeight L B v)
    let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
      ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
    let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
      (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
    let 𝓑 := finLift fun A =>
      volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
    let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
    let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
    let diff (A : Set (Fin 6 → ℤ)) :=
      conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
    let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
    let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
        (ω : Bond → Bool) (B : clustersOff A ω) :=
      (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B
    (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
    (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
      ∀ A : Finset (Fin 6 → ℤ),
        (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
        Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
    (∀ A : Finset (Fin 6 → ℤ),
      Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
    Integrable (weighted diff) (percolationMeasure L β) ∧
    Integrable integrand (boundaryMeasure L β) ∧
    (volumeBiasedComplex L β (fun _ A => diff A) =
      ∫ q, integrand q ∂boundaryMeasure L β) ∧
    boundaryMass L β =
      ∫⁻ q, ENNReal.ofReal (boundaryWeight q) ∂boundaryMeasure L β)
    (h_entry_marked_two_point_tree_bounds : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let χ := susceptibility L β
    ∀ z, volumeMarkedTwoPoint L β z ≤ χ * τ2 z ∧
      volumeSquaredMarkedTwoPoint L β z ≤ χ ^ 3 * τ2 z + 2 * χ ^ 2 * (τ ⋆ᵣ₊ τ2) z)
    (h_entry_positive_scale_decomposition : ∀ (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀),
    ∃ Cnorm : ℝ, 0 < Cnorm ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let χ := chiReal L β
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ χ →
      c ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
      (let τγ := twoPoint L γ
       let τγ2 := τγ ⋆ᵣ₊ τγ
       (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
         ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
    (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
        (if a = 0 then atom z else 0) +
          ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
        let Y := (2 : ℝ) ^ n
        (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
        (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
        ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
            ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')) ∧
    (3 < r + s + m →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
        (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3))) ∧
    (let K1 := J ⋆ᵣ₊ τ
     let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
     let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
     (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * entryJ L) ∧
     (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * entryJ L * (1 + Real.log χ)) ∧
     (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
       ENNReal.ofReal (Cnorm * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
     (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ) ∧
     (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ ^ 2)))
    (h_entry_stopped_dyadic_history_and_kernel_bounds :
    ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
      let τ := twoPoint L β
      let χ := chiReal L β
      let j := entryJ L
      let qJ := entryQJ L
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        1 / 2 ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
        stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
      (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
          (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
        ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
          let Y := (2 : ℝ) ^ n
          (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
          (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
          ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
              ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
      (3 < r + s + m →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
          (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
            ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
      (let K1 := J ⋆ᵣ₊ τ
       let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
       let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
       (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
       (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
       (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
       (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
       (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
       0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0))
    (h_entry_coarse_stopped_intensity_range :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ε₀ Cstar T : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 2 → 0 < Cstar →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      te ≤ T → T ≤ entryS0 L →
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L γ → flowTime L γ ≤ T → good γ) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        βe ≤ β ∧ (β : ℝ) - βe ≤ 2 * Real.exp (-te) ∧ (β : ℝ) ≤ 2 ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2)
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      boundaryMass L β ≤ ENNReal.ofReal (C * entryJ L ^ 2) := by
  -- Use the coarse weak norm directly for the seven-factor estimate. The score
  -- inequality gives the intensity bound, so no stopped history is needed.
  clear h_entry_positive_scale_decomposition h_entry_stopped_dyadic_history_and_kernel_bounds
    h_entry_coarse_stopped_intensity_range
  obtain ⟨Cb, C, _, _, hC, _, L₀, hL₀, hcoarse, hsmall, _, _⟩ := h_entry_coarse_early_regime
  obtain ⟨L₁, hL₁, hclose⟩ := hsmall (1/2) (by norm_num)
  obtain ⟨c, _, hc, _, hq⟩ := entry_parameters.2
  let D : ℝ := 7/5 * (5/2 + C ^ (3/2 : ℝ) * 10)
  let A : ℝ := (1 + 2 ^ (7/5 : ℝ)) ^ 5 * max 1 (D ^ 5 * (8/c) ^ 2)
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max Cb 2, 8 * A, by positivity, by positivity, L₁, hL₀.trans hL₁, ?_⟩
  intro L hL β hβ ht hu
  have hL' := hL₀.trans (hL₁.trans hL)
  have hj := entryJ_pos hL'
  have hr := zero_le_one.trans (one_le_entryR hL')
  have hl := (mul_le_mul_of_nonneg_right (le_max_left Cb 2) hr).trans ht
  obtain ⟨hG, _, hW, _⟩ := hcoarse L (hL₁.trans hL)
  have hg := hG β hβ hl hu
  have hw := hW β hβ hl hu
  have hb : (β : ℝ) ≤ 2 := by
    refine (beta_le_flowB hL' hβ).trans ?_
    rw [flowB, div_le_iff₀ (by linarith : 0 < flowG L β)]
    have hv := Real.sqrt_le_sqrt (Auxiliary521.flowV_le_one hβ)
    rw [Real.sqrt_one] at hv
    linarith
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hjχ : 1 ≤ entryJ L ^ 2 * chiReal L β := by
    rw [mul_comm, ← inv_le_iff_one_le_mul₀ (by positivity : 0 < entryJ L ^ 2),
      ← Real.log_le_log_iff (by positivity) hχ, ← inv_pow, Real.log_pow]
    have h2 := (mul_le_mul_of_nonneg_right (le_max_right Cb 2) hr).trans ht
    rw [entryR, flowTime] at h2
    push_cast
    linarith
  have hq' := Auxiliary521.entryQJ_pos hL'
  have hs : 1/2 * entryQJ L ≤ flowS L β := by
    have h := hclose L hL β hβ hl hu
    rw [← le_div_iff₀ hq']
    linarith [neg_le_abs (flowS L β / entryQJ L - 1),
      abs_nonneg (flowG L β - 1), abs_nonneg (flowV L β - 1)]
  have he : corrLength L β ^ 6 = (flowS L β * chiReal L β) ^ 3 := by
    rw [flowS, div_mul_cancel₀ _ hχ.ne', ← corrLength_sq, ← pow_mul]
  have hS : 0 < flowS L β := lt_of_lt_of_le (by positivity) hs
  have hx : 0 < corrLength L β ^ 6 := by rw [he]; positivity
  have hscale : c * chiReal L β ^ 3 ≤ 8 * entryJ L * corrLength L β ^ 6 := by
    rw [he]
    calc
      _ ≤ entryJ L * entryQJ L ^ 3 * chiReal L β ^ 3 := by gcongr; exact (hq L hL').2.2.1
      _ = 8 * entryJ L * (1/2 * entryQJ L * chiReal L β) ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hform := h_contact_operator_boundary_form L hL' β hβ 0 (fun _ => 0)
    (by simp) (Auxiliary257.vb_lt_top hβ _ 0 ENNReal.zero_ne_top (by simp))
  refine (raw_bound hβ hform.2.2.2.2.2.2 (fun z =>
    (h_entry_marked_two_point_tree_bounds L β hβ z).1)).trans ?_
  apply normalize hβ hχ hg hb hA
  exact (Auxiliary1338.first_edge_bound hb (scaled_bound hL' hβ hχ _ hx hC hw)).trans
    (ENNReal.ofReal_le_ofReal (unscale hD hc hj hχ hx hjχ hscale))

end Z6
