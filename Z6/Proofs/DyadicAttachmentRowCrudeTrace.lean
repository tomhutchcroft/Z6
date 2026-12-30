module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.LambdaFlow
import Z6.Assembly.PhiBounds
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.StoppedHistoryComparisons
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedScalarRatios
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-!
# Crude trace bound for one dyadic source block

The restored profile is estimated by Parseval at the earlier intensity, and its square is averaged
against the marked kernel at the final intensity.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary357

open Set
open Auxiliary214

private abbrev Site := Fin 6 → ℤ
private abbrev Torus := UnitAddTorus (Fin 6)

private theorem restore_source {L : ℕ} {γ : ℝ≥0}
    (A : Finset Site) (v : Site) {P : Site → ℝ}
    (hP : ∀ i, P i ≤ 2 * (twoPointOff L γ A i v).toReal) :
    (∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
      ENNReal.ofReal (P i)) ≤ ENNReal.ofReal (2 * tw L γ A v) := by
  classical
  have hpoint (i : Site) :
      ENNReal.ofReal (P i) ≤ ENNReal.ofReal 2 * twoPoint L γ (i - v) := by
    have hp := ENNReal.toReal_mono (twoPoint_ne_top L γ (v - i))
      (Auxiliary227.twoPointOff_le_twoPoint L γ A i v)
    rw [show v - i = -(i - v) by abel, twoPoint_neg] at hp
    rw [← ENNReal.ofReal_toReal (twoPoint_ne_top L γ (i - v)),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal ((hP i).trans (by gcongr))
  have hsum (a : Site) : Summable (fun i : Site =>
      interaction L (i - a) * (twoPoint L γ (i - v)).toReal) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg)
      (fun i => mul_le_of_le_one_right (Bridge.interaction_nonneg L _)
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L γ (i - v))))
      (summable_J L a)
  calc
    _ ≤ ∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
          (ENNReal.ofReal 2 * twoPoint L γ (i - v)) := by
        exact tsum_le_tsum fun i => mul_le_mul_right (hpoint i) _
    _ ≤ ∑' i : Site, ENNReal.ofReal (attachWeight L A i) *
          (ENNReal.ofReal 2 * twoPoint L γ (i - v)) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective (fun j =>
          ENNReal.ofReal (attachWeight L A j) * (ENNReal.ofReal 2 * twoPoint L γ (j - v)))
    _ = _ := by
      simp_rw [mul_left_comm _ (ENNReal.ofReal 2)]
      rw [ENNReal.tsum_mul_left]
      simp_rw [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun a _ => Bridge.interaction_nonneg L _), Finset.sum_mul]
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), tw,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_sum_of_nonneg
          (fun a _ => tsum_nonneg fun _ => mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg)]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun _ => mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg) (hsum a)]
      refine tsum_congr fun i => ?_
      rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _), ENNReal.ofReal_toReal (twoPoint_ne_top L γ _)]

private theorem parseval_source {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (s : Site → ℝ≥0∞)
    (hs : ∀ v, s v ≤ ENNReal.ofReal (2 * tw L γ A v)) :
    ∑' v, s v ^ 2 ≤ ENNReal.ofReal (4 * chiReal L γ ^ 2) *
      ∫⁻ θ : Torus, ENNReal.ofReal (‖∑ a ∈ A, mFourier a θ‖ ^ 2 * phi L γ θ ^ 2) := by
  obtain ⟨hn, hsum, hFourier⟩ := tw_facts hL hγ A
  have hc := chiReal_pos' hγ
  calc
    _ ≤ ∑' v, (ENNReal.ofReal (2 * tw L γ A v)) ^ 2 :=
      tsum_le_tsum fun v => pow_le_pow_left' (hs v) _
    _ = ENNReal.ofReal (4 : ℝ) * ∑' v, ‖(tw L γ A v : ℂ)‖ₑ ^ 2 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun v => ?_
      rw [← ofReal_norm_sq, Complex.norm_real, Real.norm_of_nonneg (hn v),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_pow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hn v))]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (4 : ℝ) * ∫⁻ θ : Torus,
        ‖∑' v, (tw L γ A v : ℂ) • mFourier v θ‖ₑ ^ 2 :=
      mul_le_mul_right (hy_dual _ (summable_norm_ofReal hsum hn)) _
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
      apply mul_le_mul_right
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun θ => ?_
      rw [← ofReal_norm_sq, ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (‖∑ a ∈ A, mFourier a θ‖ * (chiReal L γ * |phi L γ θ|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hFourier θ) _
        _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring

private theorem mean_source_square {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hγ : (γ : ℝ≥0∞) < criticalIntensity L)
    (s : Finset Site → Site → ℝ≥0∞)
    (hs : ∀ A v, s A v ≤ ENNReal.ofReal (2 * tw L γ A v)) :
    volumeBiased L β (finLift fun A => (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v ^ 2) ≤
      ENNReal.ofReal (4 * chiReal L γ ^ 2 * zetaReal L β) *
        ∫⁻ θ : Torus, ENNReal.ofReal (markedKernelHat L β θ).re *
          ENNReal.ofReal (phi L γ θ ^ 2) := by
  let m (θ : Torus) (A : Set Site) :=
    ENNReal.ofReal (normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2)
  let r (θ : Torus) := ENNReal.ofReal (phi L γ θ ^ 2)
  let c := ENNReal.ofReal (4 * chiReal L γ ^ 2 * zetaReal L β)
  have hmark (θ : Torus) : volumeBiased L β (m θ) =
      ENNReal.ofReal (markedKernelHat L β θ).re := by
    have hh := mark_residual_and_kernel_identities_of_inputs
      (fun _ hl _ hb => attachment_normalization hl hb)
      (fun _ _ hb => fourier_mark_norm hb) hL hβ θ
    exact volumeBiased_mark_eq hβ θ hh.2.2.2.1 hh.2.2.2.2.1
  have hnorm (A : Finset Site) (θ : Torus) :
      (A.card : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (‖∑ a ∈ A, mFourier a θ‖ ^ 2 * phi L γ θ ^ 2) =
      ENNReal.ofReal (zetaReal L β) * (m θ A * r θ) := by
    by_cases hA : A.card = 0
    · rw [Finset.card_eq_zero.mp hA]
      simp [m, normalizedVolume]
    have hp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
    have hz := zetaReal_pos' hβ
    simp only [m, r, normalizedVolume, encard_toReal_coe]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hp.le hz.le) (sq_nonneg _)),
      ← ENNReal.ofReal_mul hz.le, fourierMark_coe, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_natCast]
    congr 1
    field_simp
  have hm (A : Finset Site) : Measurable fun θ => m θ A * r θ :=
    (((continuous_X A).norm.pow 2).const_mul _).measurable.ennreal_ofReal.mul
      ((continuous_phi hγ).pow 2).measurable.ennreal_ofReal
  have hA (A : Finset Site) : (A.card : ℝ≥0∞)⁻¹ * (∑' v, s A v ^ 2) ≤
      c * ∫⁻ θ : Torus, m θ A * r θ := by
    refine (mul_le_mul_right (parseval_source hL hγ A (s A) (hs A)) _).trans_eq ?_
    have hm' : Measurable (fun θ : Torus =>
        ENNReal.ofReal (‖∑ a ∈ A, mFourier a θ‖ ^ 2 * phi L γ θ ^ 2)) :=
      (((continuous_finsetSum A fun a _ => (mFourier a).continuous).norm.pow 2).mul
        ((continuous_phi hγ).pow 2)).measurable.ennreal_ofReal
    rw [← mul_assoc, mul_comm (A.card : ℝ≥0∞)⁻¹, mul_assoc, ← lintegral_const_mul _ hm']
    simp_rw [hnorm]
    dsimp only [c]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * chiReal L γ ^ 2)]
  rw [Auxiliary214.volumeBiased_eq_tsum hβ]
  calc
    _ ≤ ∑' A : Finset Site, wt L β A * (c * ∫⁻ θ : Torus, m θ A * r θ) := by
      refine tsum_le_tsum fun A => ?_
      rw [finLift_coe]
      exact mul_le_mul_right (hA A) _
    _ = c * ∫⁻ θ : Torus, ENNReal.ofReal (markedKernelHat L β θ).re * r θ := by
      simp_rw [mul_left_comm (wt L β _) c, ENNReal.tsum_mul_left, ← lintegral_const_mul _ (hm _)]
      congr 1
      rw [← lintegral_tsum fun A => ((hm A).const_mul _).aemeasurable]
      refine lintegral_congr fun θ => ?_
      simp_rw [← mul_assoc, ENNReal.tsum_mul_right, ← Auxiliary214.volumeBiased_eq_tsum hβ, hmark θ]

/-- Change the normalized torus measure between two intensities. -/
private theorem scale_lintegral {L : ℕ} {β γ : ℝ≥0} (hγ : 0 < corrLength L γ)
    (f : Torus → ℝ≥0∞) :
    ∫⁻ θ, f θ ∂nuMeasure L β =
      ENNReal.ofReal (corrLength L β ^ 6 / corrLength L γ ^ 6) *
        ∫⁻ θ, f θ ∂nuMeasure L γ := by
  have h : ENNReal.ofReal (corrLength L β ^ 6) =
      ENNReal.ofReal (corrLength L β ^ 6 / corrLength L γ ^ 6) *
        ENNReal.ofReal (corrLength L γ ^ 6) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ hγ.ne')]
  simp only [nuMeasure, lintegral_smul_measure, smul_eq_mul]
  rw [h, mul_assoc]

private theorem mixed_trace {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hγ : (γ : ℝ≥0∞) < criticalIntensity L)
    (hξγ : 0 < corrLength L γ) {I D H : ℝ} (hI : 0 < I) (hD : 0 < D)
    (hQ : markedSquareIntegral L β ≤ I)
    (hF : (∫⁻ θ, ENNReal.ofReal (phi L γ θ ^ 4) ∂nuMeasure L γ) ≤
      ENNReal.ofReal (D * H ^ 4))
    (hξ : corrLength L β ^ 2 * (chiReal L γ / chiReal L β) ≤ 2 * corrLength L γ ^ 2)
    (s : Finset Site → Site → ℝ≥0∞)
    (hs : ∀ A v, s A v ≤ ENNReal.ofReal (2 * tw L γ A v)) :
    ENNReal.ofReal (corrLength L β ^ 6 / (flowG L β ^ 2 * chiReal L β ^ 2 * zetaReal L β)) *
        volumeBiased L β (finLift fun A => (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v ^ 2) ≤
      ENNReal.ofReal (4 * Real.sqrt (8 * I * D) * H ^ 2 * (flowG L β)⁻¹ ^ 2 *
        Real.sqrt (chiReal L γ / chiReal L β)) := by
  let u := chiReal L γ / chiReal L β
  let w := 4 * (flowG L β)⁻¹ ^ 2 * u ^ 2
  let sc := corrLength L β ^ 6 / corrLength L γ ^ 6
  let q (θ : Torus) := ENNReal.ofReal (markedKernelHat L β θ).re
  let f (θ : Torus) := ENNReal.ofReal (phi L γ θ ^ 2)
  have hu : 0 < u := div_pos (chiReal_pos' hγ) (chiReal_pos' hβ)
  have hx := chiReal_pos' hβ
  have hz := zetaReal_pos' hβ
  have hg := (Auxiliary745.chi_deriv hL β.coe_nonneg (by simpa using hβ)).1
  have hsc : 0 ≤ sc := by dsimp [sc]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have htrace :
      ENNReal.ofReal (corrLength L β ^ 6 / (flowG L β ^ 2 * chiReal L β ^ 2 * zetaReal L β)) *
          volumeBiased L β (finLift fun A => (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v ^ 2) ≤
        ENNReal.ofReal w * ∫⁻ θ, q θ * f θ ∂nuMeasure L β := by
    refine (mul_le_mul_right (mean_source_square hL hβ hγ s hs) _).trans_eq ?_
    simp only [nuMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, q, f]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    dsimp [w, u]
    field_simp
  have hqc : Continuous (fun θ : Torus => (markedKernelHat L β θ).re) :=
    Complex.continuous_re.comp (continuous_hat _
      (summable_norm_ofReal (Auxiliary75.marked_mass hβ).1
        (fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  have hq : (∫⁻ θ, q θ ^ 2 ∂nuMeasure L β) ≤ ENNReal.ofReal I := by
    have hle (θ : Torus) : q θ ^ 2 ≤ ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) := by
      by_cases hp : 0 ≤ (markedKernelHat L β θ).re
      · dsimp only [q]
        rw [ENNReal.ofReal_pow hp]
      · simp [q, ENNReal.ofReal_of_nonpos (le_of_not_ge hp)]
    refine (lintegral_mono hle).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (Auxiliary75.marked_fourier hβ 0).2
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hQ
  have hf : (∫⁻ θ, f θ ^ 2 ∂nuMeasure L β) ≤ ENNReal.ofReal (sc * (D * H ^ 4)) := by
    simp only [f, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
    change (∫⁻ θ, ENNReal.ofReal (phi L γ θ ^ 4) ∂nuMeasure L β) ≤ _
    rw [scale_lintegral hξγ, ENNReal.ofReal_mul hsc]
    exact mul_le_mul_right hF _
  have key := (cs_two (nuMeasure L β) hqc.measurable.ennreal_ofReal.aemeasurable
    ((continuous_phi hγ).pow 2).measurable.ennreal_ofReal.aemeasurable).trans (mul_le_mul' hq hf)
  refine htrace.trans ?_
  apply (ENNReal.rpow_le_rpow_iff (show 0 < (2 : ℝ) by norm_num)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  rw [mul_pow]
  refine (mul_le_mul_right key _).trans ?_
  rw [← ENNReal.ofReal_pow hw, ← ENNReal.ofReal_mul hI.le,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hscale : u ^ 3 * sc ≤ 8 := by
    have hc := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hu.le) hξ 3
    dsimp [sc]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hξγ _)]
    calc
      u ^ 3 * corrLength L β ^ 6 = (corrLength L β ^ 2 * u) ^ 3 := by ring
      _ ≤ (2 * corrLength L γ ^ 2) ^ 3 := hc
      _ = _ := by ring
  calc
    _ = (16 * I * D * H ^ 4 * (flowG L β)⁻¹ ^ 4 * u) * (u ^ 3 * sc) := by
      dsimp [w]
      ring
    _ ≤ (16 * I * D * H ^ 4 * (flowG L β)⁻¹ ^ 4 * u) * 8 :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu.le,
        Real.sq_sqrt (by positivity : 0 ≤ 8 * I * D)]
      ring

private theorem small_coupling (Cw : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L → c⁻¹ * entryJ L ≤ Real.exp (-1) ∧
      ∀ d : ℝ, 0 < d → d ≤ c⁻¹ * entryJ L → Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
  have hlim : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  obtain ⟨η, hη, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := Auxiliary269.exists_entryJ_small hc
    (lt_min (Real.exp_pos (-1)) hη)
  refine ⟨N, fun L hL hL₁ => ?_⟩
  have h := hN L hL hL₁
  exact ⟨h.trans (min_le_left _ _), fun d hd hdj =>
    hsmall ⟨hd, hdj.trans (h.trans (min_le_right _ _))⟩⟩

/-- The source integral depends only on the inverse susceptibility on the history interval. -/
private theorem block_congr {L : ℕ} {B B' : ℝ → ℝ≥0} {x₀ x l z : ℝ}
    (hB : Set.EqOn B B' (Set.Icc x₀ x)) (hl : x₀ ≤ l) (hlz : l ≤ z) (hz : z ≤ x)
    (U : Finset Site) (i v : Site) :
    let source := fun (F : ℝ → ℝ≥0) =>
      let τ := fun y => (twoPointOff L (F y) U i v).toReal
      let σ := fun y => sigmaOff L (F y) U i v
      let H := fun y => Real.log (1 / flowLambda L (F y))
      let a := fun y => if τ y = 0 then 0 else min ((H y ^ 2)⁻¹) (y * σ y / τ y)
      let b := fun y => σ y - a y * τ y / y
      ∫ y in l..z, Real.exp (∫ w in y..x, a w / w) * b y
    source B = source B' := by
  dsimp only
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hlz] at hy
  have hyl := hl.trans hy.1
  have hyx := hy.2.trans hz
  dsimp only
  congr 1
  · congr 1
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le hyx] at hw
    simp only [hB ⟨hyl.trans hw.1, hw.2⟩]
  · simp only [hB ⟨hyl, hyx⟩]

end Auxiliary357

set_option linter.unusedVariables false in
/-- The trace is a nonnegative expectation for the same source block, with a possibly shortened end
block. The entry piece is treated separately; the bound here is for `t_z`. (H1) and (H2) supply the
early energy and Fourier inputs.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem dyadic_attachment_row_crude_trace_of_inputs
    (h_dyadic_deleted_source_block_bounds :
      ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
        (∀ z ∈ Set.Icc x₀ x,
          ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
            eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
              ENNReal.ofReal (C * (H x) ^ 4 * z) ∧
            ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
            let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
            let block := ∫ y in l..z, E U u v y * b U u v y
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
            IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
            0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
            2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
    (h_stopped_marked_energy_and_late_fourier :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ Cᵢ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      markedSquareIntegral L β ≤ Cᵢ ∧
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (h_stopped_late_fourier_bounds :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let x₀ := flowLambda L β ^ (48 : ℝ) * x
      ∀ B : ℝ → ℝ≥0, B x = β → ContinuousOn B (Set.Icc x₀ x) →
      (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
        entryS0 L / 2 ≤ flowTime L (B y)) →
      let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
      ∀ z ∈ Set.Icc x₀ x, ∀ l ∈ Set.Icc (max x₀ (z / 2)) z,
      let u := z / x
      let s := fun (A : Finset (Fin 6 → ℤ)) (v : (Fin 6 → ℤ)) =>
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
          ENNReal.ofReal (∫ y in l..z, E A i v y * b A i v y)
      let t := ENNReal.ofReal (corrLength L β ^ 6 / (flowG L β ^ 2 * x ^ 2 * zetaReal L β)) *
        volumeBiased L β (finLift fun A =>
          (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v ^ 2)
      t ≤ ENNReal.ofReal (C * H x ^ 2 * (flowG L β)⁻¹ ^ 2 * Real.sqrt u) := by
  have scalar := stopped_scalar_ratios_of_inputs
    (fun _ hL _ hβ₀ hβ => lambda_flow hL hβ₀ hβ)
  obtain ⟨Cw, _, Nw, hwindow⟩ := stopped_history_comparisons_of_inputs
    stopped_reciprocal_coupling scalar 48 (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Nm, hmono⟩ := scalar δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Nd, hsmall⟩ := Auxiliary357.small_coupling Cw hc₀
  obtain ⟨τs, hτs, hsource⟩ := h_dyadic_deleted_source_block_bounds
    48 (by norm_num) 1 zero_lt_one Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τi, hτi, henergy⟩ := h_stopped_marked_energy_and_late_fourier
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τf, hτf, hfourier⟩ := h_stopped_late_fourier_bounds
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τs (min τi τf), lt_min hτs (lt_min hτi hτf), ?_⟩
  intro τe hτe hτem Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, Ns, hsource⟩ := hsource τe hτe (hτem.trans (min_le_left _ _))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨I, hI, _, _, henergy⟩ := henergy τe hτe
    (hτem.trans ((min_le_right _ _).trans (min_le_left _ _)))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, Ni, henergy⟩ := henergy 4 (by norm_num)
  obtain ⟨_, _, hfourier⟩ := hfourier τe hτe
    (hτem.trans ((min_le_right _ _).trans (min_le_right _ _)))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cp, hCp, Nf, hfourier⟩ := hfourier 4 (by norm_num)
  let D := max (2 * Cp) (max 1 CopAbs)
  have hD : 0 < D := zero_lt_one.trans_le
    ((le_max_left _ CopAbs).trans (le_max_right (2 * Cp) _))
  let N := max (max (max 1 Ns) (max Ni Nf)) (max Nw (max Nm Nd))
  refine ⟨4 * Real.sqrt (8 * I * D), by positivity, N, ?_⟩
  intro L hL T hstand β hβ hstart hstop x x₀ B hBx _hcont hB τ σ H a b E z hz l hl u s t
  dsimp only [N] at hL
  have hL₁ : 1 ≤ L := by omega
  have hhist := hstand.1
  have hx : 0 < x := Auxiliary214.chiReal_pos' hβ
  obtain ⟨hβhalf, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hhist hβ hstart hstop
  have hβreal : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβpos : 0 < (β : ℝ) := by linarith
  let d := flowLambda L β
  have hd : 0 < d := flowLambda_pos hL₁ hβpos hβreal
  obtain ⟨hentrySmall, herror⟩ := hsmall L (by omega) hL₁
  have hdexp := hdj.trans hentrySmall
  have hdε := herror d hd hdj
  have hHx : H x = Real.log (1 / d) := by simp only [H, hBx, d]
  have hH : 1 ≤ H x := by
    have h := Real.log_le_log hd hdexp
    rw [Real.log_exp] at h
    rw [hHx, one_div, Real.log_inv]
    linarith
  let γ := B z
  obtain ⟨hγβ, hχγ, hγlo⟩ := hB z hz
  have hγ : (γ : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hγβ).trans_lt hβ
  have hzpos : 0 < z := hχγ ▸ Auxiliary214.chiReal_pos' hγ
  have hγstop : flowTime L γ ≤ T := (Auxiliary269.time_mono hγβ (susceptibility_lt_top hβ).ne).trans hstop
  have htγ : flowTime L γ = Real.log z := congrArg Real.log hχγ
  have hgap : flowTime L β - flowTime L γ ≤ 48 * Real.log (1 / d) := by
    have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hd 48) hx) hz.1
    change Real.log (d ^ (48 : ℝ) * x) ≤ Real.log z at h
    rw [Real.log_mul (Real.rpow_pos_of_pos hd 48).ne' hx.ne', Real.log_rpow hd] at h
    rw [htγ, one_div, Real.log_inv]
    change Real.log x - Real.log z ≤ _
    linarith
  obtain ⟨_, _, hxi, _⟩ := hwindow L (by omega) T hhist β hβ hstart hstop γ hγβ hgap
  have hexp : Real.exp (-(flowTime L β - flowTime L γ)) = z / x := by
    rw [neg_sub, Real.exp_sub, htγ, Real.exp_log hzpos]
    change z / Real.exp (Real.log x) = _
    rw [Real.exp_log hx]
  have hξβ : 0 < corrLength L β :=
    Real.sqrt_pos.2 ((div_pos_iff_of_pos_right hx).mp (flowS_pos hL₁ hβpos hβreal))
  have hu : 0 < u := div_pos hzpos hx
  have hξ : corrLength L β ^ 2 * u ≤ 2 * corrLength L γ ^ 2 := by
    rw [hexp, ← corrLength_sq, ← corrLength_sq] at hxi
    have hp := (abs_le.mp (hxi.trans hdε)).1
    have hh : (1 / 2 : ℝ) ≤ corrLength L γ ^ 2 / (corrLength L β ^ 2 * u) := by linarith
    linarith only [(le_div_iff₀ (mul_pos (sq_pos_of_pos hξβ) hu)).mp hh]
  have hξγ : 0 < corrLength L γ := by
    have h := (mul_pos (sq_pos_of_pos hξβ) hu).trans_le hξ
    exact lt_of_le_of_ne (corrLength_nonneg L γ) (fun he => by rw [← he] at h; norm_num at h)
  have hQ := (henergy L (by omega) T hstand β hβ hstart hstop).1
  have hH4 : 1 ≤ H x ^ 4 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) hH 4
  have hF : (∫⁻ θ, ENNReal.ofReal (phi L γ θ ^ 4) ∂nuMeasure L γ) ≤
      ENNReal.ofReal (D * H x ^ 4) := by
    by_cases hγstart : entryS0 L ≤ flowTime L γ
    · have hdγ := (hmono L (by omega) T hhist β hβ hstart hstop).2.2 γ hγβ hγstart |>.2.2.2
      have hlog := Real.log_le_log (one_div_pos.mpr (hd.trans_le hdγ))
        (one_div_le_one_div_of_le hd hdγ)
      have hlog0 : 0 ≤ Real.log (1 / flowLambda L γ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ (hd.trans_le hdγ), one_mul]
        exact (Auxiliary269.lambda_le_of_stopped hL₁ hhist hγ hγstart hγstop).2.trans
          (hentrySmall.trans (by simp))
      have hlog' : Real.log (1 / flowLambda L γ) ≤ H x := hlog.trans_eq hHx.symm
      have hpow (θ : UnitAddTorus (Fin 6)) : phi L γ θ ^ (4 : ℝ) = phi L γ θ ^ (4 : ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (phi L γ θ) 4
      obtain ⟨_, hInt, hCpγ⟩ := hfourier L (by omega) T hstand γ hγ hγstart hγstop
      simp_rw [hpow] at hInt hCpγ
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Cp * (1 + Real.log (1 / flowLambda L γ) ^ 4) := hCpγ
        _ ≤ Cp * (H x ^ 4 + H x ^ 4) :=
          mul_le_mul_of_nonneg_left (add_le_add hH4 (pow_le_pow_left₀ hlog0 hlog' _)) hCp.le
        _ = 2 * Cp * H x ^ 4 := by ring
        _ ≤ D * H x ^ 4 := mul_le_mul_of_nonneg_right
          (le_max_left _ _) (by positivity)
    · have hF₀ := (hstand.2.2.2.2.1 γ hγ (by linarith only [hγlo, Auxiliary269.one_le_entryS0 hL₁])
        (le_of_not_ge hγstart)).2.2.2.2.2.2.2
      refine hF₀.trans (ENNReal.ofReal_le_ofReal ?_)
      have hCD : CopAbs ≤ D := (le_max_right 1 _).trans (le_max_right _ _)
      exact hCD.trans (le_mul_of_one_le_right hD.le hH4)
  obtain ⟨B', _, _, hB', _, _, _, hblocks⟩ :=
    hsource L (by omega) T hstand β hβ hstart hstop
  have hagree (y : ℝ) (hy : y ∈ Set.Icc x₀ x) : B y = B' y := by
    have hb' : (B' y : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr (hB' y hy).1).trans_lt hβ
    have hb : (B y : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr (hB y hy).1).trans_lt hβ
    exact NNReal.coe_injective ((Auxiliary745.chi_strictMonoOn hL₁).1.injOn
      (Auxiliary745.coe_mem hL₁ hb) (Auxiliary745.coe_mem hL₁ hb') ((hB y hy).2.1.trans (hB' y hy).2.1.symm))
  obtain ⟨_, _, _, hblocks⟩ := hblocks z hz
  have hs (A : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :
      s A v ≤ ENNReal.ofReal (2 * Auxiliary214.tw L γ A v) := by
    refine Auxiliary357.restore_source (γ := γ) A v
      (P := fun i => ∫ y in l..z, E A i v y * b A i v y) ?_
    intro i
    have hEq := Auxiliary357.block_congr (L := L) hagree
      ((le_max_left _ _).trans hl.1) hl.2 hz.2 A i v
    have hh := hblocks l hl A i v
    have hb' := hh.2.2.2.1.trans hh.2.2.2.2.1
    refine (le_of_eq hEq).trans (hb'.trans_eq ?_)
    change 2 * (twoPointOff L (B' z) A i v).toReal = 2 * (twoPointOff L (B z) A i v).toReal
    rw [hagree z hz]
  have hχγ' : chiReal L γ = z := hχγ
  have hξ' : corrLength L β ^ 2 * (chiReal L γ / chiReal L β) ≤ 2 * corrLength L γ ^ 2 := by
    rw [hχγ']
    exact hξ
  simpa only [t, u, x, hχγ'] using Auxiliary357.mixed_trace hL₁ hβ hγ hξγ hI hD hQ hF hξ' s hs

end Z6
