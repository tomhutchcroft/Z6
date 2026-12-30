module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Defs.Sec6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Proofs.TripleContactPairMoments
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
public import Z6.Evolution.AlternatingClusterKernelAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import Z6.Assembly.PhiBounds
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.LeadingMarkedTraceWordAux

/-! # Coefficient data at a free small parameter -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2707

open Auxiliary2984.TwoFrequencyMarkedCycleProfile
open Auxiliary2974.WideBallTraceWordExpansion (wt real_prob cm cm_le good_shift)
open Auxiliary2986.LeadingMarkedTraceWord (Bounded Close Size vec vec_bdd TestSeries yp y1)
open Auxiliary1208 (Freq Shape prob)
variable {L : ℕ} {β : ℝ≥0} {D d : ℝ}
noncomputable section

private abbrev littleD (d : ℝ) := d ^ (0.000002:ℝ)
private abbrev omegaD (d : ℝ) := d ^ (-0.000001:ℝ)
private abbrev coreD (L : ℕ) (β : ℝ≥0) (d : ℝ) (θ : Freq) :=
  torusFreqNorm θ * corrLength L β ≤ omegaD d
private abbrev cutD (d : ℝ) : ℝ≥0∞ := ENNReal.ofReal (d ^ (1/100:ℝ))
private abbrev radD (d : ℝ) := d ^ (-1/28800:ℝ)
private abbrev QD (L : ℕ) (β : ℝ≥0) (d : ℝ) (v : Shape → ℂ) (x : Shape) :=
  if boundaryOverlapWeight L β x.val ≤ cutD d then v x else 0
private abbrev qvecD (L : ℕ) (β : ℝ≥0) (d : ℝ) (θ : Freq) := QD L β d (vec L β θ)

private structure CoeffDataD (L : ℕ) (β : ℝ≥0) (d D : ℝ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hb₀ : 0 < β
  hlam : 0 < flowLambda L β
  hd : 0 < d
  hd1 : d ≤ 1
  hD : 4 ≤ D
  series : TestSeries L β
  hop : F22.operatorProfileError L β 0 ≤ 1
  mom : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^2) ≤ ENNReal.ofReal D
  bad : (∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ cutD d then 0 else prob L β A) ≤
    ENNReal.ofReal (D * d ^ (59/100:ℝ))
  rate : ∀ θ, coreD L β d θ →
    |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| +
      |F22.scalarAttachmentRatio L β θ - 1| ≤ D * littleD d
  vert : ∀ p k, coreD L β d p → coreD L β d k → coreD L β d (p+k) →
    ‖fullVertex L β p k - (vertex L β p k : ℂ)‖ ≤ D * littleD d

private theorem QD_data (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    let u := vec L β θ
    let q := QD L β d u
    Bounded q ∧ Auxiliary2974.WideBallTraceWordExpansion.ShapeCovariant θ q ∧ Size L β u 1 ∧ Size L β q 1 ∧ Size L β (u-q) 1 := by
  intro u q
  have h : Auxiliary2974.WideBallTraceWordExpansion.squareSize (wt L β) u ≤ 1 := by
    simp only [Auxiliary2974.WideBallTraceWordExpansion.squareSize,u,vec,real_prob hb,
      ← Auxiliary1208.sq_sum hb]
    exact Auxiliary1208.mark_fin hb θ
  simp only [Size,ENNReal.ofReal_one,one_pow]
  refine ⟨?_,?_,h,le_trans ?_ h,le_trans ?_ h⟩
  · obtain ⟨N,hN,hn⟩ := vec_bdd L β θ
    exact ⟨N,hN,fun A => by unfold q QD; split_ifs; exact hn A; simpa⟩
  · intro A z
    simp only [q,QD,good_shift,u,Auxiliary2986.LeadingMarkedTraceWord.vec_cov L β θ A z]
    split_ifs <;> simp
  · refine tsum_le_tsum fun A => ?_
    simp only [q,QD]
    split_ifs <;> simp
  · refine tsum_le_tsum fun A => ?_
    simp only [q,QD,Pi.sub_apply]
    split_ifs <;> simp

private theorem CoeffDataD.pos (h : CoeffDataD L β d D) : 0 < D := by linarith [h.hD]
private theorem CoeffDataD.el (h : CoeffDataD L β d D) : littleD d ≤ 1 :=
  Real.rpow_le_one h.hd.le h.hd1 (by norm_num)
private theorem CoeffDataD.ep (h : CoeffDataD L β d D) : 0 < littleD d := Real.rpow_pos_of_pos h.hd _
private theorem CoeffDataD.ap (h : CoeffDataD L β d D) : 4 ≤ allowed D := by
  unfold allowed; nlinarith [h.hD]
private theorem CoeffDataD.phi_pos (h : CoeffDataD L β d D) (θ : Freq) : 0 < phi L β θ :=
  (phi_bounds h.hL h.hb θ).2.2.1.trans_le (phi_bounds h.hL h.hb θ).2.2.2

private theorem CoeffDataD.norm_sq (h : CoeffDataD L β d D) {θ : Freq} (hθ : coreD L β d θ) (A : Shape) :
    ‖vec L β θ A‖ ^ 2 ≤ (D+2) * omegaD d ^ 2 := by
  have hp := h.phi_pos θ
  rw [vec,normalizedMark,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt hp.le]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ (A.1 : Set Site)) 2
  rw [one_pow] at h₁
  apply (div_le_div_of_nonneg_right h₁ hp.le).trans
  rw [one_div]
  have ht := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (h.rate θ hθ))
  have hw : 1 ≤ omegaD d := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.hd h.hd1 (by norm_num)
  have hq := pow_le_pow_left₀ zero_le_one hw 2
  have hn : 0 ≤ torusFreqNorm θ * corrLength L β := by
    unfold torusFreqNorm corrLength; positivity
  have hh := pow_le_pow_left₀ hn (show _ ≤ omegaD d from hθ) 2
  nlinarith [mul_le_mul_of_nonneg_left h.el h.pos.le,mul_le_mul_of_nonneg_left hq h.pos.le]

private theorem CoeffDataD.vec_prod (h : CoeffDataD L β d D) {θ η : Freq}
    (hθ : coreD L β d θ) (hη : coreD L β d η) (A : Shape) :
    ‖vec L β θ A‖ * ‖vec L β η A‖ ≤ (D+2)*omegaD d ^ 2 := by
  nlinarith [h.norm_sq hθ A,h.norm_sq hη A,sq_nonneg (‖vec L β θ A‖ - ‖vec L β η A‖)]

private theorem CoeffDataD.mask_size (h : CoeffDataD L β d D) {θ : Freq} (hθ : coreD L β d θ) :
    Size L β (vec L β θ - qvecD L β d θ) ((D+2)*littleD d) := by
  have hd := h.hd
  have hp := h.pos
  let U := (D+2)*omegaD d ^ 2
  have hU : 0 ≤ U := by unfold U; positivity
  unfold Size Auxiliary2974.WideBallTraceWordExpansion.squareSize
  refine le_trans (b := ENNReal.ofReal U * ∑' A : Shape,
    if boundaryOverlapWeight L β A.val ≤ cutD d then 0 else prob L β A) ?_ ?_
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    simp only [qvecD,QD,Pi.sub_apply,real_prob h.hb]
    split_ifs
    · simp
    rw [sub_zero,mul_comm (ENNReal.ofReal U),← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h.norm_sq hθ A)) _
  refine (mul_le_mul_right h.bad _).trans ?_
  rw [← ENNReal.ofReal_mul hU, ← ENNReal.ofReal_pow (by have := h.ep; positivity : 0 ≤ (D+2)*littleD d)]
  apply ENNReal.ofReal_le_ofReal
  unfold U omegaD littleD
  rw [mul_pow,← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le,
    mul_mul_mul_comm, ← Real.rpow_add hd]
  exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num))
    (by positivity) (sq_nonneg _)

private theorem CoeffDataD.close (h : CoeffDataD L β d D) {x y : ℂ} {A : ℝ} (hy : ‖y‖ ≤ 1)
    (hA : A+1 ≤ allowed D) (hd : ‖x-y‖ ≤ A*littleD d) : Close x y (allowed D) (littleD d) := by
  have hc : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hd) h.ep
  have hx := (norm_sub_le_norm_sub_add_norm_sub x y 0)
  rw [sub_zero,sub_zero] at hx
  exact ⟨hx.trans ((add_le_add (hd.trans (mul_le_of_le_one_right hc h.el)) hy).trans hA),
    hy.trans (by linarith),hd.trans (mul_le_mul_of_nonneg_right (by linarith) h.ep.le)⟩

private theorem CoeffDataD.ray (h : CoeffDataD L β d D) {θ : Freq} (hθ : coreD L β d θ) :
    Close (markRayleigh L β θ) (F22.psiAtFrequency L β θ : ℂ) (allowed D) (littleD d) := by
  have hφ := h.phi_pos θ
  have hφ1 := (phi_bounds h.hL h.hb θ).2.1
  have hy := yp L β θ
  have h₁ := y1 L β θ
  refine h.close (A:=D) (by rw [Complex.norm_real,Real.norm_of_nonneg hy.le]; exact h₁)
    (by unfold allowed; nlinarith [h.hD]) ?_
  have hid : markRayleigh L β θ = ((F22.scalarAttachmentRatio L β θ * phi L β θ : ℝ) : ℂ) := by
    rw [F22.scalarAttachmentRatio,Complex.ofReal_mul,Complex.ofReal_div,(Auxiliary140.sigma_pairing h.hL h.hb θ).2,Complex.ofReal_pow]
    change _ / (phi L β θ : ℂ) = _
    field_simp
    rfl
  have hdiff : |phi L β θ - F22.psiAtFrequency L β θ| ≤
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2/12| := by
    rw [abs_sub_comm]
    have hx : F22.psiAtFrequency L β θ - phi L β θ =
        ((phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2/12) * (phi L β θ * F22.psiAtFrequency L β θ) := by
      rw [F22.psiAtFrequency,Auxiliary460.psi_eq]
      field_simp
      ring
    rw [hx,abs_mul,abs_of_pos (mul_pos hφ hy)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left hy.le hφ1).trans h₁)
  rw [hid,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show F22.scalarAttachmentRatio L β θ * phi L β θ - F22.psiAtFrequency L β θ =
      (phi L β θ-F22.psiAtFrequency L β θ) + (F22.scalarAttachmentRatio L β θ-1)*phi L β θ by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos hφ]
  exact (add_le_add hdiff (mul_le_of_le_one_right (abs_nonneg _) hφ1)).trans
    (h.rate θ hθ)

private abbrev clipXD (L : ℕ) (β : ℝ≥0) (d : ℝ) (k : Freq) (A : Shape) :=
  cm L β (radD d) 1 A.val * fourierMark k A.val

private theorem clipXD_le (hd : 0 < d) (k : Freq) (A : Shape) :
    ‖clipXD L β d k A‖ ≤ radD d := by
  unfold clipXD
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le ..)).trans
    ((cm_le (Real.rpow_nonneg hd.le _) _ A).trans_eq (pow_one _))

private theorem CoeffDataD.mask_diag (h : CoeffDataD L β d D) {θ η : Freq}
    (hθ : coreD L β d θ) (hη : coreD L β d η)
    {M : Shape → ℂ} (hm : ∀ A, ‖M A‖ ≤ radD d) :
    ‖diagPair L β (qvecD L β d θ) M (qvecD L β d η) - diagPair L β (vec L β θ) M (vec L β η)‖ ≤
      (D+2)*D * littleD d := by
  have hd := h.hd
  have hD := h.pos
  have hr : 0 ≤ radD d := Real.rpow_nonneg hd.le _
  have hM : Bounded M := ⟨_,hr,hm⟩
  have hs := diagPair_sum h.hb (QD_data (d:=d) h.hb θ).1 hM (QD_data (d:=d) h.hb η).1
  have ht := diagPair_sum h.hb (vec_bdd L β θ) hM (vec_bdd L β η)
  unfold diagPair
  rw [← hs.tsum_sub ht]
  let U := ((D+2)*omegaD d ^ 2)*radD d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by have := h.ep; positivity : 0 ≤ (D+2)*D * littleD d),ofReal_norm]
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans (b := ENNReal.ofReal U *
    ∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ cutD d then 0 else prob L β A) ?_ ?_)
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    simp only [QD]
    split_ifs
    · simp
    simp only [map_zero,mul_zero,zero_mul,zero_sub,← ofReal_norm,norm_neg,norm_mul,
      Complex.norm_conj,Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ wt L β A from ENNReal.toReal_nonneg)]
    rw [← real_prob h.hb,← ENNReal.ofReal_mul hU]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul
      (h.vec_prod hθ hη A) (hm A) (norm_nonneg _) (by positivity)) (by exact ENNReal.toReal_nonneg))
    unfold wt; ring
  refine (mul_le_mul_right h.bad _).trans ?_
  rw [← ENNReal.ofReal_mul hU]
  apply ENNReal.ofReal_le_ofReal
  unfold U omegaD radD littleD
  rw [← Real.rpow_mul_natCast hd.le, mul_assoc (D+2),mul_mul_mul_comm,← Real.rpow_add hd,← Real.rpow_add hd]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num)) (by positivity)

private theorem CoeffDataD.full_sq (h : CoeffDataD L β d D) {p : Freq}
    (hp : coreD L β d p) (k : Freq) :
    Auxiliary1208.sq L β (fun A => (normalizedVolume L β A : ℂ) * fourierMark k A * normalizedMark L β p A) < ⊤ := by
  let U := (D+2)*omegaD d ^ 2
  have hD := h.pos
  have hU : 0 ≤ U := by unfold U; positivity
  have hm := h.mom
  rw [Auxiliary1208.volume_sum h.hb] at hm
  rw [Auxiliary1208.sq_sum h.hb]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (hm.trans_lt ENNReal.ofReal_lt_top)
    (ENNReal.ofReal_lt_top (r:=U)))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => ?_
  rw [mul_assoc (prob L β A)]
  apply mul_le_mul_right
  have hZ := Auxiliary214.normalizedVolume_nonneg h.hb A.val
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_pow hZ,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul,norm_mul,Complex.norm_real, Real.norm_of_nonneg hZ,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right hZ (Auxiliary265.norm_fourierMark_le ..)) _) (h.norm_sq hp A) (sq_nonneg _) (sq_nonneg _)

private theorem CoeffDataD.clip_diag (h : CoeffDataD L β d D) {p k : Freq}
    (hp : coreD L β d p) (hq : coreD L β d (p+k)) :
    ‖diagPair L β (vec L β (p+k)) (clipXD L β d k) (vec L β p) - fullVertex L β p k‖ ≤
      (D+2)*D * littleD d := by
  have hd := h.hd
  have hD := h.pos
  let U := (D+2)*omegaD d ^ 2
  have hU : 0 ≤ U := by unfold U; positivity
  have hr : 0 < radD d := Real.rpow_pos_of_pos hd _
  let F (A : Shape) := (wt L β A : ℂ) * conj (vec L β (p+k) A) * clipXD L β d k A * vec L β p A
  let G (A : Shape) := (wt L β A : ℂ) * (conj (vec L β (p+k) A) *
    ((normalizedVolume L β A.val : ℂ) * fourierMark k A.val * vec L β p A))
  have hs : Summable F := diagPair_sum h.hb (vec_bdd ..) ⟨_,hr.le,clipXD_le (L:=L) (β:=β) hd k⟩ (vec_bdd ..)
  have hsum : (∑' A, ‖F A-G A‖ₑ) ≤ ENNReal.ofReal (U * (radD d)⁻¹) * ENNReal.ofReal D := by
    have hm := h.mom
    rw [Auxiliary1208.volume_sum h.hb] at hm
    refine le_trans ?_ (mul_le_mul_right hm _)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    have hZ := Auxiliary214.normalizedVolume_nonneg h.hb A.val
    by_cases hz : normalizedVolume L β A.val ≤ radD d
    · have he : F A = G A := by simp [F,G,clipXD,cm,hz,mul_assoc]
      simp [he]
    have he : F A = 0 := by simp [F,clipXD,cm,hz]
    rw [he,zero_sub,← ofReal_norm,norm_neg,← real_prob h.hb,← ENNReal.ofReal_pow hZ,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [G,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hZ,
      Real.norm_of_nonneg (show 0 ≤ wt L β A from ENNReal.toReal_nonneg)]
    have hz' : normalizedVolume L β A.val ≤ (radD d)⁻¹ * normalizedVolume L β A.val ^ 2 := by
      rw [← div_eq_inv_mul,le_div_iff₀ hr,pow_two]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hz) hZ
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (mul_le_mul (h.vec_prod hq hp A)
      ((mul_le_of_le_one_right hZ (Auxiliary265.norm_fourierMark_le k A.val)).trans hz')
      (by positivity) (by positivity)) (show 0 ≤ wt L β A from ENNReal.toReal_nonneg)).trans_eq ?_)
    · ring
    · unfold U wt; ring
  have hsub : Summable (fun A => F A - G A) := Summable.of_eNorm
    (ne_top_of_le_ne_top (by finiteness) hsum)
  have hg : Summable G := (hs.sub hsub).congr fun A => sub_sub_cancel .. 
  unfold fullVertex
  rw [Auxiliary1208.inner_sum h.hb ((Auxiliary1208.mark_fin h.hb _).trans_lt ENNReal.one_lt_top) (h.full_sq hp k)]
  change ‖(∑' A, F A) - ∑' A, G A‖ ≤ _
  rw [← hs.tsum_sub hg, ← ENNReal.ofReal_le_ofReal_iff
    (by have := h.ep; positivity : 0 ≤ (D+2)*D * littleD d),ofReal_norm]
  refine (eNorm_tsum_le_tsum_eNorm.trans hsum).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold U omegaD radD littleD
  rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_neg hd.le,mul_assoc (D+2),← Real.rpow_add hd,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num)) (by positivity)

private theorem CoeffDataD.capped (h : CoeffDataD L β d D) {p k : Freq}
    (hp : coreD L β d p) (hk : coreD L β d k) (hq : coreD L β d (p+k)) :
    Close (diagPair L β (vec L β (p+k)) (clipXD L β d k) (vec L β p))
      (vertex L β p k : ℂ) (allowed D) (littleD d) := by
  refine h.close (A:=(D+2)*D+D) (vertex_norm ..) (by unfold allowed; nlinarith [h.hD]) ?_
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fullVertex L β p k) _).trans
    (add_le_add (h.clip_diag hp hq) (h.vert p k hp hk hq))

private theorem CoeffDataD.marked (h : CoeffDataD L β d D) {p k : Freq}
    (hp : coreD L β d p) (hk : coreD L β d k) (hq : coreD L β d (p+k)) :
    Close (diagPair L β (qvecD L β d (p+k)) (clipXD L β d k) (qvecD L β d p))
      (vertex L β p k : ℂ) (allowed D) (littleD d) := by
  refine h.close (A:=(D+2)*D+((D+2)*D+D)) (vertex_norm ..) (by unfold allowed; nlinarith [h.hD]) ?_
  rw [add_mul,add_mul ((D+2)*D) D]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (h.mask_diag hq hp (clipXD_le (L:=L) (β:=β) h.hd k)) ((norm_sub_le_norm_sub_add_norm_sub _ (fullVertex L β p k) _).trans
      (add_le_add (h.clip_diag hp hq) (h.vert p k hp hk hq))))

private theorem CoeffDataD.reverse_marked (h : CoeffDataD L β d D) {p k : Freq}
    (hp : coreD L β d p) (hk : coreD L β d k) (hq : coreD L β d (p+k)) :
    Close (diagPair L β (qvecD L β d p) (fun A => conj (clipXD L β d k A)) (qvecD L β d (p+k)))
      (vertex L β p k : ℂ) (allowed D) (littleD d) := by
  have he : diagPair L β (qvecD L β d p) (fun A => conj (clipXD L β d k A)) (qvecD L β d (p+k)) =
      conj (diagPair L β (qvecD L β d (p+k)) (clipXD L β d k) (qvecD L β d p)) := by
    rw [diagPair,diagPair,Complex.conj_tsum]
    refine tsum_congr fun A => ?_
    simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]; ring
  rw [he]
  have hh := h.marked hp hk hq
  refine ⟨by rw [Complex.norm_conj]; exact hh.left,hh.right,?_⟩
  simpa only [map_sub,Complex.conj_ofReal] using
    (Complex.norm_conj (_ - (vertex L β p k : ℂ))).trans_le hh.diff

private theorem CoeffDataD.unit (h : CoeffDataD L β d D) {p : Freq} (hp : coreD L β d p) :
    Close (diagPair L β (qvecD L β d p) (fun _ => 1) (qvecD L β d p)) 1 (allowed D) (littleD d) := by
  have hr : 1 ≤ radD d := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.hd h.hd1 (by norm_num)
  have hh := h.mask_diag hp hp (M:=fun _ => 1) (fun _ => norm_one.le.trans hr)
  have he : diagPair L β (vec L β p) (fun _ => 1) (vec L β p) = 1 := by
    simpa only [Auxiliary2974.WideBallTraceWordExpansion.scalar,cm,true_or,ite_true,pow_zero,mul_one,vec,diagPair]
      using Auxiliary2986.LeadingMarkedTraceWord.scalar_zero h.hb (h.phi_pos p)
  rw [he] at hh
  exact h.close norm_one.le (by unfold allowed; nlinarith [h.hD]) hh

open Auxiliary2986.LeadingMarkedTraceWord (elem tester)
private theorem CoeffDataD.test (h : CoeffDataD L β d D) {p : Freq} (hp : coreD L β d p)
    (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (ha : ‖clusterInner L β (normalizedMark L β p)
      (markedBlock L β (fun η _ x y => (t (pivotalDist η x y) : ℂ)) (normalizedMark L β p)) - y‖ ≤ ε) :
    Close (elem L β p t (qvecD L β d p)) y (allowed D) (ε + littleD d) := by
  have hOp := Auxiliary2986.LeadingMarkedTraceWord.test_op h.hL h.hb₀ h.hb h.hop p t ht
  obtain ⟨bq,cq,hv,hq,_⟩ := QD_data (d:=d) h.hb p
  have hj := Auxiliary2986.LeadingMarkedTraceWord.test_change h.hb
    (Auxiliary2974.WideBallTraceWordExpansion.act_bdd h.hL h.hb p (Real.rpow_nonneg h.hlam.le _) 0 t ht)
    hOp hv hq (h.mask_size hp) (by have := h.pos; have := h.ep; positivity)
    (vec_bdd ..) bq (Auxiliary2986.LeadingMarkedTraceWord.vec_cov L β p) cq
  refine ⟨(hq.pair zero_le_one (hq.op cq bq hOp) (by norm_num)).trans (by linarith [h.ap]),
    hy.trans (by linarith [h.ap]),?_⟩
  rw [← Auxiliary2986.LeadingMarkedTraceWord.elem_eq h.hL h.hb h.series h.hlam p t ht] at ha
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (elem L β p t (vec L β p)) _).trans
    (add_le_add hj ha)).trans ?_
  rw [mul_add,add_comm _ ε,← mul_assoc]
  exact add_le_add (le_mul_of_one_le_left he (by linarith [h.ap]))
    (mul_le_mul_of_nonneg_right (by unfold allowed; nlinarith [h.hD]) h.ep.le)

end
end Auxiliary2707
end Z6
