module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.External.Russo
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux4
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux8
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.UnmarkedRunFrequencyIntegralAux
import Z6.Assembly.PhiBounds
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.LeadingMarkedTraceWordAux
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-! # Scalar estimates and comparison of the two products -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2986.LeadingMarkedTraceWord

open Auxiliary2974.WideBallTraceWordExpansion Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary1208

variable {L m : ℕ} [NeZero m] {β : ℝ≥0}

variable {D P : ℝ} {q : ℕ}
private noncomputable abbrev wide (L : ℕ) (β : ℝ≥0) := flowLambda L β ^ (-1/128:ℝ)
private noncomputable abbrev rate (L : ℕ) (β : ℝ≥0) := flowLambda L β ^ (0.00002:ℝ)
private noncomputable abbrev scalarAt (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  scalar L β θ (radius L β)

private structure Data (L : ℕ) (β : ℝ≥0) (D P : ℝ) (q : ℕ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hb₀ : 0 < β
  hξ : 0 < corrLength L β
  hd : 0 < flowLambda L β
  hd1 : flowLambda L β ≤ 1
  hD : 4 ≤ D
  hq : P + 2 ≤ (q:ℝ) / 28800
  series : TestSeries L β
  hop : F22.operatorProfileError L β 0 ≤ 1
  mom : ∀ k : ℕ, k ≤ q+2 → volumeBiased L β
    (fun A => ENNReal.ofReal (normalizedVolume L β A)^k) ≤ ENNReal.ofReal D
  comp : ∀ θ ∈ ball L β,
    F22.psiAtFrequency L β θ / D ≤ phi L β θ ∧ ‖markRayleigh L β θ‖ ≤ D * F22.psiAtFrequency L β θ
  inner : ∀ θ ∈ smallBall L β,
    |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| +
      |F22.scalarAttachmentRatio L β θ - 1| ≤ D * rate L β ∧ MomentEstimate L β θ D

private theorem yp (L : ℕ) (β : ℝ≥0) (θ : Freq) : 0 < F22.psiAtFrequency L β θ := by
  rw [F22.psiAtFrequency,Auxiliary460.psi_eq]; positivity

private theorem y1 (L : ℕ) (β : ℝ≥0) (θ : Freq) : F22.psiAtFrequency L β θ ≤ 1 := by
  rw [F22.psiAtFrequency,Auxiliary460.psi_eq]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

private theorem Data.dp (h : Data L β D P q) : 0 < D := lt_of_lt_of_le (by norm_num) h.hD
private theorem Data.phi_pos (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β) : 0 < phi L β θ :=
  (div_pos (yp ..) h.dp).trans_le (h.comp θ hθ).1
private theorem Data.ray_bound (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β) :
    ‖markRayleigh L β θ‖ ≤ D :=
  (h.comp θ hθ).2.trans (mul_le_of_le_one_right h.dp.le (y1 ..))
private theorem Data.hw (h : Data L β D P q) : 1 ≤ wide L β :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.hd h.hd1 (by norm_num)
private theorem Data.inv_bound (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β) :
    (F22.psiAtFrequency L β θ)⁻¹ ≤ 2 * wide L β ^ 2 := by
  have hr : 0 ≤ torusFreqNorm θ * corrLength L β := by
    have := h.hξ; unfold torusFreqNorm; positivity
  have h₁ := pow_le_pow_left₀ hr (show _ ≤ wide L β from hθ) 2
  have h₂ := pow_le_pow_left₀ zero_le_one h.hw 2
  rw [F22.psiAtFrequency,Auxiliary460.psi_eq,inv_inv]; linarith

private theorem Data.u_sq (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β) (A : Shape) :
    ‖vec L β θ A‖ₑ^2 ≤ ENNReal.ofReal (D * (F22.psiAtFrequency L β θ)⁻¹) := by
  have hp := h.phi_pos hθ
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [vec,normalizedMark,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt hp.le]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ (A.1 : Set Auxiliary1208.Site)) 2
  rw [one_pow] at h₁
  apply (div_le_div_of_nonneg_right h₁ hp.le).trans
  rw [one_div]
  exact (inv_anti₀ (div_pos (yp ..) h.dp) (h.comp θ hθ).1).trans_eq (by rw [inv_div,div_eq_mul_inv])

private theorem Data.excluded (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β) :
    let u := vec L β θ
    let S := ∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ cutLevel L β then 0 else
      prob L β A * ‖u A‖ₑ^2
    S = squareSize (wt L β) (u - Q L β u) ∧
    S ^ (1/2:ℝ) ≤ ENNReal.ofReal (D * wide L β) * badProb L β ^ (1/2:ℝ) := by
  intro u S
  refine ⟨tsum_congr fun A => ?_,?_⟩
  · simp only [Q,Pi.sub_apply,real_prob h.hb]; split_ifs <;> simp
  have hD := h.dp
  have hu : S ≤ ENNReal.ofReal (D * wide L β)^2 * badProb L β := by
    rw [badProb,← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    split_ifs
    · simp
    rw [mul_comm (ENNReal.ofReal _ ^ 2)]
    refine mul_le_mul_right ((h.u_sq hθ A).trans ?_) _
    rw [← ENNReal.ofReal_pow (mul_nonneg hD.le (zero_le_one.trans h.hw)),mul_pow]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (h.inv_bound hθ) hD.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.hD]) (sq_nonneg _)
  apply (ENNReal.rpow_le_rpow hu (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_natCast_mul]
  norm_num

private theorem Data.score_bound (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β)
    (k : ℕ) (hk : k ≤ q+2) :
    score L β θ (vol L β k) ≤ ENNReal.ofReal (D^2 * (F22.psiAtFrequency L β θ)⁻¹) := by
  have hv := h.mom k hk
  rw [volume_sum h.hb] at hv
  have he (A : Shape) : vol L β k A.val = ENNReal.ofReal (normalizedVolume L β A.val)^k :=
    ENNReal.ofReal_pow (Auxiliary214.normalizedVolume_nonneg h.hb _) _
  have hD := h.dp
  rw [pow_two,mul_assoc,ENNReal.ofReal_mul hD.le]
  apply le_trans _ (mul_le_mul_left hv _)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => ?_
  rw [he]
  exact mul_le_mul_right (h.u_sq hθ A) _

private theorem Data.scalar_bound (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β)
    {k : ℕ} (hk : k ≤ 2) : ‖scalarAt L β θ k‖ ≤ D^2 * (F22.psiAtFrequency L β θ)⁻¹ := by
  have hy := yp L β θ
  rw [scalarAt,cap_bracket h.hb,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (h.score_bound hθ k (by omega)))
  refine tsum_le_tsum fun A => mul_le_mul_left (mul_le_mul_right ?_ _) _
  unfold capWeight; split_ifs; exact le_rfl; exact bot_le

private theorem tail_mark (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (k q : ℕ) (A : Finset Auxiliary1208.Site) :
    vol L β k A ≤ capWeight L β (radius L β) k A +
      ENNReal.ofReal (flowLambda L β ^ ((q:ℝ)/28800)) * vol L β (k+q) A := by
  unfold capWeight
  split_ifs with hc
  · exact le_add_right le_rfl
  push Not at hc
  rw [zero_add,vol,vol,Auxiliary170.volumeMark,Auxiliary170.volumeMark,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hz := Auxiliary214.normalizedVolume_nonneg hb (A : Set Auxiliary1208.Site)
  rw [pow_add,mul_left_comm]
  apply le_mul_of_one_le_right (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg hd.le _) hc.2.le q) (by positivity))
  rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
  rw [show (q:ℝ)/28800 + -1/28800 * q = 0 by ring,Real.rpow_zero]

private theorem Data.tail (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β)
    {k : ℕ} (hk : k ≤ 2) :
    ‖scalarAt L β θ k -
      (∑' A : Shape, (wt L β A : ℂ) * conj (vec L β θ A) *
        (normalizedVolume L β A.1 : ℂ)^k * vec L β θ A)‖ ≤
      2*D^2 * flowLambda L β ^ (P+1) := by
  let u := capWeight L β (radius L β) k
  let d := flowLambda L β
  have hd : 0 < d := h.hd
  have hy := yp L β θ
  have hu (A) : u A ≤ vol L β k A := by
    unfold u capWeight; split_ifs; exact le_rfl; exact bot_le
  have hf := (score_finite h.hb θ hu).ne
  have hx : score L β θ u ≤ score L β θ (vol L β k) :=
    tsum_le_tsum fun A => mul_le_mul_left (mul_le_mul_right (hu _) _) _
  have he : score L β θ (vol L β k) ≤ score L β θ u + ENNReal.ofReal (2*D^2*d^(P+1)) := by
    let a := d ^ ((q:ℝ)/28800)
    have ha : 0 ≤ a := Real.rpow_nonneg hd.le _
    have hr : score L β θ (vol L β k) ≤ score L β θ u +
        ENNReal.ofReal a * score L β θ (vol L β (k+q)) := by
      unfold score
      rw [← ENNReal.tsum_mul_left,← tsum_add]
      refine tsum_le_tsum fun A => ?_
      apply le_trans (mul_le_mul_left (mul_le_mul_right (tail_mark h.hb h.hd k q A.val) _) _)
      rw [mul_add,add_mul]
      apply add_le_add le_rfl
      exact le_of_eq (by unfold a d; ac_rfl)
    apply hr.trans
    apply add_le_add le_rfl
    apply (mul_le_mul_right (h.score_bound hθ (k+q) (by omega)) _).trans
    rw [← ENNReal.ofReal_mul ha]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ a * (D^2 * (2 * wide L β ^ 2)) := by gcongr; exact h.inv_bound hθ
      _ = 2*D^2 * (a * wide L β ^ 2) := by ring
      _ ≤ _ := by
        unfold a wide
        rw [← Real.rpow_mul_natCast h.hd.le,← Real.rpow_add h.hd]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge h.hd h.hd1 (by push_cast;linarith [h.hq])) (by positivity)
  have hu' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.ofReal_ne_top⟩) he
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hu'
  have hl := ENNReal.toReal_mono (score_finite h.hb θ (k:=k) (f:=vol L β k) (fun _ => le_rfl)).ne hx
  simp only [scalarAt,vec,cap_bracket h.hb,vol_bracket h.hb,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm]
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact sub_le_iff_le_add'.mpr hu'

private noncomputable abbrev allowance (D : ℝ) := 3 + (2*D^2 + D)

private theorem Data.ap (h : Data L β D P q) : 3 ≤ allowance D := by
  unfold allowance; have := h.dp; exact le_add_of_nonneg_right (by positivity)

private theorem Data.rate_le (h : Data L β D P q) : rate L β ≤ 1 :=
  Real.rpow_le_one h.hd.le h.hd1 (by norm_num)

private theorem Data.ray_close (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ smallBall L β)
    {e : ℝ} (he : rate L β ≤ e) :
    Close (markRayleigh L β θ) (F22.psiAtFrequency L β θ : ℂ) (allowance D) e := by
  have hw := inside_wide h.hd h.hd1 hθ
  have hφ := h.phi_pos hw
  have hφ1 := (phi_bounds h.hL h.hb θ).2.1
  have hy := yp L β θ
  have hD := h.dp
  have h₁ := y1 L β θ
  have ha : D ≤ allowance D := by unfold allowance; nlinarith
  refine ⟨(h.ray_bound hw).trans ha,by rw [Complex.norm_real,Real.norm_of_nonneg hy.le]; linarith [h.hD],?_⟩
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
    (((h.inner θ hθ).1).trans (mul_le_mul ha he (Real.rpow_nonneg h.hd.le _) (hD.le.trans ha)))

private theorem Data.scalar_close (h : Data L β D P q) (hP : 0 < P)
    {θ : Freq} (hθ : θ ∈ smallBall L β) {e : ℝ} (he : rate L β ≤ e)
    {k : ℕ} (hk : k ≤ 2) : Close (scalarAt L β θ k) (poly k (F22.psiAtFrequency L β θ) : ℂ) (allowance D) e := by
  have hw := inside_wide h.hd h.hd1 hθ
  have hp := h.phi_pos hw
  have hy := yp L β θ
  have ht : 0 ≤ rate L β := Real.rpow_nonneg h.hd.le _
  have hD := h.dp
  have hpoly : ‖(poly k (F22.psiAtFrequency L β θ) : ℂ)‖ ≤ 3 := by
    rw [Complex.norm_real]
    exact vol_bound k hy.le (y1 ..)
  have hv := (h.inner θ hθ).2
  unfold MomentEstimate at hv
  dsimp only at hv
  have hfull : ‖clusterInner L β (normalizedMark L β θ)
      (fun A => (normalizedVolume L β A ^ k : ℂ) * normalizedMark L β θ A) -
      (poly k (F22.psiAtFrequency L β θ) : ℂ)‖ ≤ D*rate L β := by
    interval_cases k
    · simp only [pow_zero,one_mul,poly,ite_true,Complex.ofReal_one,
        Auxiliary265.inner_normalizedMark_self h.hb θ hp,sub_self,norm_zero]
      exact mul_nonneg hD.le ht
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hv
    · rw [show poly 2 (F22.psiAtFrequency L β θ) = F22.psiAtFrequency L β θ * (1 + 2*F22.psiAtFrequency L β θ) by simp [poly]; ring]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hv
  have ht' := h.tail hw hk
  simp only [vec,vol_bracket h.hb] at ht'
  rw [volume_score h.hb] at hfull
  have herr := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht' hfull)
  have hpw : flowLambda L β ^ (P+1) ≤ rate L β :=
    Real.rpow_le_rpow_of_exponent_ge h.hd h.hd1 (by linarith)
  have herr' := herr.trans ((add_le_add (mul_le_mul_of_nonneg_left hpw
    (show 0 ≤ 2*D^2 by positivity)) le_rfl).trans_eq (add_mul ..).symm)
  unfold allowance
  refine ⟨(norm_le_norm_sub_add _ _).trans (add_le_add herr' hpoly |>.trans ?_),
    hpoly.trans h.ap, herr'.trans ?_⟩
  · rw [add_comm]; exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) h.rate_le)
  · exact mul_le_mul (le_add_of_nonneg_left (by norm_num)) he ht (by positivity)

private abbrev deg (R : Rows m) := ∑ i, (R.a i + R.b i)
private abbrev power (R : Rows m) := 2*m - deg R - 2*R.J.card
private noncomputable abbrev env (R : Rows m) (A x : ℝ) (r : ℕ) (i : Fin m) :=
  A^4 * x^2 / x^(r * (R.a i + R.b i) + if i ∈ R.J then 2 else 0)

private theorem prod_env (R : Rows m) {x : ℝ} (hx : 0 < x) (A : ℝ) {r : ℕ} (hr : r ≤ 2) :
    (∏ i, env R A x r i) = (A^4)^m * x^(2*m - r * deg R - 2*R.J.card) := by
  have hs : (∑ i, (r * (R.a i + R.b i) + if i ∈ R.J then 2 else 0)) =
      r * deg R + 2*R.J.card := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_ite_mem_eq]
    simp [deg,mul_comm]
  have hh : 4*deg R + 1408 ≤ 2*m := R.hr
  have hj := R.hJ
  have hd : r * deg R + 2*R.J.card ≤ 2*m := by
    have := Nat.mul_le_mul_right (deg R) hr; omega
  unfold env
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum,hs,mul_pow,← pow_mul, Nat.sub_sub, pow_sub₀ _ hx.ne' hd,mul_div_assoc]
  simp only [div_eq_mul_inv,← pow_mul]

private noncomputable abbrev me (L : ℕ) (β : ℝ≥0) (θ : Freq) (t : ℕ → ℝ≥0) :=
  clusterInner L β (normalizedMark L β θ)
    (markedBlock L β (fun η _ x z => (t (pivotalDist η x z) : ℂ)) (normalizedMark L β θ))

private noncomputable abbrev value (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) (i : Fin m) :=
  scalarAt L β θ (R.a i) * (if i ∈ R.J then me L β θ (R.t i) else
    if R.b i = 0 then ((profilePsi (Auxiliary727.freq L β θ)^2:ℝ):ℂ)
    else markRayleigh L β θ ^ 2 * scalarAt L β θ (R.b i))

private noncomputable abbrev ideal (R : Rows m) (p : Profiles m) (z : Vec) (i : Fin m) :=
  let x := profilePsi z
  ((poly (R.a i) x * (x^2 * poly (R.b i) x * (if i ∈ R.J then p i z else 1)) : ℝ):ℂ)

private theorem prod_ideal (R : Rows m) (p : Profiles m) (z : Vec) :
    (∏ i, ideal R p z i) = (R.model p z : ℂ) := by
  unfold ideal Rows.model
  rw [← Complex.ofReal_prod]
  simp only [Finset.prod_mul_distrib,Finset.prod_ite_mem_eq, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← pow_mul]
  exact congrArg Complex.ofReal (by ac_rfl)

private theorem Data.me_bound (h : Data L β D P q) (θ : Freq) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) :
    ‖me L β θ t‖ ≤ 2 := by
  rw [me,← elem_eq h.hL h.hb h.series h.hd θ t ht]
  exact tester_bound h.hL h.hb₀ h.hb h.hop θ t ht

private theorem Data.scaled_scalar (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β)
    {k : ℕ} (hk : k ≤ 2) :
    ‖scalarAt L β θ k‖ * F22.psiAtFrequency L β θ ^ k ≤ allowance D := by
  have hy := yp L β θ
  have hd := h.dp
  by_cases h0 : k = 0
  · rw [h0,scalarAt,scalar_zero h.hb (h.phi_pos hθ),norm_one,pow_zero,one_mul]
    linarith [h.ap]
  calc
    _ ≤ (D^2 * (F22.psiAtFrequency L β θ)⁻¹) * F22.psiAtFrequency L β θ := mul_le_mul (h.scalar_bound hθ hk)
      (pow_le_of_le_one hy.le (y1 ..) h0) (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc,inv_mul_cancel₀ hy.ne',mul_one]; unfold allowance; nlinarith

private theorem Data.outer_value (h : Data L β D P q) (R : Rows m) {θ : Freq} (hθ : θ ∈ ball L β)
    (i : Fin m) : ‖value R L β θ i‖ ≤ env R (allowance D) (F22.psiAtFrequency L β θ) 1 i := by
  let A := allowance D
  let x := F22.psiAtFrequency L β θ
  have hx : 0 < x := yp ..
  have ha : 3 ≤ A := h.ap
  have hd : D ≤ A := by unfold A allowance; nlinarith
  have ha' : 1 ≤ A := by linarith
  have hd' := h.dp
  have hh := h.scaled_scalar hθ (R.hab i).1
  have hk := h.scaled_scalar hθ (R.hab i).2
  have he : A*A^3 = A^4 := by ring
  have h₃ : 2 ≤ A^3 := (show 2 ≤ A by linarith).trans (le_self_pow₀ ha' (by decide))
  unfold value env
  rw [norm_mul,one_mul,le_div_iff₀ (pow_pos hx _),pow_add,pow_add]
  rw [show (allowance D)^4 = A*A^3 from he.symm, mul_assoc A]
  rw [mul_assoc (F22.psiAtFrequency L β θ ^ R.a i),mul_mul_mul_comm]
  refine mul_le_mul hh ?_ (by positivity) (by linarith)
  by_cases hi : i ∈ R.J
  · rw [ite_eq_left hi,ite_eq_left hi,(R.sep _ hi).2.2.1,pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right ((h.me_bound θ _ (R.ht i)).trans h₃) (sq_nonneg _)
  rw [ite_eq_right hi,ite_eq_right hi,pow_zero,mul_one]
  split_ifs with hb
  · rw [hb,pow_zero,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← Auxiliary727.psi_eq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  rw [norm_mul,norm_pow,mul_assoc]
  have hr : ‖markRayleigh L β θ‖ ≤ A * x :=
    (h.comp θ hθ).2.trans (mul_le_mul_of_nonneg_right hd hx.le)
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr 2) hk
    (by have := yp L β θ; positivity) (sq_nonneg _)).trans_eq (by unfold x A; ring)

private theorem Data.outer (h : Data L β D P q) (R : Rows m) {θ : Freq} (hθ : θ ∈ ball L β) :
    ‖R.leading L β θ‖ ≤ (allowance D ^ 4)^m * profilePsi (Auxiliary727.freq L β θ) ^ power R := by
  change ‖∏ i, value R L β θ i‖ ≤ _
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h.outer_value R hθ i)).trans_eq ?_
  rw [prod_env R (yp ..) _ (by decide),one_mul,Auxiliary727.psi_eq]

private def Approx (R : Rows m) (L : ℕ) (β : ℝ≥0) (ε : ℝ) (p : Profiles m) :=
  ∀ i ∈ R.J, ∀ θ ∈ smallBall L β,
    ‖me L β θ (R.t i) - ((profilePsi (Auxiliary727.freq L β θ)^2 * p i (Auxiliary727.freq L β θ) : ℝ) : ℂ)‖ ≤ ε

private theorem Data.inner_value (h : Data L β D P q) (hP : 0 < P)
    (R : Rows m) {θ : Freq} (hθ : θ ∈ smallBall L β)
    {ε : ℝ} (hε : 0 ≤ ε) {p : Profiles m} (hp : R.ProfilesOK p) (he : Approx R L β ε p)
    (i : Fin m) : Close (value R L β θ i) (ideal R p (Auxiliary727.freq L β θ) i)
      (env R (allowance D) (F22.psiAtFrequency L β θ) 2 i) (4*(ε + rate L β)) := by
  let A := allowance D
  let x := F22.psiAtFrequency L β θ
  let e := ε + rate L β
  have hx : 0 < x := yp ..
  have hx' : x ≤ 1 := y1 ..
  have ha : 3 ≤ A := h.ap
  have ha' : 1 ≤ A := by linarith
  have h₄ : 3 ≤ A^4 := ha.trans (le_self_pow₀ ha' (by decide))
  have hh : rate L β ≤ e := le_add_of_nonneg_left hε
  have he' : ε ≤ e := le_add_of_nonneg_right (Real.rpow_nonneg h.hd.le _)
  have he₀ : 0 ≤ e := hε.trans he'
  have hw := inside_wide h.hd h.hd1 hθ
  have hxw : profilePsi (Auxiliary727.freq L β θ) = x := (Auxiliary727.psi_eq ..).symm
  by_cases hi : i ∈ R.J
  · have hz := (R.sep _ hi).1
    have hz' := (R.sep _ hi).2.2.1
    have hen : env R A x 2 i = A^4 := by
      simp only [env,hz,hz',hi,ite_true,Nat.zero_add,mul_zero]
      exact mul_div_cancel_right₀ _ (by positivity)
    change Close _ _ (env R A x 2 i) (4*e)
    rw [hen]
    simp only [value,ideal,hi,ite_true,hz,hz',scalarAt,scalar_zero h.hb (h.phi_pos hw),poly,
      one_mul,mul_one,hxw]
    have hh' := he i hi θ hθ
    rw [hxw] at hh'
    obtain ⟨hb,hc⟩ := (hp i hi).2 (Auxiliary727.freq L β θ)
    refine ⟨(h.me_bound θ _ (R.ht i)).trans (by linarith),?_,hh'.trans (he'.trans ?_)⟩
    · rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact ((mul_le_of_le_one_right (sq_nonneg _) hc).trans (pow_le_one₀ hx.le hx')).trans (by linarith)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left he₀ (by linarith)
  have ha₁ := h.scalar_close hP hθ hh (R.hab i).1
  have ha₂ := h.scalar_close hP hθ hh (R.hab i).2
  have hr := h.ray_close hθ hh
  have hen : env R A x 2 i = A^4 * x^2 / x^(2*(R.a i+R.b i)) := by simp [env,hi]
  change Close _ _ (env R A x 2 i) (4*e)
  rw [hen]
  simp only [value,ideal,hi,ite_false,hxw,mul_one,Complex.ofReal_mul]
  by_cases hz : R.b i = 0
  · rw [ite_eq_left hz,hz,show poly 0 x = 1 by simp [poly],Complex.ofReal_one,mul_one]
    have hd : Close ((x^2:ℝ):ℂ) ((x^2:ℝ):ℂ) (x^2) e :=
      Close.same (by rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]) he₀
    apply (ha₁.mul hd).mono _ (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ ha' (by decide : 4 ≠ 0)) (sq_nonneg _)).trans
      (le_div_self (by positivity) (by positivity) (pow_le_one₀ hx.le hx'))
  rw [ite_eq_right hz,Complex.ofReal_pow,pow_two (markRayleigh ..),pow_two (x:ℂ)]
  apply (ha₁.mul ((hr.mul hr).mul ha₂)).mono _ (by positivity) (by linarith)
  change A * (A * A * A) ≤ _
  rw [show A*(A*A*A) = A^4 by ring,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx' (by omega)) (by positivity)

private theorem Data.inner_word (h : Data L β D P q) (hP : 0 < P)
    (R : Rows m) {θ : Freq} (hθ : θ ∈ smallBall L β)
    {ε : ℝ} (hε : 0 ≤ ε) {p : Profiles m} (hp : R.ProfilesOK p) (he : Approx R L β ε p) :
    ‖R.leading L β θ - (R.model p (Auxiliary727.freq L β θ) : ℂ)‖ ≤
      ((allowance D ^ 4)^m * (m * 4) * (ε + rate L β)) * (F22.psiAtFrequency L β θ)^4 := by
  have hc := (Close.prod (h.inner_value hP R hθ hε hp he)).diff
  rw [prod_ideal,prod_env R (yp ..) _ (by decide)] at hc
  refine hc.trans ?_
  have hr : 4*deg R + 1408 ≤ 2*m := R.hr
  have hj := R.hJ
  have he' : 0 ≤ rate L β := Real.rpow_nonneg h.hd.le _
  have ha : 0 ≤ allowance D := by linarith [h.ap]
  rw [mul_right_comm]
  rw [← mul_assoc (m:ℝ) 4, ← mul_assoc _ ((m:ℝ)*4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one (yp ..).le (y1 ..) (by omega)

private noncomputable abbrev maskError (L : ℕ) (β : ℝ≥0) (D : ℝ) :=
  D * wide L β * (D * flowLambda L β ^ (59/200:ℝ))
private noncomputable abbrev maskConst (m : ℕ) (D : ℝ) := (D^2)^m * (m*2) * D^2
private noncomputable abbrev innerConst (m : ℕ) (D : ℝ) := (allowance D ^ 4)^m * (m*4) * (576 * 216 : ℝ)^2

private theorem Data.removed (h : Data L β D P q) {θ : Freq} (hθ : θ ∈ ball L β)
    (hbad : badProb L β ≤ ENNReal.ofReal (D * flowLambda L β ^ (59/100:ℝ))) :
    Size L β (vec L β θ - Q L β (vec L β θ)) (maskError L β D) := by
  have hD := h.dp
  have hd := h.hd
  have hΩ : 0 < wide L β := zero_lt_one.trans_le h.hw
  have he : badProb L β ^ (1/2:ℝ) ≤ ENNReal.ofReal (D * flowLambda L β ^ (59/200:ℝ)) := by
    have h₁ : badProb L β ≤ ENNReal.ofReal (D * flowLambda L β ^ (59/200:ℝ))^2 := by
      apply hbad.trans
      rw [← ENNReal.ofReal_pow (by positivity),mul_pow,← Real.rpow_mul_natCast hd.le,
        show (59/200:ℝ) * ((2:ℕ):ℝ) = 59/100 by norm_num]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by nlinarith [h.hD]) (by positivity))
    exact (ENNReal.rpow_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
      (by rw [← ENNReal.rpow_natCast_mul];norm_num)
  have hs := h.excluded hθ
  have ht := hs.2.trans (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul (by positivity)] at ht
  unfold Size
  rw [← hs.1]
  exact (Auxiliary120.half_sq _).symm.trans_le (pow_le_pow_left' ht 2)

private theorem Data.mask_word (h : Data L β D P q) (R : Rows m)
    (hbad : badProb L β ≤ ENNReal.ofReal (D * flowLambda L β ^ (59/100:ℝ)))
    {θ : Freq} (hθ : θ ∈ ball L β) :
    ‖R.draft L β θ - R.leading L β θ‖ ≤
      ((D^2)^m * radius L β ^ deg R) * (m*(2*maskError L β D)) := by
  have hd := h.hd
  have hD := h.dp
  have hs : 0 ≤ maskError L β D := by unfold maskError wide; positivity
  have hp := h.phi_pos hθ
  have hc := (Close.prod (mask_close R h.hL h.hb₀ h.hb hd h.hop (by linarith [h.hD])
    (h.ray_bound hθ) hs (h.removed hθ hbad))).diff
  rw [← (trace_eval R h.hL h.hb h.series hd hp).2,leading_eq R h.hL h.hb h.series hd hp,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum] at hc
  exact hc

private theorem Data.mask_integral (h : Data L β D P q) (R : Rows m)
    (hbad : badProb L β ≤ ENNReal.ofReal (D * flowLambda L β ^ (59/100:ℝ))) :
    (∫⁻ θ in ball L β, ‖R.draft L β θ - R.leading L β θ‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (maskConst m D * flowLambda L β ^ (59/200-7/128-(deg R:ℝ)/28800)) := by
  have hd := h.hd
  have hD := h.dp
  have hΩ : 0 < wide L β := zero_lt_one.trans_le h.hw
  let B := ((D^2)^m * radius L β ^ deg R) * (m*(2*maskError L β D))
  have hB : 0 ≤ B := by unfold B radius maskError; positivity
  refine le_trans (b := ∫⁻ _ in ball L β, ENNReal.ofReal B ∂nuMeasure L β) ?_ ?_
  · apply setLIntegral_mono' (Auxiliary2974.UnmarkedRunFrequencyIntegral.radius_measurable ..)
    intro θ hθ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.mask_word R hbad hθ)
  rw [setLIntegral_const]
  apply (mul_le_mul_right (Auxiliary2974.UnmarkedRunFrequencyIntegral.ball_mass h.hξ hΩ.le) _).trans_eq
  rw [← ENNReal.ofReal_mul hB]
  congr 1
  rw [show B * wide L β ^ 6 = maskConst m D *
    ((radius L β ^ deg R * flowLambda L β ^ (59/200:ℝ)) * wide L β ^ 7) by
      unfold B maskConst maskError; ring]
  unfold radius wide
  rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd,← Real.rpow_add hd]
  congr 2; push_cast; ring

private theorem Data.inner_integral (h : Data L β D P q) (hP : 0 < P) (R : Rows m)
    {ε : ℝ} (hε : 0 ≤ ε) {p : Profiles m} (hp : R.ProfilesOK p) (he : Approx R L β ε p) :
    (∫⁻ θ in smallBall L β, ‖R.leading L β θ - (R.model p (Auxiliary727.freq L β θ) : ℂ)‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (innerConst m D * (ε + rate L β)) := by
  let C := ((allowance D ^ 4)^m * (m * 4) * (ε + rate L β))
  have hd := h.hd
  have hC : 0 ≤ C := by unfold C rate; positivity
  let f (θ : Freq) := ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2)^2
  refine le_trans (b := ∫⁻ θ in smallBall L β, ENNReal.ofReal C * f θ ∂nuMeasure L β) ?_ ?_
  · apply setLIntegral_mono' (Auxiliary2974.UnmarkedRunFrequencyIntegral.radius_measurable ..)
    intro θ hθ
    unfold f
    rw [← ENNReal.ofReal_pow (sq_nonneg _),← pow_mul,← ENNReal.ofReal_mul hC,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.inner_word hP R hθ hε hp he)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
    (Auxiliary2974.UnmarkedRunFrequencyIntegral.profile_power_integral h.hξ le_rfl)) _).trans_eq
  rw [← ENNReal.ofReal_mul hC]
  exact congrArg ENNReal.ofReal (mul_right_comm _ _ _)

/-- Dyadic estimate for either radial variable. The only measure
information needed is the sixth-power bound on balls. -/
private theorem shells {X : Type} [MeasurableSpace X] (μ : Measure X)
    (r : X → ℝ) (hr : Measurable r) {V R C : ℝ} (hv : 0 ≤ V)
    (hb : ∀ t : ℝ, 0 ≤ t → μ {x | r x ≤ t} ≤ ENNReal.ofReal (V * t^6))
    (hR : 0 < R) (hC : 0 ≤ C) {k n : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (S : Set X) (hS : MeasurableSet S) (F : X → ℝ≥0∞)
    (hF : ∀ x ∈ S, R < r x ∧ F x ≤ ENNReal.ofReal (C * (1 / (1 + r x^2/12))^k)) :
    (∫⁻ x in S, F x ∂μ) ≤ ENNReal.ofReal (C * 12^n * V * 128 * R ^ (6 - 2*(k:ℝ))) := by
  let B (j : ℕ) := {x | r x ≤ 2^(j+1)*R}
  let a (j : ℕ) := C * 12^n / ((2:ℝ)^j * R)^(2*k)
  let g (j : ℕ) := (B j).indicator (fun _ => ENNReal.ofReal (a j))
  let A := C * 12^n * V * 64 * R ^ (6 - 2*(k:ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  have hm j : MeasurableSet (B j) := measurableSet_le hr measurable_const
  have hg j : AEMeasurable (g j) μ := (measurable_const.indicator (hm _)).aemeasurable
  calc
    _ ≤ ∫⁻ x, ∑' j, g j x ∂μ := by
      refine le_trans ?_ (setLIntegral_le_lintegral S _)
      apply setLIntegral_mono' hS
      intro x hx
      obtain ⟨h₁,h₂⟩ := hF x hx
      obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hR).mpr h₁.le) (one_lt_two (α:=ℝ))
      have hx' : x ∈ B j := (div_lt_iff₀ hR).mp hj' |>.le
      apply h₂.trans
      refine le_trans ?_ (le_tsum (fun i => g i x) j)
      unfold g
      rw [Set.indicator_of_mem hx']
      apply ENNReal.ofReal_le_ofReal
      have he : 1/(1+r x^2/12) ≤ 12/((2:ℝ)^j*R)^2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hR).mp hj) 2]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he k) hC).trans
      rw [div_pow,← pow_mul,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hn) hC) (by positivity)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal A * (2⁻¹ : ℝ≥0∞)^j := by
      rw [lintegral_tsum hg]
      refine tsum_le_tsum fun j => ?_
      unfold g
      rw [lintegral_indicator (hm j),setLIntegral_const]
      apply (mul_le_mul_right (hb (2^(j+1)*R) (by positivity)) _).trans
      rw [← ENNReal.ofReal_mul (by unfold a; positivity),
        ← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      have hj : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
      have hp : ((2:ℝ)^j)^7 ≤ ((2:ℝ)^j)^(2*k) := pow_le_pow_right₀ hj (by omega)
      unfold a A
      rw [inv_pow,pow_succ 2 j,mul_pow (2^j) R, Real.rpow_sub hR,
        show (2:ℝ)*(k:ℝ) = ((2*k:ℕ):ℝ) by push_cast;ring, Real.rpow_natCast,
        show R^(6:ℝ) = R^6 by norm_num]
      apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (mul_le_mul_of_nonneg_right hp (show 0 ≤ R^(2*k) by positivity))) (by positivity)).trans
      field_simp
      exact le_of_eq (by ring)
    _ = _ := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul hA]
      congr 1; unfold A; ring

end Auxiliary2986.LeadingMarkedTraceWord
end Z6
end
