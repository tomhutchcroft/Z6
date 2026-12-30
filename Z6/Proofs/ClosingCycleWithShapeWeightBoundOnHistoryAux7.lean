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
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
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
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-! # Leading word on the history coefficient ball -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory.Trace

open Auxiliary2986.LeadingMarkedTraceWord

open Auxiliary2974.WideBallTraceWordExpansion Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary1208

variable {L m : ℕ} [NeZero m] {β : ℝ≥0}

variable {j D P : ℝ} {q : ℕ}

private noncomputable abbrev coefficientBall (L : ℕ) (β : ℝ≥0) (j : ℝ) :=
  {θ : Freq | torusFreqNorm θ * corrLength L β ≤ j ^ (-0.000001 : ℝ)}

private structure Data (L : ℕ) (β : ℝ≥0) (j D P : ℝ) (q : ℕ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hb₀ : 0 < β
  hξ : 0 < corrLength L β
  hd : 0 < flowLambda L β
  hd1 : flowLambda L β ≤ 1
  hD : 4 ≤ D
  chart : j ^ (-0.000001 : ℝ) ≤ wide L β
  hq : P + 2 ≤ (q:ℝ) / 28800
  series : TestSeries L β
  hop : F22.operatorProfileError L β 0 ≤ 1
  mom : ∀ k : ℕ, k ≤ q+2 → volumeBiased L β
    (fun A => ENNReal.ofReal (normalizedVolume L β A)^k) ≤ ENNReal.ofReal D
  comp : ∀ θ ∈ coefficientBall L β j,
    F22.psiAtFrequency L β θ / D ≤ phi L β θ ∧ ‖markRayleigh L β θ‖ ≤ D * F22.psiAtFrequency L β θ
  inner : ∀ θ ∈ coefficientBall L β j,
    |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| +
      |F22.scalarAttachmentRatio L β θ - 1| ≤ D * rate L β ∧ MomentEstimate L β θ D

private theorem Data.dp (h : Data L β j D P q) : 0 < D := lt_of_lt_of_le (by norm_num) h.hD

private theorem Data.phi_pos (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j) : 0 < phi L β θ :=
  (div_pos (yp ..) h.dp).trans_le (h.comp θ hθ).1

private theorem Data.ray_bound (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j) :
    ‖markRayleigh L β θ‖ ≤ D :=
  (h.comp θ hθ).2.trans (mul_le_of_le_one_right h.dp.le (y1 ..))

private theorem Data.hw (h : Data L β j D P q) : 1 ≤ wide L β :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.hd h.hd1 (by norm_num)

private theorem Data.inv_bound (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j) :
    (F22.psiAtFrequency L β θ)⁻¹ ≤ 2 * wide L β ^ 2 := by
  have hr : 0 ≤ torusFreqNorm θ * corrLength L β := by
    have := h.hξ; unfold torusFreqNorm; positivity
  have h₁ := pow_le_pow_left₀ hr ((show _ ≤ j ^ (-0.000001 : ℝ) from hθ).trans h.chart) 2
  have h₂ := pow_le_pow_left₀ zero_le_one h.hw 2
  rw [F22.psiAtFrequency,Auxiliary460.psi_eq,inv_inv]; linarith

private theorem Data.u_sq (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j) (A : Shape) :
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

private theorem Data.excluded (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j) :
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

private theorem Data.score_bound (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j)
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

private theorem Data.tail (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j)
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

private theorem Data.ap (h : Data L β j D P q) : 3 ≤ allowance D := by
  unfold allowance; have := h.dp; exact le_add_of_nonneg_right (by positivity)

private theorem Data.rate_le (h : Data L β j D P q) : rate L β ≤ 1 :=
  Real.rpow_le_one h.hd.le h.hd1 (by norm_num)

private theorem Data.ray_close (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j)
    {e : ℝ} (he : rate L β ≤ e) :
    Close (markRayleigh L β θ) (F22.psiAtFrequency L β θ : ℂ) (allowance D) e := by
  have hw := hθ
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

private theorem Data.scalar_close (h : Data L β j D P q) (hP : 0 < P)
    {θ : Freq} (hθ : θ ∈ coefficientBall L β j) {e : ℝ} (he : rate L β ≤ e)
    {k : ℕ} (hk : k ≤ 2) : Close (scalarAt L β θ k) (poly k (F22.psiAtFrequency L β θ) : ℂ) (allowance D) e := by
  have hw := hθ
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

private theorem Data.me_bound (h : Data L β j D P q) (θ : Freq) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) :
    ‖me L β θ t‖ ≤ 2 := by
  rw [me,← elem_eq h.hL h.hb h.series h.hd θ t ht]
  exact tester_bound h.hL h.hb₀ h.hb h.hop θ t ht

private def Approx (R : Rows m) (L : ℕ) (β : ℝ≥0) (j ε : ℝ) (p : Profiles m) :=
  ∀ i ∈ R.J, ∀ θ ∈ coefficientBall L β j,
    ‖me L β θ (R.t i) - ((profilePsi (Auxiliary727.freq L β θ)^2 * p i (Auxiliary727.freq L β θ) : ℝ) : ℂ)‖ ≤ ε

private theorem Data.inner_value (h : Data L β j D P q) (hP : 0 < P)
    (R : Rows m) {θ : Freq} (hθ : θ ∈ coefficientBall L β j)
    {ε : ℝ} (hε : 0 ≤ ε) {p : Profiles m} (hp : R.ProfilesOK p) (he : Approx R L β j ε p)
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
  have hw := hθ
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

private theorem Data.inner_word (h : Data L β j D P q) (hP : 0 < P)
    (R : Rows m) {θ : Freq} (hθ : θ ∈ coefficientBall L β j)
    {ε : ℝ} (hε : 0 ≤ ε) {p : Profiles m} (hp : R.ProfilesOK p) (he : Approx R L β j ε p) :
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

private theorem Data.removed (h : Data L β j D P q) {θ : Freq} (hθ : θ ∈ coefficientBall L β j)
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

private theorem Data.mask_word (h : Data L β j D P q) (R : Rows m)
    (hbad : badProb L β ≤ ENNReal.ofReal (D * flowLambda L β ^ (59/100:ℝ)))
    {θ : Freq} (hθ : θ ∈ coefficientBall L β j) :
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

private theorem Data.mask_integral (h : Data L β j D P q) (R : Rows m)
    (hbad : badProb L β ≤ ENNReal.ofReal (D * flowLambda L β ^ (59/100:ℝ))) :
    (∫⁻ θ in coefficientBall L β j, ‖R.draft L β θ - R.leading L β θ‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (maskConst m D * flowLambda L β ^ (59/200-7/128-(deg R:ℝ)/28800)) := by
  have hd := h.hd
  have hD := h.dp
  have hΩ : 0 < wide L β := zero_lt_one.trans_le h.hw
  let B := ((D^2)^m * radius L β ^ deg R) * (m*(2*maskError L β D))
  have hB : 0 ≤ B := by unfold B radius maskError; positivity
  refine le_trans (b := ∫⁻ _ in coefficientBall L β j, ENNReal.ofReal B ∂nuMeasure L β) ?_ ?_
  · apply setLIntegral_mono' (Auxiliary2974.UnmarkedRunFrequencyIntegral.radius_measurable ..)
    intro θ hθ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.mask_word R hbad hθ)
  rw [setLIntegral_const]
  have hmass := (measure_mono (s := coefficientBall L β j)
    (t := {θ | torusFreqNorm θ * corrLength L β ≤ wide L β})
    (fun _ hθ => hθ.trans h.chart)).trans
    (Auxiliary2974.UnmarkedRunFrequencyIntegral.ball_mass h.hξ hΩ.le)
  apply (mul_le_mul_right hmass _).trans_eq
  rw [← ENNReal.ofReal_mul hB]
  congr 1
  rw [show B * wide L β ^ 6 = maskConst m D *
    ((radius L β ^ deg R * flowLambda L β ^ (59/200:ℝ)) * wide L β ^ 7) by
      unfold B maskConst maskError; ring]
  unfold radius wide
  rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd,← Real.rpow_add hd]
  congr 2; push_cast; ring

private theorem Data.inner_integral (h : Data L β j D P q) (hP : 0 < P) (R : Rows m)
    {ε : ℝ} (hε : 0 ≤ ε) {p : Profiles m} (hp : R.ProfilesOK p) (he : Approx R L β j ε p) :
    (∫⁻ θ in coefficientBall L β j, ‖R.leading L β θ - (R.model p (Auxiliary727.freq L β θ) : ℂ)‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (innerConst m D * (ε + rate L β)) := by
  let C := ((allowance D ^ 4)^m * (m * 4) * (ε + rate L β))
  have hd := h.hd
  have hC : 0 ≤ C := by unfold C Auxiliary2986.LeadingMarkedTraceWord.rate; positivity
  let f (θ : Freq) := ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2)^2
  refine le_trans (b := ∫⁻ θ in coefficientBall L β j, ENNReal.ofReal C * f θ ∂nuMeasure L β) ?_ ?_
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

private theorem score_removed (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    {B F : ℝ} (hB : 0 < B) (hF : 0 < F) (hbad : badProb L β ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)))
    (hφ : (phi L β θ)⁻¹ ≤ F*flowLambda L β ^ (-1/64:ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (score L β θ (capWeight L β (radius L β) k)).toReal -
      (score L β θ (keep L β k (vol L β k))).toReal ≤ F*B*flowLambda L β ^ (0.00002:ℝ) := by
  let d := flowLambda L β
  let v := vol L β k
  let w := capWeight L β (radius L β) k
  have hv (A) : keep L β k v A ≤ v A := by unfold keep capped;split_ifs <;> simp
  have hvf := score_finite hb θ hv
  let R := radius L β ^ k
  let M := F*d ^ (-1/64:ℝ)
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  have hu (A : Shape) : ‖normalizedMark L β θ A.1‖ₑ^2 ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : 0 < phi L β θ
    · refine le_trans ?_ hφ
      rw [normalizedMark,norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow,Real.sq_sqrt h.le,← one_div]
      exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ (A.1 : Set Site)) 2) h.le
    · simp [normalizedMark, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h),M,d]; positivity
  have hh : score L β θ w ≤ score L β θ (keep L β k v) +
      badProb L β * (ENNReal.ofReal R * ENNReal.ofReal M) := by
    unfold score badProb
    rw [← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_le_tsum fun A => ?_
    by_cases ha : boundaryOverlapWeight L β A.val ≤ cutLevel L β
    · rw [ite_eq_left ha, keep, ite_eq_left ha]
      exact le_add_right le_rfl
    rw [ite_eq_right ha, mul_assoc]
    exact le_add_left (mul_le_mul_right (mul_le_mul' (capWeight_le hr _ _) (hu A)) _)
  have hM : 0 ≤ M := by unfold M d; positivity
  have hR : 0 ≤ R := pow_nonneg hr _
  have hi := hh.trans (add_le_add le_rfl (mul_le_mul_left hbad _))
  rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (by positivity)] at hi
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hvf.ne,ENNReal.ofReal_ne_top⟩) hi
  rw [ENNReal.toReal_add hvf.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at ht
  refine (sub_le_iff_le_add'.mpr ht).trans ?_
  unfold R radius M d
  rw [← Real.rpow_mul_natCast hd.le,show ∀ x y a b : ℝ, x*y*(a*(F*b)) = F*x*(y*a*b) by intros;ring,
    ← Real.rpow_add hd,← Real.rpow_add hd]
  have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (by positivity)

private theorem swap_scalar (h : Data L β j D P q) (hP₀ : 0 < P)
    {B : ℝ} (hB : 0 < B)
    (hbad : badProb L β ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)))
    (θ : Freq) (hθ : θ ∈ coefficientBall L β j)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ 2)
    {f : Finset Site → ℝ≥0∞} (hf : ∀ A, f A ≤ vol L β k A) (x y : ℂ) :
    let s := fun g => (score L β θ (keep L β k g)).toReal
    let v := poly k (F22.psiAtFrequency L β θ)
    ‖(s f:ℂ)*x - ((score L β θ f).toReal:ℂ)*y‖ ≤
      ‖(s (vol L β k):ℂ)*x - (v:ℂ)*y‖ +
        2*((2*D*B + 2*D^2 + D) * flowLambda L β ^ (0.00002:ℝ))*‖y‖ := by
  intro s v
  have hd := h.hd
  have hd1 := h.hd1
  have hD := h.dp
  have hpi : (phi L β θ)⁻¹ ≤ 2*D*flowLambda L β ^ (-1/64:ℝ) := by
    calc
      _ ≤ (F22.psiAtFrequency L β θ / D)⁻¹ := inv_anti₀ (div_pos (yp ..) hD) (h.comp θ hθ).1
      _ = D * (F22.psiAtFrequency L β θ)⁻¹ := by rw [inv_div,div_eq_mul_inv]
      _ ≤ D * (2 * wide L β ^ 2) := mul_le_mul_of_nonneg_left (h.inv_bound hθ) hD.le
      _ = _ := by
        unfold wide
        rw [← Real.rpow_mul_natCast hd.le, show (-1/128:ℝ) * (2:ℕ) = -1/64 by norm_num]
        ring
  have hr := score_removed h.hb θ hd hd1 hB (show 0 < 2*D by positivity) hbad hpi hk'
  have ht := h.tail hθ hk'
  simp only [scalarAt, vec, cap_bracket h.hb, vol_bracket h.hb, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at ht
  have hd' := (abs_le.mp ht).1
  have hmo : |(score L β θ (vol L β k)).toReal - v| ≤ D * flowLambda L β ^ (0.00002:ℝ) := by
    have hv := (h.inner θ hθ).2
    unfold MomentEstimate at hv
    dsimp only at hv
    rw [volume_score h.hb θ 1,volume_score h.hb θ 2, ← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real,Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs] at hv
    rcases (by omega : k=1 ∨ k=2) with rfl|rfl
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hv
    · have he : v = F22.psiAtFrequency L β θ * (1+2*F22.psiAtFrequency L β θ) := by
        simp [v,poly]; ring
      rw [he]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans hv
  obtain ⟨h₁,h₂,h₃⟩ := cut_loss hf h.hb θ
  have h₄ := (cut_loss (k:=k) (f:=vol L β k) (fun _ => le_rfl) h.hb θ).2.1
  have h₅ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (0.00002:ℝ) ≤ P+1 by linarith))
    (show 0 ≤ 2*D^2 by positivity)
  have h₆ := mul_nonneg (show 0 ≤ 2*D^2 by positivity) (Real.rpow_nonneg hd.le (0.00002:ℝ))
  have h₇ := mul_nonneg (show 0 ≤ 2*D*B by positivity) (Real.rpow_nonneg hd.le (0.00002:ℝ))
  rw [mul_assoc] at hr
  apply scalar_replace ENNReal.toReal_nonneg h₁ _ _ le_rfl
  · rw [abs_le]
    constructor <;> linarith only [h₂,h₃,hr,hd',h₅,h₆,h₇,mul_pos hD (Real.rpow_pos_of_pos hd (0.00002:ℝ))]
  · rw [abs_le]
    constructor <;> linarith only [h₄,hr,hd',h₅,h₆,h₇,(abs_le.mp hmo).1,(abs_le.mp hmo).2]

private theorem transfer (R : Rows m) (h : Data L β j D P q) {B : ℝ}
    (hB : 0 < B) (hP : 0 < P)
    (hbad : badProb L β ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)))
    (θ : Freq) (hθ : θ ∈ coefficientBall L β j)
    (p : Profiles m) (hp : R.ProfilesOK p) (l : Fin m) (hl : 0 < R.a l)
    (f : Finset Site → ℝ≥0∞) (hf : ∀ A, f A ≤ vol L β (R.a l) A) :
    let e i := if i = l then f else vol L β (R.a i)
    ‖(∑' A, terms L β (R.headK L β θ e) A) - shaped L β f (R.other l p) θ‖ ≤
      ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ) : ℂ)‖ +
        (2*(2*D*B + 2*D^2 + D)*9^m*24^4) * flowLambda L β ^ (0.00002:ℝ) * major L β θ := by
  intro e
  have he i A : e i A ≤ vol L β (R.a i) A := by unfold e; split_ifs with h;exact h ▸ hf A;exact le_rfl
  have hne : l ∈ R.Jᶜ := Finset.mem_compl.mpr (fun hi => hl.ne' (R.sep l hi).1)
  have hprev (i : Fin m) (hi : i+1=l) : i ∈ R.Jᶜ := Finset.mem_compl.mpr (fun h => hl.ne' (hi ▸ (R.sep i h).2.1))
  have hm : 704 ≤ m := by have := R.hr;omega
  obtain ⟨x,hx⟩ := vertex (by omega : 2 ≤ m) h.hb θ _ (R.co L β θ)
    (fun i => act L β θ (radius L β) (R.b i) (R.t i)) R.a l hne hprev
  have hf' := hx e (fun i hi => by simp [e,hi]) (he l) (R.summable h.hb h.hL h.hd θ e he)
  rw [show e l = f by simp [e]] at hf'
  have hfull := hx (fun i => vol L β (R.a i)) (fun _ _ => rfl) (fun _ => le_rfl)
    (R.summable h.hb h.hL h.hd θ _ (fun _ _ => le_rfl))
  let z := Auxiliary727.freq L β θ
  have hh := swap_scalar h hP hB hbad θ hθ hl (R.hab l).1 hf x (R.other l p z)
  rw [show (∑' A, terms L β (R.headK L β θ e) A) = _ from hf',
    show R.parent L β θ = _ from hfull, R.model_eq l p,shaped,Complex.ofReal_mul (score L β θ f).toReal _,Complex.ofReal_mul (poly _ _) _]
  rw [Auxiliary727.psi_eq] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have hD := h.dp
  have hd := h.hd
  rw [Complex.norm_real]
  have hy : profilePsi z ^ (2*m) ≤ 24^4 * major L β θ := by
    have hy := psi_major h.hξ θ
    rw [psi, Auxiliary727.psi_eq, ← pow_mul] at hy
    exact (pow_le_pow_of_le_one (by unfold profilePsi;positivity)
      (by unfold profilePsi;rw [div_le_one (by positivity)];linarith [sq_nonneg ‖z‖]) (by omega : 2*2 ≤ 2*m)).trans hy
  exact (mul_le_mul_of_nonneg_left (((R.other_bound l p hp).2 z).trans
    (mul_le_mul_of_nonneg_right hy (by positivity))) (by positivity : 0 ≤ 2*((2*D*B + 2*D^2 + D) * flowLambda L β ^ (0.00002:ℝ)))).trans_eq
      (by ring)

private theorem parent_error (R : Rows m) (h : Data L β j D P q) {M ε : ℝ}
    (hM : 0 < M) (hε : 0 ≤ ε) (p : Profiles m) (hp : R.ProfilesOK p)
    (hq : (∫⁻ θ in coefficientBall L β j, ‖R.draft L β θ - R.leading L β θ‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (M * flowLambda L β ^ (59/200-7/128-((∑ i, (R.a i + R.b i) : ℕ):ℝ)/28800)))
    (hi : (∫⁻ θ in coefficientBall L β j, ‖R.leading L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (M * (ε + flowLambda L β ^ (0.00002:ℝ)))) :
    (∫⁻ θ in coefficientBall L β j, ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (2*M*(ε + tol L β)) := by
  have mw := measurable_freq L β
  have mp : Measurable (fun θ => profilePsi (Auxiliary727.freq L β θ)) := by unfold profilePsi;fun_prop
  have ml : Measurable (R.leading L β) := by
    have ms k : Measurable fun θ => scalar L β θ (radius L β) k := Measurable.tsum fun A =>
      (((measurable_const.mul (Complex.continuous_conj.measurable.comp (measurable_u h.hb A.1))).mul_const _).mul
        (measurable_u h.hb A.1))
    refine Finset.measurable_prod _ fun i _ => (ms _).mul ?_
    split_ifs
    · exact measurable_me h.hb _
    · exact Complex.continuous_ofReal.measurable.comp (mp.pow_const _)
    · exact ((measurable_rayleigh h.hL h.hb).pow_const _).mul (ms _)
  have mm : Measurable (fun θ => (R.model p (Auxiliary727.freq L β θ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((model_bounds R.a R.b R.J p hp).1.comp mw)
  have hd := h.hd
  refine (lintegral_mono (μ := (nuMeasure L β).restrict (coefficientBall L β j)) (fun θ =>
    show ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ ≤ ‖R.draft L β θ - R.leading L β θ‖ₑ +
      ‖R.leading L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ from by
        rw [show R.parent L β θ = R.draft L β θ from R.draft_eq h.hL h.hb θ,
          ← sub_add_sub_cancel (R.draft L β θ) (R.leading L β θ) ((R.model p (Auxiliary727.freq L β θ)):ℂ)]
        exact eNorm_add_le ..)).trans ?_
  erw [lintegral_add_right _ (ml.sub mm).eNorm]
  refine (add_le_add ((lintegral_mono_set (μ := nuMeasure L β) (f:=fun θ =>
    ‖R.draft L β θ - R.leading L β θ‖ₑ) (Set.Subset.refl _)).trans hq) hi).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : ((∑ i, (R.a i + R.b i) : ℕ):ℝ) ≤ 4 := by exact_mod_cast R.hn
  rw [two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le hε
    (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by linarith only [hn]))) hM.le)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num))) hM.le)

end Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory.Trace
end Z6
end
