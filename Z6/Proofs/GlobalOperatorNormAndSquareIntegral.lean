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
public import Z6.Proofs.GlobalOperatorNormAndSquareIntegralAux
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.StoppedFourierSquareSublevel
import Z6.Proofs.StoppedFourierSusceptibilityDifference
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.StoppedHistoryAvailability
import Z6.Proofs.SeparatedTripleContactInitialValue
/-!
# Global operator norm and square integral

The Schur estimate and the peak alternative use EntryHistory. The two sufficient criteria isolate
the additional data used to bound the integral uniformly.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

namespace Auxiliary2974.GlobalOperatorNormAndSquareIntegral

private abbrev Site := Fin 6 → ℤ
private abbrev Torus := UnitAddTorus (Fin 6)
private abbrev Kernel := Site → ℝ≥0∞

private noncomputable def coeff (f : Kernel) (x : Site) : ℂ := (f x).toReal
private noncomputable def hat (f : Kernel) (θ : Torus) : ℂ :=
  ∑' x, coeff f x * mFourier x θ

private theorem coeff_summable {f : Kernel} (hf : ∑' x, f x ≠ ⊤) :
    Summable fun x => ‖coeff f x‖ :=
  Auxiliary214.summable_norm_ofReal (ENNReal.summable_toReal hf) fun _ => ENNReal.toReal_nonneg

private theorem conv_finite {f g : Kernel} (hf : ∑' x, f x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) : ∑' x, (f ⋆ᵣ₊ g) x ≠ ⊤ := by
  rw [Auxiliary523.tsum_conv]
  exact ENNReal.mul_ne_top hf hg

private theorem coeff_conv {f g : Kernel} (hf : ∑' x, f x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) (z : Site) :
    coeff (f ⋆ᵣ₊ g) z = ∑' x, coeff f x * coeff g (z - x) := by
  have fin (k : Kernel) (hk : ∑' x, k x ≠ ⊤) (x : Site) : k x ≠ ⊤ :=
    ne_top_of_le_ne_top hk (le_tsum _ x)
  simp only [coeff, Auxiliary523.conv_eq, ENNReal.tsum_toReal_eq
    (fun x => ENNReal.mul_ne_top (fin f hf x) (fin g hg (z - x))),
    ENNReal.toReal_mul, Complex.ofReal_tsum, Complex.ofReal_mul]

private theorem hat_conv {f g : Kernel} (hf : ∑' x, f x ≠ ⊤)
    (hg : ∑' x, g x ≠ ⊤) (θ : Torus) :
    hat (f ⋆ᵣ₊ g) θ = hat f θ * hat g θ := by
  unfold hat
  simp_rw [coeff_conv hf hg]
  exact (Auxiliary22.mul_series _ _ (coeff_summable hf) (coeff_summable hg) θ).symm

private theorem hat_continuous {f : Kernel} (hf : ∑' x, f x ≠ ⊤) : Continuous (hat f) := by
  unfold hat
  simpa only [smul_eq_mul] using Auxiliary214.continuous_hat _ (coeff_summable hf)

private theorem tsum_sum_enn {ι κ : Type*} (S : Finset ι) (f : ι → κ → ℝ≥0∞) :
    (∑' x, ∑ a ∈ S, f a x) = ∑ a ∈ S, ∑' x, f a x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha, tsum_add, ih]

private noncomputable def contact (L : ℕ) (β : ℝ≥0) (A D : Finset Site) (z : Site) : ℝ≥0∞ :=
  ∑' u, ∑' v, ENNReal.ofReal (attachWeight L A u) *
    twoPointOff L β (A ∪ D.image (· + z)) u v *
    ENNReal.ofReal (attachWeight L (D.image (· + z)) v)

private noncomputable def full (H : Kernel) (A D : Finset Site) (z : Site) : ℝ≥0∞ :=
  ∑ a ∈ A, ∑ d ∈ D, H (z + d - a)

private theorem contact_le_full (L : ℕ) (β : ℝ≥0) (A D : Finset Site) (z : Site) :
    contact L β A D z ≤ full (Auxiliary523.JE L ⋆ᵣ₊ (Auxiliary523.JE L ⋆ᵣ₊ twoPoint L β)) A D z := by
  classical
  let J := Auxiliary523.JE L
  have hA (u : Site) : ENNReal.ofReal (attachWeight L A u) = ∑ a ∈ A, J (u - a) := by
    exact ENNReal.ofReal_sum_of_nonneg fun a _ => Bridge.interaction_nonneg L (u - a)
  have hD (v : Site) : ENNReal.ofReal (attachWeight L (D.image (· + z)) v) =
      ∑ d ∈ D, J (v - (d + z)) := by
    unfold attachWeight
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Bridge.interaction_nonneg L (v - a))]
    exact Finset.sum_image (fun a _ b _ h => add_right_cancel h)
  unfold contact full
  refine (tsum_le_tsum fun u => tsum_le_tsum fun v =>
    mul_le_mul' (mul_le_mul' le_rfl (Auxiliary227.twoPointOff_le_twoPoint L β _ u v)) le_rfl).trans_eq ?_
  simp_rw [hA, hD, Finset.sum_mul, Finset.mul_sum, tsum_sum_enn]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Auxiliary523.conv_eq, ← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left, ← (Equiv.subLeft (d + z)).tsum_eq]
  refine tsum_congr fun y => ?_
  change J (x + a - a) * twoPoint L β (d + z - y - (x + a)) *
    J (d + z - y - (d + z)) = _
  rw [add_sub_cancel_right, sub_sub_cancel_left, show d + z - y - (x + a) = z + d - a - x - y by abel]
  simp only [J, Auxiliary523.JE, Bridge.interaction_neg]
  ac_rfl

private theorem full_finite {H : Kernel} (hH : ∑' z, H z ≠ ⊤) (A D : Finset Site) :
    ∑' z, full H A D z ≠ ⊤ := by
  unfold full
  simp_rw [tsum_sum_enn]
  refine ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun d _ => ?_
  have eq : (∑' z, H (z + d - a)) = ∑' z, H z := by
    refine (tsum_congr fun z => ?_).trans ((Equiv.addRight (d - a)).tsum_eq H)
    change H (z + d - a) = H (z + (d - a))
    congr 1
    abel
  rwa [eq]

private theorem hat_full {H : Kernel} (hH : ∑' z, H z ≠ ⊤)
    (A D : Finset Site) (θ : Torus) :
    hat (full H A D) θ =
      hat H θ * (∑ a ∈ A, mFourier a θ) * conj (∑ d ∈ D, mFourier d θ) := by
  classical
  have hs (a d : Site) : Summable fun z => coeff H (z + d - a) * mFourier z θ := by
    apply Summable.of_norm_bounded
      ((Equiv.addRight (d - a)).summable_iff.mpr (coeff_summable hH))
    intro z
    rw [norm_mul]
    rw [show z + d - a = z + (d - a) by abel]
    exact mul_le_of_le_one_right (norm_nonneg _) ((Auxiliary257.norm_mFourier_eq_one θ z).le)
  have hshift (a d : Site) :
      (∑' z, coeff H (z + d - a) * mFourier z θ) =
        hat H θ * (mFourier a θ * conj (mFourier d θ)) := by
    rw [← (Equiv.addRight (a - d)).tsum_eq]
    unfold hat
    rw [← tsum_mul_right]
    refine tsum_congr fun z => ?_
    change coeff H (z + (a - d) + d - a) * mFourier (z + (a - d)) θ = _
    rw [show z + (a - d) + d - a = z by abel, mFourier_add, sub_eq_add_neg a d,
      mFourier_add, mFourier_neg]
    ring
  unfold hat coeff full
  simp_rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
      ne_top_of_le_ne_top hH (le_tsum _ _)),
    ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top hH (le_tsum _ _)),
    Complex.ofReal_sum, Finset.sum_mul]
  change (∑' z, ∑ a ∈ A, ∑ d ∈ D, coeff H (z + d - a) * mFourier z θ) = _
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum fun d _ => hs a d)]
  simp_rw [Summable.tsum_finsetSum (fun d _ => hs _ d), hshift]
  simp only [hat, coeff, map_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem average_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ≥0∞) :
    volumeBiased L β (finLift F) = ∑' A, Auxiliary214.wt L β A * F A := by
  simp only [Auxiliary214.volumeBiased_eq_tsum hβ, finLift_coe]

private theorem integral_average {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {μ : Measure Torus}
    (F : Finset Site → Torus → ℝ≥0∞) (hm : ∀ A, Measurable (F A)) :
    (∫⁻ θ, volumeBiased L β (finLift fun A => F A θ) ∂μ) =
      volumeBiased L β (finLift fun A => ∫⁻ θ, F A θ ∂μ) := by
  simp_rw [average_eq hβ]
  rw [lintegral_tsum (fun A => ((hm A).const_mul _).aemeasurable)]
  exact tsum_congr fun A => lintegral_const_mul _ (hm A)

private theorem average_measurable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site → Torus → ℝ≥0∞) (hm : ∀ A, Measurable (F A)) :
    Measurable (fun θ => volumeBiased L β (finLift fun A => F A θ)) := by
  simp_rw [average_eq hβ]
  exact Measurable.tsum fun A => (hm A).const_mul _

private theorem average_mono {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F G : Finset Site → ℝ≥0∞}
    (h : ∀ A, F A ≤ G A) : volumeBiased L β (finLift F) ≤ volumeBiased L β (finLift G) := by
  rw [average_eq hβ, average_eq hβ]
  exact tsum_le_tsum fun A => mul_le_mul' le_rfl (h A)

private theorem average_const_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℝ≥0∞) (F : Finset Site → ℝ≥0∞) :
    volumeBiased L β (finLift fun A => c * F A) = c * volumeBiased L β (finLift F) := by
  rw [average_eq hβ, average_eq hβ, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => by ac_rfl

private theorem average_mark {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Torus) :
    volumeBiased L β (finLift fun A => ‖fourierMark θ (A : Set Site)‖ₑ ^ 2) =
      ENNReal.ofReal (phi L β θ) := by
  let f (A : Set Site) := ‖fourierMark θ A‖ₑ ^ 2
  have he : volumeBiased L β (finLift fun A => f (A : Set Site)) = volumeBiased L β f := by
    rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
    simp only [finLift_coe]
  change volumeBiased L β (finLift fun A => f (A : Set Site)) = _
  rw [he]
  have hfin : volumeBiased L β f ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← Auxiliary265.volumeBiased_one hβ]
    refine Auxiliary265.volumeBiased_mono' fun A => ?_
    rw [show (1 : ℝ≥0∞) = 1 ^ (2 : ℕ) by simp]
    apply pow_le_pow_left'
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ A)
  have hm := (fourier_mark_norm hβ θ).symm.trans
    (Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun A => ‖fourierMark θ A‖ ^ 2) (fun _ => sq_nonneg _))
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hm
  rw [hm, ENNReal.ofReal_toReal hfin]

private theorem integral_contact_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hL : 1 ≤ L)
    (A D : Finset Site) (r : ℂ) :
    (∫⁻ θ, ‖hat (contact L β A D) θ / r‖ₑ ^ 2 ∂nuMeasure L β) ≤
      ∫⁻ θ, ‖hat (full (Auxiliary523.JE L ⋆ᵣ₊ (Auxiliary523.JE L ⋆ᵣ₊ twoPoint L β)) A D) θ / r‖ₑ ^ 2 ∂nuMeasure L β := by
  let J := Auxiliary523.JE L
  have hJ : ∑' z, J z ≠ ⊤ := by rw [Auxiliary523.tsum_JE hL]; exact ENNReal.one_ne_top
  have hτ : ∑' z, twoPoint L β z ≠ ⊤ := by rw [tsum_twoPoint]; exact (susceptibility_lt_top hβ).ne
  let H := J ⋆ᵣ₊ (J ⋆ᵣ₊ twoPoint L β)
  have hF := full_finite (conv_finite hJ (conv_finite hJ hτ)) A D
  have hc := ne_top_of_le_ne_top hF (tsum_le_tsum (contact_le_full L β A D))
  let c (f : Kernel) (z : Site) := r⁻¹ * coeff f z
  have hs (f : Kernel) (hf : ∑' z, f z ≠ ⊤) : Summable fun z => ‖c f z‖ := by
    simpa only [c, norm_mul] using (coeff_summable hf).mul_left ‖r⁻¹‖
  have hr (f : Kernel) (θ : Torus) :
      hat f θ / r = ∑' z, c f z • mFourier z θ := by
    unfold hat
    simp only [c, smul_eq_mul, mul_assoc, tsum_mul_left, div_eq_inv_mul]
  -- The coefficientwise comparison is valid after Parseval.
  simp_rw [hr]
  rw [nuMeasure, lintegral_smul_measure, lintegral_smul_measure]
  apply mul_le_mul' le_rfl
  refine (Auxiliary214.hy_forward _ (hs _ hc)).trans ((tsum_le_tsum fun z => ?_).trans
    (Auxiliary214.hy_dual _ (hs _ hF)))
  have hle := contact_le_full L β A D z
  have hfinite := ne_top_of_le_ne_top hF (le_tsum (full H A D) z)
  simp only [c, coeff, ← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  gcongr

private theorem hat_tau {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Torus) :
    hat (twoPoint L β) θ = ((chiReal L β * phi L β θ : ℝ) : ℂ) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [Complex.ofReal_mul, ← phiHat_eq_ofReal_phi]
  unfold phiHat hat
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [coeff, normalizedTwoPoint, Complex.ofReal_div, smul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hχ.ne')]

private theorem fourth_integrable {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) :=
  ((Auxiliary215.continuous_phi hb).pow 4).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Parseval and two independent shape averages give the estimate at any subcritical intensity, before
applying the square bound. -/
theorem hs_le_square {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
      ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
        markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
        ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        ∂nuMeasure L β) ≤
    ENNReal.ofReal ((∫ θ, phi L β θ ^ 4 ∂nuMeasure L β) / flowG L β ^ 4) := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hφ := fourth_integrable hβ
  let J := Auxiliary523.JE L
  let τ := twoPoint L β
  let H := J ⋆ᵣ₊ (J ⋆ᵣ₊ τ)
  let R : ℝ := flowG L β ^ 2 * chiReal L β
  let r (A D : Finset Site) : ℂ := ((R * A.card * D.card : ℝ) : ℂ)
  let V (A D : Finset Site) (θ : Torus) := ‖hat (contact L β A D) θ / r A D‖ₑ ^ 2
  let W (A D : Finset Site) (θ : Torus) := ‖hat (full H A D) θ / r A D‖ₑ ^ 2
  let M (A : Finset Site) (θ : Torus) := ‖fourierMark θ (A : Set Site)‖ₑ ^ 2
  have hJ : ∑' z, J z ≠ ⊤ := by rw [Auxiliary523.tsum_JE hL]; exact ENNReal.one_ne_top
  have hτ : ∑' z, τ z ≠ ⊤ := by rw [tsum_twoPoint]; exact (susceptibility_lt_top hβ).ne
  have hH : ∑' z, H z ≠ ⊤ := conv_finite hJ (conv_finite hJ hτ)
  have hV (A D : Finset Site) : Measurable (V A D) := by
    exact ((hat_continuous (ne_top_of_le_ne_top (full_finite hH A D)
      (tsum_le_tsum (contact_le_full L β A D)))).div_const _).eNorm.measurable.pow_const _
  have hW (A D : Finset Site) : Measurable (W A D) := by
    exact ((hat_continuous (full_finite hH A D)).div_const _).eNorm.measurable.pow_const _
  have hWeq (A D : Finset Site) (θ : Torus) :
      W A D θ = (‖hat H θ / (R : ℂ)‖ₑ ^ 2 * M A θ) * M D θ := by
    unfold W M r
    rw [hat_full hH, Auxiliary214.fourierMark_coe, Auxiliary214.fourierMark_coe]
    rw [show hat H θ * (∑ a ∈ A, mFourier a θ) * conj (∑ d ∈ D, mFourier d θ) /
        ((R * A.card * D.card : ℝ) : ℂ) =
        hat H θ / (R : ℂ) * (((A.card : ℝ) : ℂ)⁻¹ * ∑ a ∈ A, mFourier a θ) *
          conj (((D.card : ℝ) : ℂ)⁻¹ * ∑ d ∈ D, mFourier d θ) by
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_mul, div_eq_mul_inv,
        mul_inv_rev]
      push_cast
      ring]
    have hn (u : ℂ) : ‖conj u‖ₑ = ‖u‖ₑ := by
      rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
    simp only [eNorm_mul, hn, mul_pow]
  -- Exchange the two shape averages with the frequency integral.
  have hvw :
      (∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
          V A D θ)) ∂nuMeasure L β) ≤
        ∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
          W A D θ)) ∂nuMeasure L β := by
    rw [integral_average hβ _ (fun A => average_measurable hβ _ (hV A)),
      integral_average hβ _ (fun A => average_measurable hβ _ (hW A))]
    apply average_mono hβ
    intro A
    rw [integral_average hβ _ (hV A), integral_average hβ _ (hW A)]
    exact average_mono hβ fun D => integral_contact_le hβ hL A D (r A D)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hP (θ : Torus) : 0 ≤ phi L β θ := (Auxiliary265.nsq_fourierMark hβ θ).2
  have hR : 0 < R := by dsimp [R]; positivity
  -- The two independent shape averages each give one factor of the Fourier profile.
  have hpoint (θ : Torus) :
      volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D => W A D θ)) =
        (‖hat H θ / (R : ℂ)‖ₑ * ENNReal.ofReal (phi L β θ)) ^ 2 := by
    simp_rw [hWeq, average_const_mul hβ]
    have hM : volumeBiased L β (finLift fun A => M A θ) = ENNReal.ofReal (phi L β θ) :=
      average_mark hβ θ
    rw [show (fun A : Finset Site => ‖hat H θ / (R : ℂ)‖ₑ ^ 2 * M A θ *
        volumeBiased L β (finLift fun D => M D θ)) =
        (fun A => (‖hat H θ / (R : ℂ)‖ₑ ^ 2 *
          volumeBiased L β (finLift fun D => M D θ)) * M A θ) by
      funext A
      ac_rfl, average_const_mul hβ, hM, mul_pow]
    simp only [pow_two]
    ac_rfl
  have hJnorm (θ : Torus) : ‖hat J θ‖ ≤ 1 := by
    simpa only [hat, coeff, J, Auxiliary523.JE, ENNReal.toReal_ofReal (Bridge.interaction_nonneg L _)]
      using Auxiliary214.norm_Jhat_le hL θ
  have hdom (θ : Torus) : ‖hat H θ‖ ≤ chiReal L β * phi L β θ := by
    have hχφ : 0 ≤ chiReal L β * phi L β θ := mul_nonneg hχ.le (hP θ)
    rw [show H = J ⋆ᵣ₊ (J ⋆ᵣ₊ τ) by rfl, hat_conv hJ (conv_finite hJ hτ),
      hat_conv hJ hτ, hat_tau hβ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hχφ]
    calc
      _ ≤ 1 * (1 * (chiReal L β * phi L β θ)) := by gcongr <;> exact hJnorm θ
      _ = _ := by simp
  have hpw (θ : Torus) : (‖hat H θ / (R : ℂ)‖ₑ * ENNReal.ofReal (phi L β θ)) ^ 2 ≤
      ENNReal.ofReal ((flowG L β ^ 4)⁻¹ * phi L β θ ^ 4) := by
    rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      ← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hR.le),
      ← ENNReal.ofReal_pow (mul_nonneg (div_nonneg (norm_nonneg _) hR.le) (hP θ))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (chiReal L β * phi L β θ / R * phi L β θ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg (norm_nonneg _) hR.le) (hP θ))
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hdom θ) hR.le) (hP θ)) 2
      _ = _ := by dsimp [R]; field_simp
  refine le_trans (b := ∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β
    (finLift fun D => W A D θ)) ∂nuMeasure L β) ?_ ?_
  · convert hvw using 5
    simp only [V, hat, coeff, contact, r, R, Auxiliary257.markedContactKernel_one, mul_comm]
  · simp_rw [hpoint]
    refine (lintegral_mono hpw).trans_eq ?_
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ (flowG L β ^ 4)⁻¹ by positivity)]
    rw [lintegral_const_mul'' _ hφ.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hφ (Eventually.of_forall fun θ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- The order-zero cycle profiles are a projection of the profiles of any order. -/
theorem cycle_zero {Klook : ℝ} {n : ℕ} {C Cmark : ℝ} {Cform : ℕ → ℝ} {L : ℕ}
    (h : EntryCycleProfiles Klook n C Cmark Cform L) :
    EntryCycleProfiles Klook 0 C Cmark Cform L := by
  intro β hβ h1 h2
  obtain ⟨a, b, c, d, e, f, g, k⟩ := h β hβ h1 h2
  exact ⟨a, b, c, d, e, f, g, fun m hm => k m (hm.trans (Nat.zero_le _))⟩

theorem global_operator_norm_and_square_integral_alt_of_inputs
    (h_stopped_coarse_operator_profile :
      ∀ (τ : ℝ) (_hτ : 0 < τ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        open Classical in
        let err := F22.operatorProfileError L
        let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
        let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
        square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
        |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ)
    (h_alternating_cluster_kernel :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift : Shape → Site → Shape := fun A z =>
      ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let covariant := fun a : Shape → Site => ∀ A z, a (shift A z) = a A + z
    let rep := fun (a : Shape → Site) A => shift A (-a A)
    let weight := fun (a : Shape → Site) (A : Shape) =>
      (volumeBiased L β (finLift fun C =>
        if h : C.Nonempty then if rep a ⟨C, h⟩ = A then 1 else 0 else 0)).toReal
    let contact := fun (A C : Shape) =>
      ∑' u : Site, ∑' v : Site, attachWeight L A.1 u *
        (twoPointOff L β (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v
    let kernel := fun (A C : Shape) =>
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ *
        ∑' z : Site, mFourier z θ * (contact A (shift C z) : ℂ)
    let l2 := fun a (f : Shape → ℂ) => Summable (fun A => weight a A * ‖f A‖ ^ 2)
    let inner := fun a (f g : Shape → ℂ) => ∑' A, (weight a A : ℂ) * conj (f A) * g A
    let B := fun a (f : Shape → ℂ) A => ∑' C, (weight a C : ℂ) * kernel A C * f C
    let X := fun A : Shape => fourierMark θ (A.1 : Set Site)
    let u := fun A => X A / (Real.sqrt (phi L β θ) : ℂ)
    let project := fun a f A => u A * inner a u f
    (∀ A C, (∀ x : Site, Summable (fun y => attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y)) ∧
      Summable (fun x : Site => ∑' y : Site, attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) ∧
      Summable (fun z : Site => mFourier z θ * (contact A (shift C z) : ℂ))) ∧
    (∀ a, covariant a →
      Summable (weight a) ∧ (∑' A, weight a A) = 1 ∧ l2 a u ∧ inner a u u = 1 ∧
      (∀ f, l2 a f → l2 a (B a f) ∧
        ∀ A, Summable (fun C => (weight a C : ℂ) * kernel A C * f C)) ∧
      (∃ M > (0 : ℝ), ∀ f, l2 a f →
        (∑' A, weight a A * ‖B a f A‖ ^ 2) ≤ M * ∑' A, weight a A * ‖f A‖ ^ 2) ∧
      (∀ f g, l2 a f → l2 a g →
        Summable (fun A => (weight a A : ℂ) * conj (f A) * B a g A) ∧
        Summable (fun A => (weight a A : ℂ) * conj (B a f A) * g A) ∧
        inner a f (B a g) = inner a (B a f) g) ∧
      ∀ f, l2 a f →
        Summable (fun A => (weight a A : ℂ) * conj (u A) * f A) ∧
        l2 a (project a f) ∧ inner a u (f - project a f) = 0) ∧
    ∀ a b, covariant a → covariant b →
      let U := fun (f : Shape → ℂ) A => mFourier (a A) θ * f (rep a A)
      let V := fun (g : Shape → ℂ) A => mFourier (b A) θ * g (rep b A)
      (∀ A, rep a A = A → weight b (rep b A) = weight a A) ∧
      (∀ f A, rep a A = A → V (U f) A = f A) ∧
      (∀ g A, rep b A = A → U (V g) A = g A) ∧
      ∀ f, l2 a f → l2 b (U f) ∧ inner b (U f) (U f) = inner a f f ∧
        (∀ A, rep b A = A → B b (U f) A = U (B a f) A))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ k, op β k (B β) ≤ 33 / 32) ∧
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4) := by

  have _h_unused := h_alternating_cluster_kernel
  refine ⟨1, one_pos, ?_⟩
  intro τe hτe hτe1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨N, hN⟩ := h_stopped_coarse_operator_profile (1 / 32) (by norm_num)
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨No, hNo⟩ := stopped_norm δ M c₀ K K' hc₀ hc₀₁
  refine ⟨(1 + 1 / 32) * continuumC4, by unfold continuumC4; positivity,
    max 1 (max N No), ?_⟩
  intro L hL T hS β hβ hentry hT
  have hL1 : 1 ≤ L := by omega
  have hβ0 := NNReal.coe_pos.mp (Auxiliary501.pos_of_entry hL1
    ((half_le_self (sq_nonneg (entryR L))).trans hentry) (NNReal.coe_nonneg β))
  obtain ⟨hH, _, _, _, ho, _, _, hc⟩ := hS
  obtain ⟨_, _, hratio, _⟩ := hN L (by omega) T hH ho (cycle_zero hc) β hβ hentry hT
  refine ⟨fun k => hNo L (by omega) T hH β hβ hentry hT k, ?_⟩
  exact (hs_le_square hL1 hβ).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (square_integral_bound hL1 hβ0 hβ hratio).2 (by positivity)))

end Auxiliary2974.GlobalOperatorNormAndSquareIntegral

end Z6
