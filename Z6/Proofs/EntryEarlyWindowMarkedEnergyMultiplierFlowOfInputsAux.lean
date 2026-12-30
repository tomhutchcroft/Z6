module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.External.Russo
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.MarkedFourierEnvelopeOfContractionAux
import Z6.Assembly.MarkResidualAndKernelIdentities

/-!
# The per-frequency marked-kernel equation at a positive subcritical intensity

No entry history is used: the only hypothesis beyond subcriticality is `0 < β`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2614

open Auxiliary2965 (Site Config size measurable_size)

private abbrev Freq := UnitAddTorus (Fin 6)

private theorem mark_norm_le (θ : Freq) (A : Set Site) : ‖fourierMark θ A‖ ≤ 1 := by
  by_cases hA : A.Finite
  · exact Auxiliary2966.norm_fourierMark_le_one θ A hA
  · simp [fourierMark, Set.encard_eq_top_iff.mpr hA]

private noncomputable def biasedCross (L : ℕ) (β : ℝ≥0) (θ : Freq) : ℂ :=
  volumeBiasedComplex L β (fun _ A => ((size A).toReal / zetaReal L β : ℝ) *
    conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)

private theorem weighted_integrable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (H : Set Site → ℂ) (C : ℝ)
    (hH : ∀ A, ‖H A‖ ≤ C) :
    Integrable (fun ω => (((size (cluster ω 0)).toReal * normalizedVolume L β (cluster ω 0) : ℝ) : ℂ) *
      H (cluster ω 0)) (percolationMeasure L β) := by
  let F (A : Set Site) := (((size A).toReal * normalizedVolume L β A : ℝ) : ℂ) * H A
  have hm : AEStronglyMeasurable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
    apply ((Auxiliary52.meas_finLift (fun A => F A)).comp (Bridge.measurable_cluster 0)).aestronglyMeasurable.congr
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    obtain ⟨A, hA⟩ := (hf 0).exists_finset_coe
    simp only [← hA, finLift_coe, Function.comp_apply]
  have hI := integrable_toReal_of_lintegral_ne_top ((measurable_size 0).pow_const 2).aemeasurable
    (volumeMoment_lt_top hβ 2).ne
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  refine ((hI.div_const (zetaReal L β)).mul_const C).mono' hm (ae_of_all _ fun ω => ?_)
  change ‖F (cluster ω 0)‖ ≤ _
  dsimp only [F, normalizedVolume]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ENNReal.toReal_pow]
  change (size (cluster ω 0)).toReal * ((size (cluster ω 0)).toReal / zetaReal L β) * _ ≤ _
  rw [mul_div_assoc', ← pow_two]
  exact mul_le_mul_of_nonneg_left (hH _) (by positivity)

private theorem residual_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    (volumeBiasedComplex L β (fun _ A => ((size A).toReal / zetaReal L β : ℝ) *
      conj (fourierMark θ A) * markResidual L β θ A)).re =
      (biasedCross L β θ).re - (markRayleigh L β θ).re *
        volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
  let X := fourierMark θ
  let T := contactOperator L β X
  let r := markRayleigh L β θ
  let W (ω : Config) : ℂ := ((size (cluster ω 0)).toReal * normalizedVolume L β (cluster ω 0) : ℝ)
  let U (ω : Config) := W ω * (conj (X (cluster ω 0)) * T (cluster ω 0))
  let V (ω : Config) := W ω * (conj (X (cluster ω 0)) * X (cluster ω 0))
  have hu : Integrable U (percolationMeasure L β) :=
    weighted_integrable hβ (fun A => conj (X A) * T A) (flowG L β)⁻¹ fun A => by
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mark_norm_le θ A)).trans
        (Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ A)
  have hv : Integrable V (percolationMeasure L β) :=
    weighted_integrable hβ (fun A => conj (X A) * X A) 1 fun A => by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [mark_norm_le θ A, norm_nonneg (X A)]
  have he (ω : Config) : (↑(size (cluster ω 0)).toReal : ℂ) *
      (((size (cluster ω 0)).toReal / zetaReal L β : ℝ) * conj (X (cluster ω 0)) *
        markResidual L β θ (cluster ω 0)) = U ω - r * V ω := by
    simp only [U, V, W, r, T, X, markResidual, size, normalizedVolume, Complex.ofReal_mul]
    ring
  have hV : (∫ ω, V ω ∂percolationMeasure L β) / (chiReal L β : ℂ) =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) := by
    rw [volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [V, W, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  have hU : (∫ ω, U ω ∂percolationMeasure L β) / (chiReal L β : ℂ) = biasedCross L β θ := by
    unfold biasedCross volumeBiasedComplex
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [U, W, T, X, size, normalizedVolume, Complex.ofReal_mul]
    ring
  unfold volumeBiasedComplex
  rw [integral_congr_ae (Eventually.of_forall he), integral_sub hu (hv.const_mul r),
    integral_const_mul, sub_div, mul_div_assoc, hU, hV, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-! ### The per-frequency equation at a positive subcritical intensity -/

/-- The volume-marked kernel equation `d_t q̂ = -(2 + γ_V) q̂ + c + 2 Re b` at one frequency, at every
positive subcritical intensity, with no entry history. -/
theorem q_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ0 : 0 < (β : ℝ)) (θ : UnitAddTorus (Fin 6)) :
    DifferentiableAt ℝ (fun x : ℝ => (markedKernelHat L x.toNNReal θ).re) β ∧
    timeDeriv L (fun x : ℝ => (markedKernelHat L x.toNNReal θ).re) β =
      -(2 + vRate L β) * (markedKernelHat L (β : ℝ).toNNReal θ).re +
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2) +
      2 * (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) *
          contactOperator L β (fourierMark θ) A)).re := by
  have hid : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L →
      markedKernelHat L x θ =
        (volumeBiasedReal L x (fun A => normalizedVolume L x A * ‖fourierMark θ A‖ ^ 2) : ℂ) :=
    fun x hx => (mark_residual_and_kernel_identities hL hx θ).2.2.2.2.1
  have hi := (mark_residual_and_kernel_identities hL hβ θ).2.2.2.1
  obtain ⟨hd, hres⟩ := Auxiliary1002.early_flow hL hβ hβ0 θ hid hi
  refine ⟨hd, ?_⟩
  have hr := residual_eq hL hβ θ
  simp only [Complex.ofReal_div, size] at hr
  have hW : (markedKernelHat L (β : ℝ).toNNReal θ).re =
      volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
    rw [Real.toNNReal_coe, hid β hβ, Complex.ofReal_re]
  have hb : (volumeBiasedComplex L β (fun _ A =>
      ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) *
        contactOperator L β (fourierMark θ) A)).re = (biasedCross L β θ).re := by
    simp only [biasedCross, Complex.ofReal_div, size]
  rw [hr, ← hW] at hres
  rw [hb]
  linear_combination hres

end Auxiliary2614

end Z6
