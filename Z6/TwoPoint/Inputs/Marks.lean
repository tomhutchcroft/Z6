module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Assembly.PhiBounds
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.TwoPoint.Inputs.Lattice
import Z6.TwoPoint.Inputs.Clock

/-!
# Fourier marks
The transforms of `q` and `σ` are real, the volume times the mark is a test function for `tp:stops` (d), and the variance of the
contact operator bounds its distance to a multiple of the mark.
-/

public section
open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6.TwoPoint.Inputs

variable {L : ℕ} {β : ℝ≥0}

/-- Source: `eq:tp-inner` (second and third identities) and the test function of `tp:profiles`. -/
theorem substMark_test (hL : 1 ≤ L) (hb : Subcritical L β) (θ : UnitAddTorus (Fin 6)) :
    IsCovariant θ (substMark L β θ) ∧
    (∀ A : Finset Pt, A.Nonempty →
      max ‖substMark L β θ A‖ ‖substMark L β θ A‖ ≤ 1 + normalizedVolume L β A ^ 1) ∧
    clusterInner L β (substMark L β θ) (fourierMark θ) = markedKernelHat L β θ ∧
    clusterInner L β (fourierMark θ) (substMark L β θ) = markedKernelHat L β θ := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA x
    simp only [substMark]
    rw [Auxiliary265.isCovariant_fourierMark θ A hA x]
    simp only [normalizedVolume, Set.encard_vadd_set]
    ring
  · intro A _
    have hz : 1 ≤ zetaReal L β := one_le_zetaReal (ofReal_lt_critical hb)
    have hZ : 0 ≤ normalizedVolume L β A :=
      div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hz)
    rw [max_self, pow_one, substMark, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ]
    exact (mul_le_of_le_one_right hZ (Auxiliary265.norm_fourierMark_le θ A)).trans
      (le_add_of_nonneg_left zero_le_one)
  · have hq := (mark_residual_and_kernel_identities hL hb θ).2.2.2.2.1
    rw [hq, ← volumeBiasedComplex_ofReal]
    constructor
    · unfold clusterInner
      congr 1
      funext _ A
      simp only [substMark]
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
      push_cast
      rfl
    · unfold clusterInner
      congr 1
      funext _ A
      simp only [substMark]
      rw [mul_left_comm, Complex.conj_mul']
      push_cast
      rfl

theorem markedKernel_nonneg (x : Pt) : 0 ≤ markedKernel L β x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem hat_real (hL : 1 ≤ L) (hb : Subcritical L β) (θ : UnitAddTorus (Fin 6)) :
    markedKernelHat L β θ = ((markedKernelHat L β θ).re : ℂ) := by
  rw [(mark_residual_and_kernel_identities hL hb θ).2.2.2.2.1, Complex.ofReal_re]

theorem hat_le_one (hL : 1 ≤ L) (hb : Subcritical L β) (θ : UnitAddTorus (Fin 6)) :
    |(markedKernelHat L β θ).re| ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, h1, -, -, -, h2⟩ := mark_residual_and_kernel_identities hL hb θ
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← h2]
  refine tsum_of_norm_bounded h1.hasSum fun x => ?_
  rw [norm_smul, norm_char, mul_one, Complex.norm_real, Real.norm_of_nonneg (markedKernel_nonneg x)]

/-- Source: `tp:profiles`, step 2: the marked energy is the scaled square sum. -/
theorem square_sum (hL : 1 ≤ L) (hb : Subcritical L β) :
    corrLength L β ^ 6 * ∑' u, markedKernel L β u ^ 2 = markedSquareIntegral L β := by
  obtain ⟨-, -, -, -, -, -, h1, -, -, -, -⟩ := mark_residual_and_kernel_identities hL hb 0
  have h := parseval (markedKernel L β) h1.abs
  rw [markedSquareIntegral, nuMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (corrLength_nonneg L β) 6), smul_eq_mul, ← h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  change ‖markedKernelHat L β θ‖ ^ 2 = _
  rw [hat_real hL hb θ, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem sigmaLaw_neg (x : Pt) : sigmaLaw L β (-x) = sigmaLaw L β x := by
  simp only [sigmaLaw, twoPoint_neg]

theorem sigmaHat_real (θ : UnitAddTorus (Fin 6)) :
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ) =
      ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  rw [Complex.conj_tsum]
  have h (x : Pt) : conj ((sigmaLaw L β x : ℂ) • mFourier x θ) =
      (sigmaLaw L β (-x) : ℂ) • mFourier (-x) θ := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, mFourier_neg, sigmaLaw_neg]
  simp_rw [h]
  exact (Equiv.neg Pt).tsum_eq fun x => (sigmaLaw L β x : ℂ) • mFourier x θ

theorem phi_pos (hL : 1 ≤ L) (hb : Subcritical L β) (θ : UnitAddTorus (Fin 6)) :
    0 < phi L β θ ∧ phi L β θ ≤ 1 :=
  have h := phi_bounds hL hb θ
  ⟨h.2.2.1.trans_le h.2.2.2, h.2.1⟩

/-- The Rayleigh quotient is `r_k = a_k φ_k`. -/
theorem rayleigh_eq (hL : 1 ≤ L) (hb : Subcritical L β) (θ : UnitAddTorus (Fin 6)) :
    markRayleigh L β θ = (((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re / phi L β θ ^ 2 *
      phi L β θ : ℝ) : ℂ) := by
  have h := (phi_pos hL hb θ).1
  obtain ⟨-, h1, h2⟩ := sigma_transform_eq_rayleigh hb θ
  have h0 : (phi L β θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
  refine mul_right_cancel₀ h0 ?_
  rw [← h2, ← h1, sigmaHat_real, ← Complex.ofReal_mul]
  congr 1
  rw [Complex.ofReal_re]
  field_simp

/-- Source: `tp:profiles`, step 1: Cauchy–Schwarz on the residual variance. -/
theorem residual_bound (hb : Subcritical L β) (θ : UnitAddTorus (Fin 6)) {d : ℝ} (z : ℂ)
    (h : markVariance L β θ ≤ ENNReal.ofReal d) :
    volumeBiasedReal L β (fun A => ‖contactOperator L β (fourierMark θ) A - z * fourierMark θ A‖) ≤
      Real.sqrt d + ‖markRayleigh L β θ - z‖ := by
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hb _ fun _ => norm_nonneg _]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (norm_nonneg _)]
  have hχ0 : susceptibility L β ≠ 0 := Auxiliary265.susceptibility_ne_zero' L β
  have hχ := (susceptibility_lt_top hb).ne
  have hcs := Auxiliary265.lintegral_cs hb (fun K => (‖markResidual L β θ K‖₊ : ℝ≥0∞)) fun _ => 1
  rw [volumeBiased, ENNReal.div_le_iff hχ0 hχ]
  set r := ‖markRayleigh L β θ - z‖ with hr
  calc
    _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ((‖markResidual L β θ (cluster ω 0)‖₊ : ℝ≥0∞) * 1) +
          ENNReal.ofReal r * ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β := by
        refine lintegral_mono fun ω => ?_
        rw [mul_one, mul_comm (ENNReal.ofReal r), ← mul_add]
        refine mul_le_mul_right ?_ _
        have e : (‖markResidual L β θ (cluster ω 0)‖₊ : ℝ≥0∞) =
            ENNReal.ofReal ‖markResidual L β θ (cluster ω 0)‖ := by
          rw [ofReal_norm]; rfl
        rw [e, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e2 : contactOperator L β (fourierMark θ) (cluster ω 0) - z *
          fourierMark θ (cluster ω 0) =
            markResidual L β θ (cluster ω 0) +
              (markRayleigh L β θ - z) * fourierMark θ (cluster ω 0) := by
          rw [markResidual]; ring
        rw [e2]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ _)
    _ = (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
          ((‖markResidual L β θ (cluster ω 0)‖₊ : ℝ≥0∞) * 1) ∂percolationMeasure L β) +
          ENNReal.ofReal r * susceptibility L β := by
        rw [lintegral_add_right _ (measurable_encard_cluster.const_mul _),
          lintegral_const_mul _ measurable_encard_cluster]
        rfl
    _ ≤ _ := by
        rw [add_mul]
        refine add_le_add (hcs.trans ?_) le_rfl
        refine mul_le_mul_left ?_ _
        simp only [one_pow, Auxiliary265.volumeBiased_one hb, ENNReal.one_rpow, mul_one]
        rw [Real.sqrt_eq_rpow]
        refine (ENNReal.rpow_le_rpow h (by norm_num)).trans ?_
        rcases le_total 0 d with hd | hd
        · rw [ENNReal.ofReal_rpow_of_nonneg hd (by norm_num)]
        · rw [ENNReal.ofReal_of_nonpos hd, ENNReal.zero_rpow_of_pos (by norm_num)]
          exact zero_le

end Z6.TwoPoint.Inputs
end
