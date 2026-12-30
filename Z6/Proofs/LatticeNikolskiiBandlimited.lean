module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint

/-! # Lattice Nikolskii bound for the refined exploration estimate -/

public section

noncomputable section

open MeasureTheory UnitAddTorus Filter Set Metric
open scoped NNReal ENNReal Topology ComplexConjugate Convolution

namespace Z6.Auxiliary2981

-- Use the same Haar probability measure as the multivariate Fourier coefficients.
local instance aux28_circleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance aux28_circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance aux28_circleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev aux28_torus := UnitAddTorus (Fin 6)
private abbrev aux28_lattice := Fin 6 → ℤ

private lemma aux28_char_norm (x : aux28_lattice) (θ : aux28_torus) :
    ‖mFourier x θ‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

private lemma aux28_norm_le_freq (θ : aux28_torus) :
    ‖θ‖ ≤ Real.sqrt (∑ i, ‖θ i‖ ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
  calc
    ‖θ i‖ = Real.sqrt (‖θ i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖θ j‖) (Finset.mem_univ i))

private lemma aux28_volume_ball (r : ℝ) (hr : 0 ≤ r) (hr' : 2 * r ≤ 1) :
    (volume : Measure aux28_torus).real (closedBall 0 r) = (2 * r) ^ 6 := by
  have hc : (volume : Measure UnitAddCircle) (closedBall 0 r) = ENNReal.ofReal (2 * r) := by
    have hv : @volume UnitAddCircle (AddCircle.measureSpace 1) =
        (volume : Measure UnitAddCircle) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      rfl
    rw [← hv, AddCircle.volume_closedBall, min_eq_right hr']
  rw [measureReal_def, volume_pi_closedBall _ hr]
  simp only [Pi.zero_apply, hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg zero_le_two hr)]

private noncomputable def aux28_indicator (r : ℝ) : aux28_torus → ℂ :=
  (closedBall (0 : aux28_torus) r).indicator 1

private lemma aux28_indicator_integrable (r : ℝ) : Integrable (aux28_indicator r) volume :=
  (integrable_const (1 : ℂ)).indicator measurableSet_closedBall

private lemma aux28_coeff_indicator_bound (r : ℝ) (x : aux28_lattice) :
    ‖mFourierCoeff (aux28_indicator r) x‖ ≤
      (volume : Measure aux28_torus).real (closedBall 0 r) := by
  have heq : (fun θ : aux28_torus ↦ mFourier (-x) θ • aux28_indicator r θ) =
      (closedBall (0 : aux28_torus) r).indicator (mFourier (-x)) := by
    funext θ
    by_cases hθ : θ ∈ closedBall (0 : aux28_torus) r <;> simp [aux28_indicator, hθ, smul_eq_mul]
  rw [mFourierCoeff, heq, integral_indicator measurableSet_closedBall]
  simpa only [one_mul] using
    (norm_setIntegral_le_of_norm_le_const (μ := volume) (C := 1) (f := mFourier (-x))
      (measure_lt_top _ (closedBall (0 : aux28_torus) r)) (fun θ _ ↦ (aux28_char_norm (-x) θ).le))

private lemma aux28_coeff_indicator_sq (r : ℝ) :
    HasSum (fun x : aux28_lattice ↦ ‖mFourierCoeff (aux28_indicator r) x‖ ^ 2)
      ((volume : Measure aux28_torus).real (closedBall 0 r)) := by
  have hm : MemLp (aux28_indicator r) 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℂ)
      (Or.inr (measure_lt_top _ _).ne)
  have hc (x : aux28_lattice) :
      mFourierCoeff (hm.toLp (aux28_indicator r)) x = mFourierCoeff (aux28_indicator r) x :=
    integral_congr_ae (ae_eq_rfl.smul hm.coeFn_toLp)
  have hi : (∫ θ, ‖hm.toLp (aux28_indicator r) θ‖ ^ 2) =
      (volume : Measure aux28_torus).real (closedBall 0 r) := by
    calc
      _ = ∫ θ, ‖aux28_indicator r θ‖ ^ 2 :=
        integral_congr_ae (hm.coeFn_toLp.mono fun _ heq ↦ by rw [heq])
      _ = _ := by
        have heq : (fun θ ↦ ‖aux28_indicator r θ‖ ^ 2) =
            (closedBall (0 : aux28_torus) r).indicator (1 : aux28_torus → ℝ) := by
          funext θ
          by_cases hθ : θ ∈ closedBall (0 : aux28_torus) r <;> simp [aux28_indicator, hθ]
        rw [heq, integral_indicator_one measurableSet_closedBall]
  simpa only [hc, hi] using hasSum_sq_mFourierCoeff (hm.toLp (aux28_indicator r))

private noncomputable def aux28_conv (f h : aux28_torus → ℂ) : aux28_torus → ℂ :=
  convolution f h (ContinuousLinearMap.mul ℂ ℂ) volume

private lemma aux28_coeff_conv {f h : aux28_torus → ℂ}
    (hf : Integrable f volume) (hh : Integrable h volume) (x : aux28_lattice) :
    mFourierCoeff (aux28_conv f h) x = mFourierCoeff f x * mFourierCoeff h x := by
  let e := mFourier (-x)
  have hi (u : aux28_torus → ℂ) (hu : Integrable u volume) :
      Integrable (fun θ ↦ e θ * u θ) volume := by
    refine hu.bdd_mul e.continuous.aestronglyMeasurable (c := 1) ?_
    exact ae_of_all _ fun θ ↦ (aux28_char_norm (-x) θ).le
  have heq (θ : aux28_torus) :
      e θ * aux28_conv f h θ = aux28_conv (fun t ↦ e t * f t) (fun t ↦ e t * h t) θ := by
    simp only [aux28_conv, convolution_def, ContinuousLinearMap.mul_apply', ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun t ↦ ?_
    have he : e θ = e t * e (θ - t) := by
      have ht : t + (θ - t) = θ := by abel
      simpa only [ht, e] using (show mFourier (-x) (t + (θ - t)) =
        mFourier (-x) t * mFourier (-x) (θ - t) from by
          simp only [mFourier, Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add,
            Circle.coe_mul, ContinuousMap.coe_mk, Finset.prod_mul_distrib])
    rw [he]
    ring
  simp only [mFourierCoeff, smul_eq_mul]
  calc
    (∫ θ, e θ * aux28_conv f h θ) =
        ∫ θ, aux28_conv (fun t ↦ e t * f t) (fun t ↦ e t * h t) θ :=
      integral_congr_ae (ae_of_all _ heq)
    _ = _ := integral_convolution (ContinuousLinearMap.mul ℂ ℂ) (hi f hf) (hi h hh)

-- Normalizing the convolution of the two cube indicators gives a plateau on the inner cube.
private lemma aux28_cutoff (s : ℝ) (hs : 0 < s) (hs' : 4 * s ≤ 1) :
    ∃ H : aux28_torus → ℂ, Integrable H volume ∧
      (∀ θ, ‖θ‖ ≤ s → H θ = 1) ∧
      (∑' x : aux28_lattice, ‖mFourierCoeff H x‖ₑ) ≤ 27 ∧
      (∀ x : aux28_lattice, ‖mFourierCoeff H x‖ ≤ (3 * s) ^ 6) := by
  let a : ℝ := s ^ 6
  let b : ℝ := (3 * s) ^ 6
  have ha : 0 < a := by positivity
  have hb : b = 729 * a := by dsimp [a, b]; ring
  have hvola : (volume : Measure aux28_torus).real (closedBall 0 (s / 2)) = a := by
    rw [aux28_volume_ball (s / 2) (by positivity) (by linarith)]
    congr 1
    ring
  have hvolb : (volume : Measure aux28_torus).real (closedBall 0 (3 * s / 2)) = b := by
    rw [aux28_volume_ball (3 * s / 2) (by positivity) (by linarith)]
    congr 1
    ring
  let H₀ := aux28_conv (aux28_indicator (s / 2)) (aux28_indicator (3 * s / 2))
  let H : aux28_torus → ℂ := fun θ ↦ (a : ℂ)⁻¹ * H₀ θ
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hcoeff (x : aux28_lattice) :
      ‖mFourierCoeff H x‖ =
        a⁻¹ * (‖mFourierCoeff (aux28_indicator (s / 2)) x‖ *
          ‖mFourierCoeff (aux28_indicator (3 * s / 2)) x‖) := by
    have hv : mFourierCoeff H x = (a : ℂ)⁻¹ * mFourierCoeff H₀ x := by
      simp only [mFourierCoeff, H, smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hv, aux28_coeff_conv (aux28_indicator_integrable (s / 2))
      (aux28_indicator_integrable (3 * s / 2))]
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine ⟨H, ((aux28_indicator_integrable (s / 2)).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (aux28_indicator_integrable (3 * s / 2))).const_mul _, ?_, ?_, ?_⟩
  · intro θ hθ
    have hv : H₀ θ = (a : ℂ) := by
      calc
        H₀ θ = ∫ t, aux28_indicator (s / 2) t := by
          simp only [H₀, aux28_conv, convolution_def, ContinuousLinearMap.mul_apply']
          apply integral_congr_ae
          refine ae_of_all _ fun t ↦ ?_
          by_cases ht : t ∈ closedBall (0 : aux28_torus) (s / 2)
          · have ht' : ‖t‖ ≤ s / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
            have hsub : θ - t ∈ closedBall (0 : aux28_torus) (3 * s / 2) := by
              simp only [Metric.mem_closedBall, dist_zero_right]
              exact (norm_sub_le _ _).trans (by linarith)
            simp [aux28_indicator, ht, hsub]
          · simp [aux28_indicator, ht]
        _ = (a : ℂ) := by
          change (∫ t, (closedBall (0 : aux28_torus) (s / 2)).indicator (fun _ ↦ (1 : ℂ)) t) = _
          rw [integral_indicator_const _ measurableSet_closedBall, hvola]
          simp
    exact show (a : ℂ)⁻¹ * H₀ θ = 1 by rw [hv, inv_mul_cancel₀ haC]
  · -- Parseval and the scaled inequality 2uv ≤ 27u² + v²/27 bound the ℓ¹ norm.
    let u : aux28_lattice → ℝ := fun x ↦ ‖mFourierCoeff (aux28_indicator (s / 2)) x‖
    let v : aux28_lattice → ℝ := fun x ↦ ‖mFourierCoeff (aux28_indicator (3 * s / 2)) x‖
    have hu : HasSum (fun x ↦ u x ^ 2) a := hvola ▸ aux28_coeff_indicator_sq (s / 2)
    have hv : HasSum (fun x ↦ v x ^ 2) b := hvolb ▸ aux28_coeff_indicator_sq (3 * s / 2)
    let bound : aux28_lattice → ℝ := fun x ↦ (27 * u x ^ 2 + 27⁻¹ * v x ^ 2) / 2
    have hsBound : HasSum bound ((27 * a + 27⁻¹ * b) / 2) :=
      ((hu.mul_left 27).add (hv.mul_left 27⁻¹)).div_const 2
    have hle (x : aux28_lattice) : u x * v x ≤ bound x := by
      dsimp [bound]
      nlinarith [sq_nonneg (27 * u x - v x)]
    have hsNorm : Summable (fun x : aux28_lattice ↦ ‖mFourierCoeff H x‖) := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
        (hsBound.summable.mul_left a⁻¹)
      exact (hcoeff x).trans_le (mul_le_mul_of_nonneg_left (hle x) (by positivity))
    have hsum : (∑' x : aux28_lattice, ‖mFourierCoeff H x‖) ≤ 27 := by
      calc
        _ ≤ ∑' x, a⁻¹ * bound x :=
          hsNorm.tsum_le_tsum (fun x ↦
            (hcoeff x).trans_le (mul_le_mul_of_nonneg_left (hle x) (by positivity)))
            (hsBound.summable.mul_left a⁻¹)
        _ = 27 := by
          rw [(hsBound.mul_left a⁻¹).tsum_eq, hb]
          field_simp
          ring
    simpa only [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsNorm,
      ofReal_norm, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hsum
  · intro x
    have hu := aux28_coeff_indicator_bound (s / 2) x
    have hv := aux28_coeff_indicator_bound (3 * s / 2) x
    rw [hvola] at hu
    rw [hvolb] at hv
    calc
      ‖mFourierCoeff H x‖ = _ := hcoeff x
      _ ≤ a⁻¹ * (a * b) := by gcongr
      _ = b := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private lemma aux28_coeff_mul_series (a : aux28_lattice → ℂ) (ha : Summable fun y ↦ ‖a y‖)
    {H : aux28_torus → ℂ} (hH : Integrable H volume) (x : aux28_lattice) :
    mFourierCoeff (fun θ ↦ H θ * ∑' y, a y * mFourier y θ) x =
      ∑' y, a y * mFourierCoeff H (x - y) := by
  let F (y : aux28_lattice) (θ : aux28_torus) := a y * (mFourier (-(x - y)) θ * H θ)
  have hF (y : aux28_lattice) : Integrable (F y) volume :=
    (hH.bdd_mul (mFourier (-(x - y))).continuous.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ (aux28_char_norm (-(x - y)) θ).le)).const_mul _
  have hnorm : Summable fun y ↦ ∫ θ, ‖F y θ‖ := by
    simpa only [F, norm_mul, aux28_char_norm, one_mul, integral_const_mul] using
      ha.mul_right (∫ θ, ‖H θ‖)
  calc
    _ = ∫ θ, ∑' y, F y θ := by
      rw [mFourierCoeff]
      apply integral_congr_ae
      refine ae_of_all _ fun θ ↦ ?_
      simp only [smul_eq_mul, ← mul_assoc, ← tsum_mul_left]
      apply tsum_congr
      intro y
      have he : mFourier (-(x - y)) θ = mFourier y θ * mFourier (-x) θ := by
        rw [neg_sub, sub_eq_add_neg, mFourier_add]
      dsimp only [F]
      rw [he]
      ring
    _ = ∑' y, ∫ θ, F y θ := (integral_tsum_of_summable_integral_norm hF hnorm).symm
    _ = _ := by simp only [F, mFourierCoeff, integral_const_mul, smul_eq_mul]

private lemma aux28_coeff_one (x y : aux28_lattice) :
    mFourierCoeff (fun _ ↦ (1 : ℂ)) (x - y) = if x = y then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 6))) x y
  rw [mFourierLp, mFourierLp, ContinuousMap.inner_toLp] at h
  rw [← h, mFourierCoeff]
  apply integral_congr_ae
  refine ae_of_all _ fun θ ↦ ?_
  change mFourier (-(x - y)) θ • (1 : ℂ) = mFourier y θ * conj (mFourier x θ)
  rw [neg_sub, sub_eq_add_neg, mFourier_add, mFourier_neg, smul_eq_mul, mul_one]

private lemma aux28_reproduce (a : aux28_lattice → ℂ) (ha : Summable fun y ↦ ‖a y‖)
    {H : aux28_torus → ℂ} (hH : Integrable H volume)
    (hfix : ∀ θ, H θ * (∑' y, a y * mFourier y θ) = ∑' y, a y * mFourier y θ)
    (x : aux28_lattice) :
    a x = ∑' y, a y * mFourierCoeff H (x - y) := by
  classical
  have h := aux28_coeff_mul_series a ha (H := fun _ ↦ 1) (integrable_const (1 : ℂ)) x
  simp only [one_mul, aux28_coeff_one] at h
  rw [tsum_eq_single x (fun y hy ↦ by simp [Ne.symm hy])] at h
  simpa only [hfix, h, ite_true, mul_one] using aux28_coeff_mul_series a ha hH x

-- The ℓ¹ and pointwise bounds on the kernel give the weighted Hölder estimate, including p = 1.
private lemma aux28_weighted (p : ℝ) (hp : 1 ≤ p) (f w : aux28_lattice → ℝ≥0∞)
    (B : ℝ≥0∞) (hB : ∀ x, w x ≤ B) (hw : ∑' x, w x ≤ 27) :
    ∑' x, w x * f x ≤ 27 * B ^ p⁻¹ * (∑' x, f x ^ p) ^ p⁻¹ := by
  have hp' : 0 ≤ p⁻¹ := by positivity
  have hre : (27 : ℝ≥0∞) ^ (1 - p⁻¹) ≤ 27 := by
    calc
      _ ≤ (27 : ℝ≥0∞) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := ENNReal.rpow_one _
  have hnonneg : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ (ENNReal.inner_le_weight_mul_Lp_of_nonneg S hp w f).trans ?_
  have hmass : ∑ x ∈ S, w x ≤ 27 :=
    (sum_le_tsum S).trans hw
  have hnorm : ∑ x ∈ S, w x * f x ^ p ≤ B * ∑' x, f x ^ p := by
    calc
      _ ≤ ∑ x ∈ S, B * f x ^ p :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul' (hB x) le_rfl
      _ = B * ∑ x ∈ S, f x ^ p := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul' le_rfl (sum_le_tsum S)
  calc
    _ ≤ (27 : ℝ≥0∞) ^ (1 - p⁻¹) * (B * ∑' x, f x ^ p) ^ p⁻¹ :=
      mul_le_mul' (ENNReal.rpow_le_rpow hmass hnonneg) (ENNReal.rpow_le_rpow hnorm hp')
    _ ≤ _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ← mul_assoc]
      gcongr

private lemma aux28_count_sup (g : aux28_lattice → ℝ≥0∞) :
    eLpNorm g ⊤ Measure.count = ⨆ x, g x := by
  rw [eLpNorm_exponent_top StronglyMeasurable.of_discrete.aestronglyMeasurable,
    eLpNormEssSup_count]
  rfl

private lemma aux28_count_p (p : ℝ) (hp : 0 < p) (g : aux28_lattice → ℝ≥0∞) :
    eLpNorm g (ENNReal.ofReal p) Measure.count = (∑' x, g x ^ p) ^ p⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top StronglyMeasurable.of_discrete.aestronglyMeasurable,
    lintegral_count, ENNReal.toReal_ofReal hp.le, one_div]
  rfl

private lemma aux28_count_summable (g : aux28_lattice → ℝ≥0∞)
    (hg : eLpNorm g 1 Measure.count < ⊤) :
    (∀ x, g x ≠ ⊤) ∧ Summable (fun x ↦ ‖((g x).toReal : ℂ)‖) := by
  have hfin (x : aux28_lattice) : g x ≠ ⊤ := by
    exact ne_of_lt ((eNorm_le_eLpNorm_count g x one_ne_zero).trans_lt hg)
  refine ⟨hfin, hasFiniteIntegral_count_iff.mp ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm AEStronglyMeasurable.of_discrete] at hg
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    fun x ↦ ENNReal.ofReal_toReal (hfin x)]
  exact hg

private lemma aux28_bound_of_cutoff (p : ℝ) (hp : 1 ≤ p) (g : aux28_lattice → ℝ≥0∞)
    (hg : eLpNorm g 1 Measure.count < ⊤)
    {H : aux28_torus → ℂ} (hH : Integrable H volume)
    (hfix : ∀ θ, H θ * (∑' y : aux28_lattice, ((g y).toReal : ℂ) * mFourier y θ) =
      ∑' y : aux28_lattice, ((g y).toReal : ℂ) * mFourier y θ)
    {B : ℝ} (hB : ∀ x : aux28_lattice, ‖mFourierCoeff H x‖ ≤ B)
    (hmass : (∑' x : aux28_lattice, ‖mFourierCoeff H x‖ₑ) ≤ 27) :
    eLpNorm g ⊤ Measure.count ≤
      27 * (ENNReal.ofReal B) ^ p⁻¹ * eLpNorm g (ENNReal.ofReal p) Measure.count := by
  obtain ⟨hfin, hs⟩ := aux28_count_summable g hg
  rw [aux28_count_sup, aux28_count_p p (by positivity)]
  refine iSup_le fun x ↦ ?_
  let a : aux28_lattice → ℂ := fun y ↦ (g y).toReal
  let w : aux28_lattice → ℝ≥0∞ := fun y ↦ ‖mFourierCoeff H (x - y)‖ₑ
  have heq := aux28_reproduce a hs hH hfix x
  have hnorm (y : aux28_lattice) : ‖a y‖ₑ = g y := by
    simp only [a, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hfin y)]
  have hs' : Summable (fun y ↦ ‖a y * mFourierCoeff H (x - y)‖) := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (hs.mul_right B)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have h1 : g x ≤ ∑' y, w y * g y := by
    have hle := ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs')
    simpa only [← heq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs',
      ofReal_norm, eNorm_mul, hnorm, w, mul_comm (g _)] using hle
  have hw : ∑' y, w y ≤ 27 := by
    have he := (Equiv.subLeft x).tsum_eq (fun y ↦ ‖mFourierCoeff H y‖ₑ)
    exact he.trans_le hmass
  exact h1.trans (aux28_weighted p hp g w _ (fun y ↦ by
    simpa only [w, ofReal_norm] using ENNReal.ofReal_le_ofReal (hB (x - y))) hw)

/-- Nikolskii bound on ℤ⁶ for an absolutely summable function whose Fourier series is supported in
the ball of radius R/ξ in the torus frequency norm. The constant depends on p only. -/
theorem aux27_lattice_nikolskii (p : ℝ) (hp1 : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ ξ R : ℝ, 0 < ξ → 1 ≤ R →
      ∀ g : (Fin 6 → ℤ) → ℝ≥0∞, eLpNorm g 1 Measure.count < ⊤ →
        (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * ξ →
          (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
        ENNReal.ofReal (ξ ^ 6) * eLpNorm g ⊤ Measure.count ≤
          ENNReal.ofReal (C * R ^ (6 / p)) *
            (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * eLpNorm g (ENNReal.ofReal p) Measure.count) := by
  let C : ℝ := 27 * (4 : ℝ) ^ (6 / p)
  have hp : 0 < p := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro ξ R hξ hR g hg hsupp
  have hRpos : 0 < R := by positivity
  let s : ℝ := R / (2 * Real.pi * ξ)
  have hs : 0 < s := by positivity
  have hratio : s ≤ R / ξ := by
    have : ξ ≤ 2 * Real.pi * ξ := by
      have hπ := Real.pi_gt_three
      nlinarith
    exact div_le_div_of_nonneg_left hRpos.le hξ this
  have hunscaled : eLpNorm g ⊤ Measure.count ≤
      ENNReal.ofReal (C * (R / ξ) ^ (6 / p)) * eLpNorm g (ENNReal.ofReal p) Measure.count := by
    by_cases hsmall : 4 * s ≤ 1
    · obtain ⟨H, hH, hplateau, hmass, hkernel⟩ := aux28_cutoff s hs hsmall
      have hfix θ :
          H θ * (∑' y : aux28_lattice, ((g y).toReal : ℂ) * mFourier y θ) =
            ∑' y : aux28_lattice, ((g y).toReal : ℂ) * mFourier y θ := by
        by_cases hθ : R < torusFreqNorm θ * ξ
        · have hz := hsupp θ hθ
          simp only [smul_eq_mul] at hz
          rw [hz, mul_zero]
        · have hnorm : ‖θ‖ ≤ s := by
            apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * ξ)).2
            apply le_trans ?_ (le_of_not_gt hθ)
            rw [torusFreqNorm]
            calc
              ‖θ‖ * (2 * Real.pi * ξ) = 2 * Real.pi * ‖θ‖ * ξ := by ring
              _ ≤ _ := by gcongr; exact aux28_norm_le_freq θ
          rw [hplateau θ hnorm, one_mul]
      refine (aux28_bound_of_cutoff p hp1 g hg hH hfix hkernel hmass).trans ?_
      gcongr
      have he : ((ENNReal.ofReal ((3 * s) ^ 6)) ^ p⁻¹) =
          ENNReal.ofReal ((3 * s) ^ (6 / p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        apply congrArg ENNReal.ofReal
        rw [div_eq_mul_inv, Real.rpow_mul (by positivity)]
        norm_num
      rw [he, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27)]
      apply ENNReal.ofReal_le_ofReal
      have hm : 3 * s ≤ 4 * (R / ξ) := by linarith
      rw [show C * (R / ξ) ^ (6 / p) = 27 * (4 * (R / ξ)) ^ (6 / p) by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity), mul_assoc]]
      gcongr
    · -- For the large-radius case, the counting measure bounds every value by the ℓᵖ norm.
      have hconst : 1 ≤ C * (R / ξ) ^ (6 / p) := by
        have hlarge : 1 ≤ 4 * (R / ξ) := by linarith
        have hrpow : 1 ≤ (4 * (R / ξ)) ^ (6 / p) :=
          Real.one_le_rpow hlarge (by positivity)
        dsimp [C]
        rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
        linarith
      have hsup : eLpNorm g ⊤ Measure.count ≤ eLpNorm g (ENNReal.ofReal p) Measure.count := by
        rw [aux28_count_sup]
        exact iSup_le fun x ↦ eNorm_le_eLpNorm_count g x (ENNReal.ofReal_ne_zero_iff.mpr hp)
      exact hsup.trans (by
        nth_rw 1 [← one_mul (eLpNorm g (ENNReal.ofReal p) Measure.count)]
        exact mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal hconst) le_rfl)
  have hscale : ξ ^ 6 * (C * (R / ξ) ^ (6 / p)) =
      (C * R ^ (6 / p)) * ξ ^ (6 * (1 - p⁻¹)) := by
    rw [Real.div_rpow hRpos.le hξ.le, show 6 * (1 - p⁻¹) = 6 - 6 / p by ring,
      Real.rpow_sub hξ]
    have hξ6 : ξ ^ (6 : ℝ) = ξ ^ (6 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast ξ 6
    rw [hξ6]
    ring
  calc
    _ ≤ ENNReal.ofReal (ξ ^ 6) *
        (ENNReal.ofReal (C * (R / ξ) ^ (6 / p)) * eLpNorm g (ENNReal.ofReal p) Measure.count) :=
      mul_le_mul' le_rfl hunscaled
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hscale,
        ENNReal.ofReal_mul (by positivity), mul_assoc]

end Z6.Auxiliary2981
