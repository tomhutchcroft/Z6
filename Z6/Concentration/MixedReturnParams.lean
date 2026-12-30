module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Mixed return: smoothing kernel and parameter choice

The smoothing kernel is built from the tent function of radius rho on the torus: its
autocorrelation, normalized, is the transform of the kernel (Parseval), the kernel is the
normalized squared modulus of the Fourier coefficients of the tent function.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary20

abbrev TT := UnitAddTorus (Fin 6)

theorem mFourier_sub (n : Fin 6 → ℤ) (s θ : TT) :
    mFourier n (s - θ) = mFourier n s * mFourier (-n) θ := by
  simp only [mFourier, Pi.sub_apply, Pi.neg_apply, ContinuousMap.coe_mk,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, AddCircle.toCircle_add,
    neg_smul, AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem mFourierCoeff_translate (h : TT → ℝ) (θ : TT) (x : Fin 6 → ℤ) :
    mFourierCoeff (fun t => (h (t + θ) : ℂ)) x
      = mFourier x θ * mFourierCoeff (fun t => (h t : ℂ)) x := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    ← integral_const_mul]
  have key := integral_add_right_eq_self (μ := (volume : Measure TT))
    (fun s : TT => mFourier (-x) (s - θ) • (h s : ℂ)) θ
  refine Eq.trans ?_ (key.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, add_sub_cancel_right]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, mFourier_sub, neg_neg]
    ring

/-- The Euclidean norm of a torus point, via the circle distances to zero. -/
noncomputable def nrm (t : TT) : ℝ := Real.sqrt (∑ i, ‖t i‖ ^ 2)

theorem nrm_nonneg (t : TT) : 0 ≤ nrm t := Real.sqrt_nonneg _

theorem nrm_sq (t : TT) : nrm t ^ 2 = ∑ i, ‖t i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_le_nrm (t : TT) (i : Fin 6) : ‖t i‖ ≤ nrm t := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖t i‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem nrm_le_of_forall {t : TT} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ i, ‖t i‖ ≤ r) :
    nrm t ≤ Real.sqrt 6 * r := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  calc ∑ i, ‖t i‖ ^ 2 ≤ ∑ _i : Fin 6, r ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ht i) 2
    _ = 6 * r ^ 2 := by simp

theorem nrm_neg (t : TT) : nrm (-t) = nrm t := by
  simp [nrm]

theorem nrm_add_le (t θ : TT) : nrm (t + θ) ≤ nrm t + nrm θ := by
  have h1 : ∀ i, ‖(t + θ) i‖ ≤ ‖t i‖ + ‖θ i‖ := fun i => norm_add_le _ _
  have h2 : nrm (t + θ) ^ 2 ≤ (nrm t + nrm θ) ^ 2 := by
    rw [nrm_sq, add_sq, nrm_sq, nrm_sq]
    have hcs : ∑ i, ‖t i‖ * ‖θ i‖ ≤ nrm t * nrm θ := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖t i‖) (fun i => ‖θ i‖)
      rw [← nrm_sq, ← nrm_sq, ← mul_pow] at this
      exact le_of_sq_le_sq (by simpa using this) (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
    calc ∑ i, ‖(t + θ) i‖ ^ 2 ≤ ∑ i, (‖t i‖ + ‖θ i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2
      _ = ∑ i, ‖t i‖ ^ 2 + 2 * ∑ i, ‖t i‖ * ‖θ i‖ + ∑ i, ‖θ i‖ ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by linarith
  exact le_of_sq_le_sq h2 (add_nonneg (nrm_nonneg _) (nrm_nonneg _))

theorem abs_nrm_add_sub_le (t θ : TT) : |nrm (t + θ) - nrm t| ≤ nrm θ := by
  rw [abs_le]
  constructor
  · have := nrm_add_le (t + θ) (-θ)
    rw [add_neg_cancel_right, nrm_neg] at this
    linarith
  · linarith [nrm_add_le t θ]

theorem continuous_nrm : Continuous nrm := by
  unfold nrm
  fun_prop

/-- The tent function of radius `ρ`. -/
noncomputable def tent (ρ : ℝ) (t : TT) : ℝ := max 0 (ρ - nrm t)

theorem continuous_tent (ρ : ℝ) : Continuous (tent ρ) := by
  unfold tent
  have := continuous_nrm
  fun_prop

theorem tent_nonneg (ρ : ℝ) (t : TT) : 0 ≤ tent ρ t := le_max_left _ _

theorem abs_tent_sub_le (ρ : ℝ) (t θ : TT) : |tent ρ t - tent ρ (t + θ)| ≤ nrm θ := by
  have h1 := abs_nrm_add_sub_le t θ
  have h2 := abs_max_sub_max_le_abs (ρ - nrm t) (ρ - nrm (t + θ)) 0
  unfold tent
  rw [max_comm 0, max_comm 0]
  refine h2.trans (le_trans (le_of_eq ?_) h1)
  rw [show ρ - nrm t - (ρ - nrm (t + θ)) = nrm (t + θ) - nrm t by ring]

theorem tent_ne_zero {ρ : ℝ} {t : TT} (h : tent ρ t ≠ 0) (i : Fin 6) : ‖t i‖ ≤ ρ := by
  have : 0 < ρ - nrm t := by
    by_contra hh
    exact h (max_eq_left (not_lt.mp hh))
  linarith [norm_le_nrm t i]

/-- The closed box of radius `r`. -/
def box (r : ℝ) : Set TT := {t | ∀ i, ‖t i‖ ≤ r}

theorem box_eq (r : ℝ) : box r = Set.pi Set.univ fun _ => Metric.closedBall (0 : UnitAddCircle) r := by
  ext t
  simp [box]

theorem measurableSet_box (r : ℝ) : MeasurableSet (box r) := by
  rw [box_eq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_closedBall

theorem volume_real_box {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) : volume.real (box r) = (2 * r) ^ 6 := by
  rw [box_eq, Measure.real, volume_pi_pi]
  simp only [AddCircle.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [min_eq_right (by linarith), ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

theorem integral_indicator_box {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    ∫ t, (box r).indicator (fun _ => (1 : ℝ)) t = (2 * r) ^ 6 := by
  rw [integral_indicator_const _ (measurableSet_box r), smul_eq_mul, mul_one,
    volume_real_box hr hr2]

theorem integral_indicator_box_shift {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) (θ : TT) :
    ∫ t, (box r).indicator (fun _ => (1 : ℝ)) (t + θ) = (2 * r) ^ 6 := by
  rw [integral_add_right_eq_self (fun t => (box r).indicator (fun _ => (1 : ℝ)) t) θ]
  exact integral_indicator_box hr hr2

theorem integrable_indicator_box (r : ℝ) :
    Integrable (fun t => (box r).indicator (fun _ => (1 : ℝ)) t) :=
  (integrable_const (1 : ℝ)).indicator (measurableSet_box r)

theorem integrable_tent_sq (ρ : ℝ) : Integrable (fun t => tent ρ t ^ 2) :=
  ((continuous_tent ρ).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem tent_N_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    (ρ / 2) ^ 2 * (2 * (ρ / 5)) ^ 6 ≤ ∫ t, tent ρ t ^ 2 := by
  have h1 := integral_indicator_box (r := ρ / 5) (by positivity) (by linarith)
  have h2 : ∫ t, (ρ / 2) ^ 2 * (box (ρ / 5)).indicator (fun _ => (1 : ℝ)) t ≤
      ∫ t, tent ρ t ^ 2 := by
    refine integral_mono ((integrable_indicator_box _).const_mul _) (integrable_tent_sq ρ) ?_
    intro t
    by_cases ht : t ∈ box (ρ / 5)
    · simp only [Set.indicator_of_mem ht, mul_one]
      have hn : nrm t ≤ ρ / 2 := by
        refine (nrm_le_of_forall (by positivity) ht).trans ?_
        have : Real.sqrt 6 ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith
      have : ρ / 2 ≤ tent ρ t := le_max_of_le_right (by linarith)
      exact pow_le_pow_left₀ (by positivity) this 2
    · simp only [Set.indicator_of_notMem ht, mul_zero]
      exact sq_nonneg _
  rw [integral_const_mul, h1] at h2
  linarith

theorem tent_diff_upper {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (θ : TT) :
    ∫ t, (tent ρ t - tent ρ (t + θ)) ^ 2 ≤ nrm θ ^ 2 * (2 * (2 * ρ) ^ 6) := by
  have hint : Integrable (fun t => (tent ρ t - tent ρ (t + θ)) ^ 2) :=
    (((continuous_tent ρ).sub ((continuous_tent ρ).comp (continuous_id.add continuous_const))).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrhs : Integrable (fun t => nrm θ ^ 2 * ((box ρ).indicator (fun _ => (1 : ℝ)) t +
      (box ρ).indicator (fun _ => (1 : ℝ)) (t + θ))) := by
    refine Integrable.const_mul (Integrable.add (integrable_indicator_box ρ) ?_) _
    exact (integrable_indicator_box ρ).comp_add_right θ
  have hle := integral_mono hint hrhs (fun t => by
    have hb := abs_tent_sub_le ρ t θ
    have hsq : (tent ρ t - tent ρ (t + θ)) ^ 2 ≤ nrm θ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    by_cases h1 : t ∈ box ρ
    · simp only [Set.indicator_of_mem h1]
      have : 0 ≤ (box ρ).indicator (fun _ => (1 : ℝ)) (t + θ) :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      nlinarith [sq_nonneg (nrm θ)]
    by_cases h2 : t + θ ∈ box ρ
    · simp only [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
      nlinarith [sq_nonneg (nrm θ)]
    · have e1 : tent ρ t = 0 := by
        by_contra hne
        exact h1 (fun i => tent_ne_zero hne i)
      have e2 : tent ρ (t + θ) = 0 := by
        by_contra hne
        exact h2 (fun i => tent_ne_zero hne i)
      have h0 : (tent ρ t - tent ρ (t + θ)) ^ 2 = 0 := by simp [e1, e2]
      rw [h0]
      exact mul_nonneg (sq_nonneg _) (add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_indicator_box ρ)
    ((integrable_indicator_box ρ).comp_add_right θ), integral_indicator_box hρ.le (by linarith),
    integral_indicator_box_shift hρ.le (by linarith)]
  ring

theorem tent_shift_sq (ρ : ℝ) (θ : TT) : ∫ t, tent ρ (t + θ) ^ 2 = ∫ t, tent ρ t ^ 2 :=
  integral_add_right_eq_self (fun t => tent ρ t ^ 2) θ

theorem tent_cross (ρ : ℝ) (θ : TT) :
    ∫ t, tent ρ t * tent ρ (t + θ) =
      (∫ t, tent ρ t ^ 2) - (1 / 2) * ∫ t, (tent ρ t - tent ρ (t + θ)) ^ 2 := by
  have i1 := integrable_tent_sq ρ
  have i2 : Integrable (fun t => tent ρ (t + θ) ^ 2) := i1.comp_add_right θ
  have i3 : Integrable (fun t => tent ρ t * tent ρ (t + θ)) :=
    ((continuous_tent ρ).mul ((continuous_tent ρ).comp (continuous_id.add continuous_const))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have : ∀ t, (tent ρ t - tent ρ (t + θ)) ^ 2 =
      tent ρ t ^ 2 + tent ρ (t + θ) ^ 2 - 2 * (tent ρ t * tent ρ (t + θ)) := fun t => by ring
  have i12 : Integrable (fun t => tent ρ t ^ 2 + tent ρ (t + θ) ^ 2) := i1.add i2
  have i4 : Integrable (fun t => 2 * (tent ρ t * tent ρ (t + θ))) := i3.const_mul 2
  simp_rw [this]
  rw [integral_sub i12 i4, integral_add i1 i2, integral_const_mul, tent_shift_sq]
  ring

noncomputable abbrev μ0 : Measure TT := Measure.pi fun _ => AddCircle.haarAddCircle

theorem μ0_eq : μ0 = volume :=
  (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle).symm

theorem parseval_translate (h : TT → ℝ) (hc : Continuous h) (θ : TT) :
    HasSum (fun x : Fin 6 → ℤ =>
      (((‖mFourierCoeff (fun t => (h t : ℂ)) x‖ ^ 2 : ℝ) : ℂ) * mFourier x θ))
      ((∫ t, h t * h (t + θ) : ℝ) : ℂ) := by
  let H : C(TT, ℂ) := ⟨fun t => (h t : ℂ), by fun_prop⟩
  let H' : C(TT, ℂ) := ⟨fun t => (h (t + θ) : ℂ), by fun_prop⟩
  have := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 6) (H.toLp 2 μ0 ℂ) (H'.toLp 2 μ0 ℂ)
  have e1 : ∀ x, mFourierCoeff (H'.toLp 2 μ0 ℂ) x = mFourier x θ * mFourierCoeff H x := by
    intro x
    exact (mFourierCoeff_toLp H' x).trans (mFourierCoeff_translate h θ x)
  have e2 : ∀ x, mFourierCoeff (H.toLp 2 μ0 ℂ) x = mFourierCoeff H x := mFourierCoeff_toLp H
  simp only [e1, e2] at this
  have hint : (∫ t, (starRingEnd ℂ) (H.toLp 2 μ0 ℂ t) * (H'.toLp 2 μ0 ℂ t) ∂μ0)
      = ((∫ t, h t * h (t + θ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← μ0_eq]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ0) (𝕜 := ℂ) H,
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ0) (𝕜 := ℂ) H'] with t h1 h2
    rw [h1, h2]
    simp [H, H', Complex.conj_ofReal]
  have this2 : HasSum (fun i => (starRingEnd ℂ) (mFourierCoeff (⇑H) i) *
      ((mFourier i) θ * mFourierCoeff (⇑H) i))
      (∫ t, (starRingEnd ℂ) (H.toLp 2 μ0 ℂ t) * (H'.toLp 2 μ0 ℂ t) ∂μ0) := this
  rw [hint] at this2
  refine this2.congr_fun fun x => ?_
  have : (starRingEnd ℂ) (mFourierCoeff (⇑H) x) * mFourierCoeff (⇑H) x
      = ((‖mFourierCoeff (fun t => (h t : ℂ)) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  rw [← this]
  ring

theorem tent_mul_shift_eq_zero {ρ : ℝ} {θ : TT} (hθ : 2 * ρ ≤ nrm θ) (t : TT) :
    tent ρ t * tent ρ (t + θ) = 0 := by
  by_contra hne
  have h1 : 0 < ρ - nrm t := by
    by_contra hh
    exact hne (by simp [tent, max_eq_left (not_lt.mp hh)])
  have h2 : 0 < ρ - nrm (t + θ) := by
    by_contra hh
    exact hne (by simp [tent, max_eq_left (not_lt.mp hh)])
  have := nrm_add_le (t + θ) (-t)
  rw [show t + θ + -t = θ by abel, nrm_neg] at this
  linarith

theorem kernel_exists {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    ∃ K : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ K x) ∧ Summable K ∧ ∑' x, K x = 1 ∧
      (∀ θ, 2 * ρ ≤ nrm θ → ∑' x, (K x : ℂ) • mFourier x θ = 0) ∧
      ∀ θ, ‖1 - ∑' x, (K x : ℂ) • mFourier x θ‖ ≤ min 1 (62500 * nrm θ ^ 2 / ρ ^ 2) := by
  set N : ℝ := ∫ t, tent ρ t ^ 2 with hN
  have hL := tent_N_lower hρ hρ2
  have hLpos : 0 < (ρ / 2) ^ 2 * (2 * (ρ / 5)) ^ 6 := by positivity
  have hNpos : 0 < N := lt_of_lt_of_le hLpos hL
  have hc := continuous_tent ρ
  set c : (Fin 6 → ℤ) → ℂ := fun x => mFourierCoeff (fun t => (tent ρ t : ℂ)) x with hcdef
  set K : (Fin 6 → ℤ) → ℝ := fun x => ‖c x‖ ^ 2 / N with hK
  have hHS : ∀ θ : TT, HasSum (fun x => (K x : ℂ) • mFourier x θ)
      (((∫ t, tent ρ t * tent ρ (t + θ)) / N : ℝ) : ℂ) := by
    intro θ
    have := (parseval_translate (tent ρ) hc θ).mul_left ((1 / N : ℝ) : ℂ)
    convert this using 1
    · funext x
      simp only [hK, hcdef, smul_eq_mul]
      push_cast
      ring
    · push_cast
      ring
  have hS0 : HasSum (fun x => ‖c x‖ ^ 2) N := by
    have := parseval_translate (tent ρ) hc 0
    have h0 : ∀ x : Fin 6 → ℤ, mFourier x (0 : TT) = 1 := fun x => by simp [mFourier]
    simp only [add_zero, h0, mul_one] at this
    have h2 := Complex.hasSum_ofReal.mp this
    have h3 : (∫ t, tent ρ t * tent ρ t) = N := by simp [hN, sq]
    rwa [h3] at h2
  have hKsum : HasSum K 1 := by
    have := hS0.div_const N
    rwa [div_self hNpos.ne'] at this
  have hKθ : ∀ θ : TT, ∑' x, (K x : ℂ) • mFourier x θ =
      (((∫ t, tent ρ t * tent ρ (t + θ)) / N : ℝ) : ℂ) := fun θ => (hHS θ).tsum_eq
  refine ⟨K, fun x => by positivity, hKsum.summable, hKsum.tsum_eq, ?_, ?_⟩
  · intro θ hθ
    rw [hKθ]
    simp [tent_mul_shift_eq_zero hθ]
  · intro θ
    rw [hKθ]
    have hcross := tent_cross ρ θ
    have hD0 : 0 ≤ ∫ t, (tent ρ t - tent ρ (t + θ)) ^ 2 := integral_nonneg fun t => sq_nonneg _
    have hDu := tent_diff_upper hρ hρ2 θ
    have hnn : 0 ≤ ∫ t, tent ρ t * tent ρ (t + θ) :=
      integral_nonneg fun t => mul_nonneg (tent_nonneg _ _) (tent_nonneg _ _)
    set D := ∫ t, (tent ρ t - tent ρ (t + θ)) ^ 2 with hD
    have hnorm : ‖(1 : ℂ) - (((∫ t, tent ρ t * tent ρ (t + θ)) / N : ℝ) : ℂ)‖ = D / (2 * N) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg]
      · rw [hcross]; field_simp; ring
      · rw [sub_nonneg, div_le_one hNpos]
        rw [hcross]; linarith
    rw [hnorm]
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]
      rw [hcross] at hnn
      linarith
    · rw [div_le_iff₀ (by positivity)]
      have e : 62500 * nrm θ ^ 2 / ρ ^ 2 * (2 * N) ≥
          62500 * nrm θ ^ 2 / ρ ^ 2 * (2 * ((ρ / 2) ^ 2 * (2 * (ρ / 5)) ^ 6)) := by
        gcongr
      refine hDu.trans (le_trans (le_of_eq ?_) e)
      field_simp
      ring
  

theorem torusFreqNorm_eq (θ : TT) : torusFreqNorm θ = 2 * Real.pi * nrm θ := by
  simp [torusFreqNorm, nrm]

theorem nrm_le_half (θ : TT) : nrm θ ≤ 5 / 4 := by
  have h := nrm_le_of_forall (t := θ) (r := 1 / 2) (by norm_num) fun i => by
    have := AddCircle.norm_le_half_period (1 : ℝ) (x := θ i) one_ne_zero
    simpa using this
  have : Real.sqrt 6 ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

theorem delta_kernel (ξ R₂ : ℝ) (hξ : 0 < ξ) (h : 4 * Real.pi * ξ ≤ R₂) :
    ∃ K : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ K x) ∧ Summable K ∧ ∑' x, K x = 1 ∧
      (∀ θ, R₂ < torusFreqNorm θ * ξ → ∑' x, (K x : ℂ) • mFourier x θ = 0) ∧
      ∀ θ, ‖1 - ∑' x, (K x : ℂ) • mFourier x θ‖ ≤ 0 := by
  classical
  let K : (Fin 6 → ℤ) → ℝ := fun x => if x = 0 then 1 else 0
  have hK : ∀ θ : TT, ∑' x, (K x : ℂ) • mFourier x θ = 1 := by
    intro θ
    rw [tsum_eq_single 0]
    · simp [K, mFourier_zero]
    · intro x hx
      simp [K, hx]
  refine ⟨K, fun x => by simp only [K]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_⟩
  · exact (hasSum_ite_eq (0 : Fin 6 → ℤ) (1 : ℝ)).summable
  · exact (tsum_eq_single 0 (fun x hx => by simp [K, hx])).trans (by simp [K])
  · intro θ hθ
    exfalso
    rw [torusFreqNorm_eq] at hθ
    have := nrm_le_half θ
    have h1 := mul_nonneg (mul_pos Real.pi_pos hξ).le (sub_nonneg.2 this)
    have h2 := mul_pos Real.pi_pos hξ
    nlinarith
  · intro θ
    rw [hK]
    simp

end Auxiliary20

section
open Auxiliary20

theorem smoothing_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ R₂ : ℝ, 0 < ξ → 0 < R₂ →
      ∃ K : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ K x) ∧ Summable K ∧ ∑' x, K x = 1 ∧
        (∀ θ, R₂ < torusFreqNorm θ * ξ → ∑' x, (K x : ℂ) • mFourier x θ = 0) ∧
        ∀ θ, ‖1 - ∑' x, (K x : ℂ) • mFourier x θ‖ ≤
          C * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2) := by
  refine ⟨1000000, by norm_num, fun ξ R₂ hξ hR => ?_⟩
  by_cases hcase : 4 * Real.pi * ξ ≤ R₂
  · obtain ⟨K, h1, h2, h3, h4, h5⟩ := delta_kernel ξ R₂ hξ hcase
    refine ⟨K, h1, h2, h3, h4, fun θ => (h5 θ).trans ?_⟩
    positivity
  · have hcase := not_le.mp hcase
    have hpi := Real.pi_pos
    set a : ℝ := R₂ / (2 * Real.pi * ξ) with ha
    have hapos : 0 < a := by positivity
    have ha2 : a < 2 := by
      rw [ha, div_lt_iff₀ (by positivity)]
      linarith
    set ρ : ℝ := min (1 / 2) (a / 2) with hρ
    have hρpos : 0 < ρ := lt_min (by norm_num) (by positivity)
    have hρ2 : ρ ≤ 1 / 2 := min_le_left _ _
    have hρa : 2 * ρ ≤ a := by
      have := min_le_right (1 / 2 : ℝ) (a / 2)
      linarith
    have ha4 : a ≤ 4 * ρ := by
      rw [hρ]
      rcases le_total (1 / 2) (a / 2) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    obtain ⟨K, h1, h2, h3, h4, h5⟩ := kernel_exists hρpos hρ2
    refine ⟨K, h1, h2, h3, ?_, ?_⟩
    · intro θ hθ
      refine h4 θ ?_
      rw [torusFreqNorm_eq] at hθ
      have : a < nrm θ := by
        rw [ha, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    · intro θ
      refine (h5 θ).trans ?_
      have hx : torusFreqNorm θ * ξ / R₂ = nrm θ / a := by
        rw [torusFreqNorm_eq, ha]
        field_simp
      rw [hx]
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000000)]
      refine le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans ?_)
      have ha16 : a ^ 2 ≤ 16 * ρ ^ 2 := by nlinarith
      have e : 1000000 * (nrm θ ^ 2 / a ^ 2) * ρ ^ 2 = 1000000 * nrm θ ^ 2 * ρ ^ 2 / a ^ 2 := by
        ring
      rw [div_pow, div_le_iff₀ (by positivity), e, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (nrm θ)) (sq_nonneg ρ), sq_nonneg (nrm θ),
        mul_le_mul_of_nonneg_left ha16 (sq_nonneg (nrm θ))]
end

end Z6
