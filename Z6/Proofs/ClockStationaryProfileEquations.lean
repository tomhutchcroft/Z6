module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Stationary equations of the clock profiles

The profiles are integrals of the radial kernel against the radial law. Writing `J z a n` for `∫
r^a g_z(r)^n d m(r)`, differentiation under the integral gives `∂ J z a n = -n J z (a+1) (n+1)`,
the difference quotients are again integrals, and the two stationary equations reduce to two exact
integrals of derivatives `d/dr [(1-r)^3 r g]` and `d/dr [(1-r)^3 r^2 g (2+g)]`, which vanish at
both ends.
-/

open MeasureTheory
open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

namespace Auxiliary666

section Basic

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma radial_ae_mem : ∀ᵐ r ∂clockRadialMeasure, r ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold clockRadialMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

private instance radial_fin : IsFiniteMeasure clockRadialMeasure := by
  unfold clockRadialMeasure
  apply isFiniteMeasure_withDensity_ofReal
  exact (((by fun_prop : Continuous fun r : ℝ => 3 * (1 - r) ^ 2).integrableOn_Icc
    (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self).hasFiniteIntegral

private lemma int_eq (f : ℝ → 𝕜) :
    ∫ r, f r ∂clockRadialMeasure = ∫ r in (0 : ℝ)..1, (3 * (1 - r) ^ 2) • f r := by
  unfold clockRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (3 * (1 - x) ^ 2)).toReal • f x = (3 * (1 - x) ^ 2) • f x := by
    intro x _
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioo this, ← integral_Ioc_eq_integral_Ioo]

private lemma kernel_lb {w : 𝕜} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    1 - ‖w‖ ≤ ‖1 + w * (r : 𝕜)‖ := by
  have h1 : ‖w * (r : 𝕜)‖ ≤ ‖w‖ := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hr.2
  have h2 := norm_sub_norm_le (1 : 𝕜) (-(w * (r : 𝕜)))
  rw [sub_neg_eq_add, norm_neg, norm_one] at h2
  linarith

private lemma kernel_ne {w : 𝕜} (hw : ‖w‖ < 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    1 + w * (r : 𝕜) ≠ 0 := by
  intro h
  have := kernel_lb (w := w) hr
  rw [h, norm_zero] at this
  linarith

private lemma kernel_le {w : 𝕜} {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (h : δ ≤ ‖1 + w * (r : 𝕜)‖) :
    ‖clockRadialKernel w r‖ ≤ 1 / δ := by
  rw [clockRadialKernel, norm_inv, ← one_div]
  exact one_div_le_one_div_of_le hδ h

private lemma kernel_meas (z : 𝕜) : Measurable fun r : ℝ => clockRadialKernel z r := by
  unfold clockRadialKernel
  fun_prop

private noncomputable def J (z : 𝕜) (a n : ℕ) : 𝕜 :=
  ∫ r, (r : 𝕜) ^ a * clockRadialKernel z r ^ n ∂clockRadialMeasure

private lemma J_zero (z : 𝕜) (a n : ℕ) : J (0 : 𝕜) a n = J z a 0 := by
  simp [J, clockRadialKernel]

private lemma integrable_term {z : 𝕜} (hz : ‖z‖ < 1) (a n : ℕ) :
    Integrable (fun r : ℝ => (r : 𝕜) ^ a * clockRadialKernel z r ^ n) clockRadialMeasure := by
  have hδ : 0 < 1 - ‖z‖ := by linarith
  refine Integrable.of_bound (C := (1 / (1 - ‖z‖)) ^ n) ?_ ?_
  · exact (by have := kernel_meas z; fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [radial_ae_mem] with r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
    have h1 : ‖(r : 𝕜)‖ ^ a ≤ 1 := by
      rw [RCLike.norm_ofReal, abs_of_nonneg hr'.1]
      exact pow_le_one₀ hr'.1 hr'.2
    have h2 := kernel_le hδ (kernel_lb hr')
    simp only [norm_mul, norm_pow]
    calc ‖(r : 𝕜)‖ ^ a * ‖clockRadialKernel z r‖ ^ n ≤ 1 * (1 / (1 - ‖z‖)) ^ n :=
          mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 n) (by positivity) zero_le_one
      _ = _ := one_mul _

private lemma hasDerivAt_J {z : 𝕜} (hz : ‖z‖ < 1) (a m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun w : 𝕜 => J w a m) (-(m : 𝕜) * J z (a + 1) (m + 1)) z := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set ε : ℝ := (1 - ‖z‖) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hball : ∀ w ∈ Metric.ball z ε, ε ≤ 1 - ‖w‖ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := norm_le_insert' w z
    rw [hε] at hw ⊢
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := clockRadialMeasure)
    (F := fun (w : 𝕜) (r : ℝ) => (r : 𝕜) ^ a * clockRadialKernel w r ^ (n + 1))
    (F' := fun (w : 𝕜) (r : ℝ) =>
      -((n + 1 : ℕ) : 𝕜) * ((r : 𝕜) ^ (a + 1) * clockRadialKernel w r ^ (n + 1 + 1)))
    (x₀ := z) (s := Metric.ball z ε)
    (bound := fun _ => ((n + 1 : ℕ) : ℝ) * (1 / ε) ^ (n + 1 + 1))
    (Metric.ball_mem_nhds z hεpos)
    (Filter.Eventually.of_forall fun w => (by
      have := kernel_meas w; fun_prop : Measurable _).aestronglyMeasurable)
    (integrable_term hz a (n + 1))
    (by have := kernel_meas z; fun_prop : Measurable _).aestronglyMeasurable
    (by
      filter_upwards [radial_ae_mem] with r hr w hw
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
      have hw1 : ‖w‖ < 1 := by have := hball w hw; linarith
      have h1 : ‖(r : 𝕜)‖ ^ (a + 1) ≤ 1 := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hr'.1]
        exact pow_le_one₀ hr'.1 hr'.2
      have h2 := kernel_le hεpos
        (((hball w hw).trans (kernel_lb (w := w) hr')))
      simp only [norm_mul, norm_pow, norm_neg, RCLike.norm_natCast]
      have h3 : ((n + 1 : ℕ) : ℝ) * (‖(r : 𝕜)‖ ^ (a + 1) *
          ‖clockRadialKernel w r‖ ^ (n + 1 + 1)) ≤ ((n + 1 : ℕ) : ℝ) * (1 * (1 / ε) ^ (n + 1 + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 _)
          (by positivity) zero_le_one) (by positivity)
      linarith)
    (integrable_const _)
    (by
      filter_upwards [radial_ae_mem] with r hr w hw
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
      have hw1 : ‖w‖ < 1 := by have := hball w hw; linarith
      have hne := kernel_ne hw1 hr'
      have h1 : HasDerivAt (fun w : 𝕜 => 1 + w * (r : 𝕜)) (r : 𝕜) w := by
        simpa using ((hasDerivAt_id w).mul_const (r : 𝕜)).const_add 1
      have h2 : HasDerivAt (fun w : 𝕜 => (1 + w * (r : 𝕜))⁻¹) (-(r : 𝕜) / (1 + w * r) ^ 2) w :=
        h1.inv hne
      have h3 := (h2.pow (n + 1)).const_mul ((r : 𝕜) ^ a)
      refine HasDerivAt.congr_deriv (f := fun w : 𝕜 => (r : 𝕜) ^ a * clockRadialKernel w r ^ (n + 1))
        h3 ?_
      simp only [clockRadialKernel, Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]
      ring)
  have hJ := key.2
  simp only [integral_const_mul] at hJ
  simpa [J] using hJ

private noncomputable def term (z : 𝕜) (t : 𝕜 × ℕ × ℕ) (r : ℝ) : 𝕜 :=
  t.1 * ((r : 𝕜) ^ t.2.1 * clockRadialKernel z r ^ t.2.2)

private noncomputable def P (z : 𝕜) (l : List (𝕜 × ℕ × ℕ)) (r : ℝ) : 𝕜 :=
  (l.map fun t => term z t r).sum

private noncomputable def S (z : 𝕜) (l : List (𝕜 × ℕ × ℕ)) : 𝕜 :=
  (l.map fun t => t.1 * J z t.2.1 t.2.2).sum

private lemma P_integral {z : 𝕜} (hz : ‖z‖ < 1) (l : List (𝕜 × ℕ × ℕ)) :
    Integrable (P z l) clockRadialMeasure ∧ ∫ r, P z l r ∂clockRadialMeasure = S z l := by
  induction l with
  | nil =>
    refine ⟨?_, by simp [P, S]⟩
    exact (integrable_zero _ _ _ : Integrable (fun _ : ℝ => (0 : 𝕜)) clockRadialMeasure)
  | cons t l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have ht : Integrable (term z t) clockRadialMeasure :=
      (integrable_term hz t.2.1 t.2.2).const_mul t.1
    have hP : P z (t :: l) = fun r => term z t r + P z l r := by
      funext r; simp [P]
    have hS : ∫ r, term z t r ∂clockRadialMeasure = t.1 * J z t.2.1 t.2.2 :=
      integral_const_mul _ _
    rw [hP]
    refine ⟨ht.add ih1, ?_⟩
    rw [integral_add ht ih1, ih2, hS]
    simp [S]

private lemma S_congr {z : 𝕜} (hz : ‖z‖ < 1) (l l' : List (𝕜 × ℕ × ℕ))
    (h : ∀ r ∈ Set.Icc (0 : ℝ) 1, P z l r = P z l' r) : S z l = S z l' := by
  rw [← (P_integral hz l).2, ← (P_integral hz l').2]
  exact integral_congr_ae (by
    filter_upwards [radial_ae_mem] with r hr using h r (Set.Ioo_subset_Icc_self hr))

private lemma ftc_zero (Q E : ℝ → 𝕜)
    (hQ : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q ((3 * (1 - r) ^ 2 : ℝ) • E r) r)
    (hE : ContinuousOn E (Set.Icc 0 1)) (h0 : Q 0 = 0) (h1 : Q 1 = 0) :
    ∫ r, E r ∂clockRadialMeasure = 0 := by
  rw [int_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Q)
    (fun r hr => hQ r (by rwa [Set.uIcc_of_le zero_le_one] at hr)), h0, h1, sub_zero]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact (((by fun_prop : Continuous fun r : ℝ => 3 * (1 - r) ^ 2).continuousOn).smul
    hE).integrableOn_Icc

private lemma hasDerivAt_ofReal' (r : ℝ) : HasDerivAt (fun r : ℝ => (r : 𝕜)) 1 r := by
  simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := r)

private lemma hasDerivAt_ker {z : 𝕜} (hz : ‖z‖ < 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => clockRadialKernel z r) (-z * clockRadialKernel z r ^ 2) r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 + z * (r : 𝕜)) z r := by
    simpa using ((hasDerivAt_ofReal' (𝕜 := 𝕜) r).const_mul z).const_add 1
  have h2 : HasDerivAt (fun r : ℝ => (1 + z * (r : 𝕜))⁻¹) (-z / (1 + z * r) ^ 2) r :=
    h1.inv (by simpa [mul_comm] using kernel_ne hz hr)
  refine HasDerivAt.congr_deriv (f := fun r : ℝ => clockRadialKernel z r) h2 ?_
  simp only [clockRadialKernel, div_eq_mul_inv, ← inv_pow]

private lemma cont_ker {z : 𝕜} (hz : ‖z‖ < 1) :
    ContinuousOn (fun r : ℝ => clockRadialKernel z r) (Set.Icc 0 1) := by
  unfold clockRadialKernel
  refine ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_
  simpa [mul_comm] using kernel_ne hz hr

private lemma R1 {z : 𝕜} (hz : ‖z‖ < 1) :
    J z 0 1 - (1 + z) * J z 1 2 - 3 * J z 1 1 = 0 := by
  have hS : S z [(1, 0, 1), (-(1 + z), 1, 2), (-3, 1, 1)] = 0 := by
    rw [← (P_integral hz _).2]
    have hk := cont_ker hz
    refine ftc_zero (fun r : ℝ => 3 * ((1 - (r : 𝕜)) ^ 3 * ((r : 𝕜) * clockRadialKernel z r)))
      _ ?_ ?_ (by simp) (by simp)
    · intro r hr
      have hg := hasDerivAt_ker hz hr
      have hr' := hasDerivAt_ofReal' (𝕜 := 𝕜) r
      have hA : HasDerivAt (fun r : ℝ => 1 - (r : 𝕜)) (0 - 1) r :=
        (hasDerivAt_const r (1 : 𝕜)).sub hr'
      refine (((hA.pow 3).mul (hr'.mul hg)).const_mul 3).congr_deriv ?_
      have hg1 : clockRadialKernel z r * (1 + z * (r : 𝕜)) = 1 := by
        unfold clockRadialKernel; exact inv_mul_cancel₀ (kernel_ne hz hr)
      simp only [P, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        RCLike.real_smul_eq_coe_mul, Pi.mul_apply, Pi.pow_apply]
      push_cast
      linear_combination (3 * (1 - (r : 𝕜)) ^ 2 * (r : 𝕜) * clockRadialKernel z r) * hg1
    · show ContinuousOn (fun r : ℝ => (1 : 𝕜) * ((r : 𝕜) ^ 0 * clockRadialKernel z r ^ 1) +
        (-(1 + z) * ((r : 𝕜) ^ 1 * clockRadialKernel z r ^ 2) +
        (-3 * ((r : 𝕜) ^ 1 * clockRadialKernel z r ^ 1) + 0))) _
      fun_prop
  simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hS
  linear_combination hS

private lemma R2 {z : 𝕜} (hz : ‖z‖ < 1) :
    (-2 * (1 + z) - 3) * J z 2 2 + (-2 * (1 + z)) * J z 2 3 + 4 * J z 1 1 + 2 * J z 1 2 +
      (-8) * J z 2 1 = 0 := by
  have hS : S z [(-2 * (1 + z) - 3, 2, 2), (-2 * (1 + z), 2, 3), (4, 1, 1), (2, 1, 2),
      (-8, 2, 1)] = 0 := by
    rw [← (P_integral hz _).2]
    have hk := cont_ker hz
    refine ftc_zero (fun r : ℝ => 3 * ((1 - (r : 𝕜)) ^ 3 * ((r : 𝕜) ^ 2 *
      (clockRadialKernel z r * (2 + clockRadialKernel z r))))) _ ?_ ?_ (by simp) (by simp)
    · intro r hr
      have hg := hasDerivAt_ker hz hr
      have hr' := hasDerivAt_ofReal' (𝕜 := 𝕜) r
      have hA : HasDerivAt (fun r : ℝ => 1 - (r : 𝕜)) (0 - 1) r :=
        (hasDerivAt_const r (1 : 𝕜)).sub hr'
      refine (((hA.pow 3).mul ((hr'.pow 2).mul (hg.mul (hg.const_add 2)))).const_mul
        3).congr_deriv ?_
      have hg1 : clockRadialKernel z r * (1 + z * (r : 𝕜)) = 1 := by
        unfold clockRadialKernel; exact inv_mul_cancel₀ (kernel_ne hz hr)
      simp only [P, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        RCLike.real_smul_eq_coe_mul, Pi.mul_apply, Pi.pow_apply]
      push_cast
      linear_combination (3 * (1 - (r : 𝕜)) ^ 2 * 2 * (r : 𝕜) ^ 2 * clockRadialKernel z r *
        (1 + clockRadialKernel z r)) * hg1
    · show ContinuousOn (fun r : ℝ => (-2 * (1 + z) - 3) * ((r : 𝕜) ^ 2 * clockRadialKernel z r ^ 2) +
        ((-2 * (1 + z)) * ((r : 𝕜) ^ 2 * clockRadialKernel z r ^ 3) +
        ((4 : 𝕜) * ((r : 𝕜) ^ 1 * clockRadialKernel z r ^ 1) +
        ((2 : 𝕜) * ((r : 𝕜) ^ 1 * clockRadialKernel z r ^ 2) +
        ((-8 : 𝕜) * ((r : 𝕜) ^ 2 * clockRadialKernel z r ^ 1) + 0))))) _
      fun_prop
  simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hS
  linear_combination hS

private lemma H_eq (z : 𝕜) : clockHProfile z = J z 0 1 := by
  simp [clockHProfile, J]

private lemma C_eq (z : 𝕜) : clockCycleProfile z = J z 1 1 := by
  simp [clockCycleProfile, J]

private lemma M_eq {z : 𝕜} (hz : ‖z‖ < 1) : clockMCircProfile z = 2 * J z 1 1 + J z 1 2 := by
  have h := (P_integral hz [(2, 1, 1), (1, 1, 2)]).2
  simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  simp only [one_mul, add_zero] at h
  rw [← h]
  unfold clockMCircProfile
  congr 1
  funext r
  simp only [P, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma V_eq {z : 𝕜} (hz : ‖z‖ < 1) :
    clockVolumeProfile z = J z 1 1 + 2 * J z 2 1 + J z 2 2 := by
  have h := (P_integral hz [(1, 1, 1), (2, 2, 1), (1, 2, 2)]).2
  simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  simp only [one_mul, add_zero] at h
  rw [← add_assoc] at h
  rw [← h]
  unfold clockVolumeProfile
  congr 1
  funext r
  simp only [P, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma hasDerivAt_H {z : 𝕜} (hz : ‖z‖ < 1) :
    HasDerivAt clockHProfile (-J z 1 2) z := by
  have h := hasDerivAt_J hz 0 1 le_rfl
  have e : clockHProfile = fun w : 𝕜 => J w 0 1 := funext H_eq
  rw [e]
  simpa using h

private lemma hasDerivAt_M {z : 𝕜} (hz : ‖z‖ < 1) :
    HasDerivAt clockMCircProfile (2 * (-J z 2 2) + (-2) * J z 2 3) z := by
  have h1 : HasDerivAt (fun w : 𝕜 => J w 1 1) (-J z 2 2) z := by
    simpa using hasDerivAt_J hz 1 1 le_rfl
  have h2 : HasDerivAt (fun w : 𝕜 => J w 1 2) (-2 * J z 2 3) z := by
    simpa using hasDerivAt_J hz 1 2 (by norm_num)
  have h := (h1.const_mul 2).add h2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  exact M_eq hw

private lemma relH {z : 𝕜} (hz : ‖z‖ < 1) : J z 0 0 - J z 0 1 = z * J z 1 1 := by
  have h := S_congr hz [(1, 0, 0), (-1, 0, 1)] [(z, 1, 1)] (by
    intro r hr
    have hg1 : clockRadialKernel z r * (1 + z * (r : 𝕜)) = 1 := by
      unfold clockRadialKernel; exact inv_mul_cancel₀ (kernel_ne hz hr)
    simp only [P, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination (-1) * hg1)
  simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  linear_combination h

private lemma relM {z : 𝕜} (hz : ‖z‖ < 1) :
    3 * J z 1 0 - 2 * J z 1 1 - J z 1 2 = z * (3 * J z 2 1 + J z 2 2) := by
  have h := S_congr hz [(3, 1, 0), (-2, 1, 1), (-1, 1, 2)] [(3 * z, 2, 1), (z, 2, 2)] (by
    intro r hr
    have hg1 : clockRadialKernel z r * (1 + z * (r : 𝕜)) = 1 := by
      unfold clockRadialKernel; exact inv_mul_cancel₀ (kernel_ne hz hr)
    simp only [P, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination (-(r : 𝕜) * (3 + clockRadialKernel z r)) * hg1)
  simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  linear_combination h

private lemma diffH {z : 𝕜} (hz : ‖z‖ < 1) :
    (if z = 0 then -deriv clockHProfile 0 else (clockHProfile 0 - clockHProfile z) / z) =
      J z 1 1 := by
  by_cases h0 : z = 0
  · subst h0
    simp only [↓reduceIte]
    rw [(hasDerivAt_H (by simp)).deriv, neg_neg, J_zero (0 : 𝕜) 1 2,
      J_zero (0 : 𝕜) 1 1]
  · simp only [h0, ↓reduceIte]
    rw [H_eq, H_eq, J_zero z 0 1, div_eq_iff h0]
    linear_combination relH hz

private lemma diffM {z : 𝕜} (hz : ‖z‖ < 1) :
    (if z = 0 then -deriv clockMCircProfile 0 else (clockMCircProfile 0 - clockMCircProfile z) / z) =
      3 * J z 2 1 + J z 2 2 := by
  by_cases h0 : z = 0
  · subst h0
    simp only [↓reduceIte]
    rw [(hasDerivAt_M (by simp)).deriv]
    rw [J_zero (0 : 𝕜) 2 2, J_zero (0 : 𝕜) 2 3, J_zero (0 : 𝕜) 2 1]
    ring
  · simp only [h0, ↓reduceIte]
    rw [M_eq (by simp), M_eq hz, J_zero z 1 1, J_zero z 1 2, div_eq_iff h0]
    linear_combination relM hz

end Basic

end Auxiliary666

/-- The radial pushforward input is the leading hypothesis but is not needed by this proof, which
integrates directly against the radial measure. -/
theorem clock_stationary_profile_equations_of_inputs
    (h_clock_radial_profile_pushforward_integral :
      ∀ (𝕜 : Type*) [RCLike 𝕜] (Φ : ℝ → 𝕜), Measurable Φ →
        Integrable Φ clockRadialMeasure →
        Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
        (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
          ∫ r, Φ r ∂clockRadialMeasure) :
    (∀ (𝕜 : Type) [RCLike 𝕜] (z : 𝕜), ‖z‖ < 1 →
      let H : 𝕜 → 𝕜 := clockHProfile
      let M : 𝕜 → 𝕜 := clockMCircProfile
      let diff (F : 𝕜 → 𝕜) := if z = 0 then -deriv F 0 else (F 0 - F z) / z
      DifferentiableAt 𝕜 H z ∧ DifferentiableAt 𝕜 M z ∧
      (1 + z) * deriv H z + H z = 2 * diff H + clockCycleProfile z ∧
      (1 + z) * deriv M z + 2 * M z =
        2 * diff M + clockVolumeProfile z - clockCycleProfile z) := by
  have _ := h_clock_radial_profile_pushforward_integral
  intro 𝕜 _ z hz
  dsimp only
  refine ⟨(Auxiliary666.hasDerivAt_H hz).differentiableAt, (Auxiliary666.hasDerivAt_M hz).differentiableAt, ?_, ?_⟩
  · rw [(Auxiliary666.hasDerivAt_H hz).deriv, Auxiliary666.diffH hz, Auxiliary666.H_eq, Auxiliary666.C_eq]
    linear_combination Auxiliary666.R1 hz
  · rw [(Auxiliary666.hasDerivAt_M hz).deriv, Auxiliary666.diffM hz, Auxiliary666.M_eq hz, Auxiliary666.V_eq hz, Auxiliary666.C_eq]
    linear_combination Auxiliary666.R2 hz

end Z6
