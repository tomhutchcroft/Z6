module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Assembly.GForcingIdentity
import Z6.Bridge.Moments
import Z6.Common.FlowRatesContinuous
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Proofs.ClockTransportIntegralsContDiffNearZero
import Z6.Proofs.FullAttachmentOperatorTransportAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Analytic estimates for the clock integrals

The clock polynomials are bounded by one on an open disk containing the filter disk. Dominated
differentiation gives the analytic extensions of the time integrals.
-/

public section

open MeasureTheory Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Topology

namespace Z6
namespace ClockIntegratedErrorsOnFilterDisk

noncomputable section

@[expose] def U : Set ℂ := Metric.ball (1 / 4 : ℂ) (3 / 16)
@[expose] def D : Set ℂ := Metric.closedBall (1 / 4 : ℂ) (1 / 8)

theorem disk_subset : D ⊆ U :=
  Metric.closedBall_subset_ball (by norm_num)

private theorem norm_le_half {z : ℂ} (hz : z ∈ insert 0 U) : ‖z‖ ≤ 1 / 2 := by
  rcases eq_or_mem_of_mem_insert hz with rfl | hz
  · simp
  have hd := Metric.mem_ball.mp hz
  rw [dist_eq_norm] at hd
  have he : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num [norm_div]
  calc
    ‖z‖ = ‖(z - 1 / 4) + 1 / 4‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

private theorem kernel_denom {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 1 / 2 ≤ ‖1 + z * (r : ℂ)‖ := by
  have hp : ‖z * (r : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hr.2 |>.trans hz
  have h := norm_sub_le (1 + z * (r : ℂ)) (z * (r : ℂ))
  rw [add_sub_cancel_right, norm_one] at h
  linarith

private theorem kernel_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ‖clockRadialKernel z r‖ ≤ 2 := by
  rw [clockRadialKernel, norm_inv]
  have hd := kernel_denom hz hr
  calc
    _ ≤ (1 / 2 : ℝ)⁻¹ := (inv_le_inv₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hd)
      (by norm_num)).2 hd
    _ = 2 := by norm_num

private theorem kernel_deriv {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun z => clockRadialKernel z r)
      (-(r : ℂ) * clockRadialKernel z r ^ 2) z := by
  have hn : 1 + z * (r : ℂ) ≠ 0 := by
    exact norm_pos_iff.mp (by linarith [kernel_denom hz hr])
  have h := ((hasDerivAt_id z).mul_const (r : ℂ)).const_add 1 |>.inv hn
  convert h using 1
  · ext w
    rfl
  · simp [clockRadialKernel, div_eq_mul_inv, inv_pow]

private theorem radial_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hm : ∀ᵐ r ∂μ, r ∈ Icc (0 : ℝ) 1)
    {p : ℝ → ℂ} (hp : Measurable p) (hp₁ : ∀ r ∈ Icc (0 : ℝ) 1, ‖p r‖ ≤ 1)
    {k : ℕ} (hk : k = 1 ∨ k = 2) :
    (∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      Integrable (fun r => p r * clockRadialKernel z r ^ k) μ ∧
      ‖∫ r, p r * clockRadialKernel z r ^ k ∂μ‖ ≤ (2 : ℝ) ^ k * μ.real univ) ∧
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ r, p r * clockRadialKernel z r ^ k ∂μ) U := by
  let F (z : ℂ) (r : ℝ) := p r * clockRadialKernel z r ^ k
  let F' (z : ℂ) (r : ℝ) :=
    p r * ((k : ℂ) * clockRadialKernel z r ^ (k - 1) * (-(r : ℂ) * clockRadialKernel z r ^ 2))
  have hF (z : ℂ) : Measurable (F z) := by
    exact hp.mul ((measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable)).inv.pow_const _)
  have hnorm (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : ∀ᵐ r ∂μ, ‖F z r‖ ≤ (2 : ℝ) ^ k := by
    filter_upwards [hm] with r hr
    rw [show F z r = p r * clockRadialKernel z r ^ k from rfl, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hp₁ r hr)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (kernel_bound hz hr) _)
  have hint (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : Integrable (F z) μ :=
    (integrable_const ((2 : ℝ) ^ k)).mono' (hF z).aestronglyMeasurable (hnorm z hz)
  refine ⟨fun z hz => ⟨hint z hz, ?_⟩, ?_⟩
  · exact norm_integral_le_of_norm_le_const (hnorm z hz)
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  have hz' := norm_le_half (mem_insert_of_mem _ hz)
  have hmeas' : Measurable (F' z) := by
    have hker : Measurable (clockRadialKernel z) := by unfold clockRadialKernel; fun_prop
    exact hp.mul ((measurable_const.mul (hker.pow_const _)).mul
      (Complex.continuous_ofReal.measurable.neg.mul (hker.pow_const _)))
  have hb : ∀ᵐ r ∂μ, ∀ w ∈ U, ‖F' w r‖ ≤ (16 : ℝ) := by
    filter_upwards [hm] with r hr w hw
    have hker := kernel_bound (norm_le_half (mem_insert_of_mem _ hw)) hr
    have hp' := hp₁ r hr
    have hr' : ‖(r : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr.1] using hr.2
    rcases hk with rfl | rfl
    · simp only [F', norm_mul, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, norm_neg, norm_pow]
      calc
        _ ≤ 1 * (1 * (2 : ℝ) ^ 2) :=
          mul_le_mul hp' (mul_le_mul hr' (pow_le_pow_left₀ (norm_nonneg _) hker _)
            (by positivity) zero_le_one) (by positivity) zero_le_one
        _ ≤ 16 := by norm_num
    · simp only [F', norm_mul, Nat.cast_ofNat, Complex.norm_ofNat, show 2 - 1 = 1 by decide, pow_one, norm_neg, norm_pow]
      calc
        _ ≤ 1 * (2 * 2 * (1 * (2 : ℝ) ^ 2)) := by gcongr
        _ = 16 := by norm_num
  have hd : ∀ᵐ r ∂μ, ∀ w ∈ U, HasDerivAt (F · r) (F' w r) w := by
    filter_upwards [hm] with r hr w hw
    exact ((kernel_deriv (norm_le_half (mem_insert_of_mem _ hw)) hr).pow k).const_mul (p r)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds hz)
    (Eventually.of_forall fun w => (hF w).aestronglyMeasurable) (hint z hz')
    hmeas'.aestronglyMeasurable hb (integrable_const 16) hd).2.differentiableAt.differentiableWithinAt

private theorem test_base {n : ℝ} (hn : 1 / 4 ≤ n) {z : ℂ} (hz : z ∈ U) :
    ‖1 - z / (n : ℂ)‖ ≤ 1 - 1 / (16 * n) := by
  have hn₀ : 0 < n := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hn
  have hne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₀.ne'
  have he : (1 : ℂ) - z / (n : ℂ) =
      ((1 - (1 / 4) / n : ℝ) : ℂ) - (z - 1 / 4) / (n : ℂ) := by
    push_cast
    field_simp
    ring
  have hz' : ‖z - 1 / 4‖ < 3 / 16 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
  have h₁ : 0 ≤ 1 - (1 / 4) / n := sub_nonneg.mpr ((div_le_one hn₀).2 hn)
  calc
    _ ≤ ‖((1 - (1 / 4) / n : ℝ) : ℂ)‖ + ‖(z - 1 / 4) / (n : ℂ)‖ :=
      he ▸ norm_sub_le _ _
    _ ≤ (1 - (1 / 4) / n) + (3 / 16) / n := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h₁,
        Real.norm_of_nonneg hn₀.le]
      exact add_le_add_right (div_le_div_of_nonneg_right hz'.le hn₀.le) _
    _ = _ := by ring

private theorem test_bound {n : ℝ} (hn : 1 / 4 ≤ n) {z : ℂ} (hz : z ∈ insert 0 U)
    (N : ℕ) : ‖clockTest n z N‖ ≤ 1 := by
  rcases eq_or_mem_of_mem_insert hz with rfl | hz
  · simp [clockTest]
  rw [clockTest, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ((test_base hn hz).trans (sub_le_self _ (by positivity)))

private def testDerivative (n : ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  (N : ℂ) * (1 - z / (n : ℂ)) ^ (N - 1) * (-(n : ℂ)⁻¹)

private theorem hasDerivAt_clockTest (n : ℝ) (z : ℂ) (N : ℕ) :
    HasDerivAt (fun z => clockTest n z N) (testDerivative n z N) z := by
  convert (((hasDerivAt_id z).mul_const ((n : ℂ)⁻¹)).const_sub 1).pow N using 1
  · ext w
    simp [clockTest, div_eq_mul_inv]
  · simp [testDerivative, div_eq_mul_inv]

private theorem testDerivative_bound {n : ℝ} (hn : 1 / 4 ≤ n) {z : ℂ} (hz : z ∈ U)
    (N : ℕ) : ‖testDerivative n z N‖ ≤ 16 := by
  let q := ‖1 - z / (n : ℂ)‖
  have hq : 0 ≤ q := norm_nonneg _
  have hn₀ : 0 < n := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hn
  have hgap : 1 / (16 * n) ≤ 1 - q := by linarith [test_base hn hz]
  have hq₁ : q ≤ 1 := by linarith [show 0 ≤ 1 / (16 * n) by positivity]
  have hs : (N : ℝ) * q ^ (N - 1) ≤ ∑ j ∈ Finset.range N, q ^ j := by
    calc
      _ = ∑ _ ∈ Finset.range N, q ^ (N - 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one hq hq₁ (by
        have := Finset.mem_range.mp hj
        omega)
  rw [testDerivative, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hn₀.le]
  have hg := mul_le_mul hs hgap (by positivity) (by positivity)
  rw [geom_sum_mul_neg] at hg
  change (N : ℝ) * q ^ (N - 1) * n⁻¹ ≤ 16
  have h := (mul_le_mul_of_nonneg_right hg (show 0 ≤ (16 : ℝ) by norm_num)).trans
    (show (1 - q ^ N) * 16 ≤ 16 by nlinarith [pow_nonneg hq N])
  convert h using 1
  simp
  field_simp

private theorem transform_regular {n : ℝ} (hn : 1 / 4 ≤ n) {μ : Measure ℕ} [IsFiniteMeasure μ] :
    (∀ z ∈ insert 0 U, Integrable (clockTest n z) μ ∧
      ‖∫ N, clockTest n z N ∂μ‖ ≤ μ.real univ) ∧
    (∀ z ∈ U, Integrable (testDerivative n z) μ ∧
      ‖∫ N, testDerivative n z N ∂μ‖ ≤ 16 * μ.real univ ∧
      HasDerivAt (fun w => ∫ N, clockTest n w N ∂μ) (∫ N, testDerivative n z N ∂μ) z) := by
  have hi (z : ℂ) (hz : z ∈ insert 0 U) : Integrable (clockTest n z) μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ (test_bound hn hz))
  refine ⟨fun z hz => ⟨hi z hz, ?_⟩, fun z hz => ?_⟩
  · simpa only [one_mul] using norm_integral_le_of_norm_le_const (ae_of_all μ (test_bound hn hz))
  obtain ⟨hi', hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds hz)
    (Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable)
    (hi z (mem_insert_of_mem _ hz))
    (measurable_of_countable (testDerivative n z)).aestronglyMeasurable
    (ae_of_all μ fun N w hw => testDerivative_bound hn hw N) (integrable_const 16)
    (ae_of_all μ fun N w _ => hasDerivAt_clockTest n w N)
  exact ⟨hi', norm_integral_le_of_norm_le_const (ae_of_all μ (testDerivative_bound hn hz)), hd⟩

private theorem weighted_transform {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {w : α → ℝ} {n : α → ℝ} {μ : α → Measure ℕ} {A : ℝ}
    (hw : Integrable w ν) (hw₀ : ∀ᵐ a ∂ν, 0 ≤ w a)
    (hb : ∀ᵐ a ∂ν, 1 / 4 ≤ n a ∧ μ a univ < ⊤ ∧ (μ a).real univ ≤ A)
    (hval : ∀ z ∈ insert 0 U, AEStronglyMeasurable
      (fun a => ∫ N, clockTest (n a) z N ∂μ a) ν)
    (hder : ∀ z ∈ U, AEStronglyMeasurable
      (fun a => ∫ N, testDerivative (n a) z N ∂μ a) ν) :
    let F (z : ℂ) (a : α) := (w a : ℂ) * ∫ N, clockTest (n a) z N ∂μ a
    (∀ z ∈ insert 0 U, Integrable (F z) ν ∧ ‖∫ a, F z a ∂ν‖ ≤ A * ∫ a, w a ∂ν) ∧
      AnalyticOnNhd ℂ (fun z => ∫ a, F z a ∂ν) U := by
  intro F
  let F' (z : ℂ) (a : α) := (w a : ℂ) * ∫ N, testDerivative (n a) z N ∂μ a
  have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hF (z : ℂ) (hz : z ∈ insert 0 U) : AEStronglyMeasurable (F z) ν :=
    hm.mul (hval z hz)
  have hn (z : ℂ) (hz : z ∈ insert 0 U) : ∀ᵐ a ∂ν, ‖F z a‖ ≤ w a * A := by
    filter_upwards [hw₀, hb] with a ha h
    let : IsFiniteMeasure (μ a) := ⟨h.2.1⟩
    change ‖(w a : ℂ) * _‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (((transform_regular h.1).1 z hz).2.trans h.2.2) ha
  have hi (z : ℂ) (hz : z ∈ insert 0 U) : Integrable (F z) ν :=
    (hw.mul_const A).mono' (hF z hz) (hn z hz)
  refine ⟨fun z hz => ⟨hi z hz, ?_⟩, ?_⟩
  · have h := norm_integral_le_of_norm_le (hw.mul_const A) (hn z hz)
    rwa [integral_mul_const, mul_comm _ A] at h
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  have hg : ∀ᵐ a ∂ν, ∀ x ∈ U, ‖F' x a‖ ≤ w a * (16 * A) := by
    filter_upwards [hw₀, hb] with a ha h x hx
    let : IsFiniteMeasure (μ a) := ⟨h.2.1⟩
    change ‖(w a : ℂ) * _‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (((transform_regular h.1).2 x hx).2.1.trans
      (mul_le_mul_of_nonneg_left h.2.2 (by norm_num))) ha
  have hd : ∀ᵐ a ∂ν, ∀ x ∈ U, HasDerivAt (F · a) (F' x a) x := by
    filter_upwards [hb] with a h x hx
    let : IsFiniteMeasure (μ a) := ⟨h.2.1⟩
    exact ((transform_regular h.1).2 x hx).2.2.const_mul (w a : ℂ)
  have hU : ∀ᶠ x in 𝓝 z, x ∈ U := Metric.isOpen_ball.mem_nhds hz
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds hz)
    (hU.mono fun x hx => hF x (mem_insert_of_mem _ hx))
    (hi z (mem_insert_of_mem _ hz)) (hm.mul (hder z hz)) hg (hw.mul_const (16 * A)) hd).2.differentiableAt.differentiableWithinAt

private theorem atom_integral_measurable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {μ : α → Measure ℕ} {f : α → ℕ → ℂ}
    (hμ : ∀ N : ℕ, AEStronglyMeasurable (fun a => (μ a).real {N}) ν)
    (hf : ∀ N, AEStronglyMeasurable (f · N) ν)
    (hi : ∀ᵐ a ∂ν, Integrable (f a) (μ a)) :
    AEStronglyMeasurable (fun a => ∫ N, f a N ∂μ a) ν := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k a => ∑ N ∈ Finset.range k, (μ a).real {N} • f a N)
  · intro k
    convert (Finset.aestronglyMeasurable_sum (Finset.range k) fun N _ =>
      (hμ N).smul (hf N)) using 1
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply']
  · filter_upwards [hi] with a ha
    have hsum := Measure.sum_smul_dirac (μ a)
    have hh := hasSum_integral_measure (μ := fun N => μ a {N} • Measure.dirac N)
      (hsum ▸ ha)
    rw [hsum] at hh
    simpa only [integral_smul_measure, integral_dirac, Measure.real] using hh.tendsto_sum_nat

theorem radial_profiles :
    (∀ z ∈ insert 0 U, ‖clockHProfile z‖ ≤ 2 ∧ ‖clockMCircProfile z‖ ≤ 8) ∧
    AnalyticOnNhd ℂ (clockHProfile : ℂ → ℂ) U ∧
    AnalyticOnNhd ℂ (clockMCircProfile : ℂ → ℂ) U := by
  have hmass : clockRadialMeasure univ = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    simpa [clockHProfile, clockRadialKernel, integral_const, Measure.real] using clockHProfile_zero
  let : IsFiniteMeasure clockRadialMeasure := ⟨by simp [hmass]⟩
  have hreal : clockRadialMeasure.real univ = 1 := by simp [Measure.real, hmass]
  have hmem : ∀ᵐ r ∂clockRadialMeasure, r ∈ Icc (0 : ℝ) 1 := by
    have h : ∀ᵐ r ∂clockRadialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
      unfold clockRadialMeasure
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
    exact h.mono fun _ hr => Ioo_subset_Icc_self hr
  have hweight (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖(r : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr.1] using hr.2
  obtain ⟨hH, hHa⟩ := radial_integral hmem (measurable_const (a := (1 : ℂ)))
    (fun _ _ => by simp) (Or.inl rfl : (1 : ℕ) = 1 ∨ 1 = 2)
  obtain ⟨hM₁, hM₁a⟩ := radial_integral hmem Complex.continuous_ofReal.measurable hweight
    (Or.inl rfl : (1 : ℕ) = 1 ∨ 1 = 2)
  obtain ⟨hM₂, hM₂a⟩ := radial_integral hmem Complex.continuous_ofReal.measurable hweight
    (Or.inr rfl : (2 : ℕ) = 1 ∨ 2 = 2)
  have he (z : ℂ) (hz : z ∈ insert 0 U) :
      clockMCircProfile z =
        2 * (∫ r, (r : ℂ) * clockRadialKernel z r ^ 1 ∂clockRadialMeasure) +
          ∫ r, (r : ℂ) * clockRadialKernel z r ^ 2 ∂clockRadialMeasure := by
    have h₁ : Integrable (fun r : ℝ => (r : ℂ) * clockRadialKernel z r) clockRadialMeasure :=
      by simpa only [pow_one] using (hM₁ z (norm_le_half hz)).1
    have h₂ := (hM₂ z (norm_le_half hz)).1
    rw [clockMCircProfile]
    simp only [pow_one]
    calc
      _ = ∫ r : ℝ, 2 * ((r : ℂ) * clockRadialKernel z r) +
          (r : ℂ) * clockRadialKernel z r ^ 2 ∂clockRadialMeasure := by
        apply integral_congr_ae
        filter_upwards with r
        change (r : ℂ) * (2 * clockRadialKernel z r + clockRadialKernel z r ^ 2) =
          2 * ((r : ℂ) * clockRadialKernel z r) + (r : ℂ) * clockRadialKernel z r ^ 2
        rw [mul_add, mul_left_comm (r : ℂ) (2 : ℂ)]
      _ = _ := by rw [integral_add (h₁.const_mul (2 : ℂ)) h₂, integral_const_mul]
  refine ⟨fun z hz => ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [clockHProfile, hreal] using (hH z (norm_le_half hz)).2
  · rw [he z hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    have h₁ : ‖∫ r, (r : ℂ) * clockRadialKernel z r ^ 1 ∂clockRadialMeasure‖ ≤ 2 := by
      simpa [hreal] using (hM₁ z (norm_le_half hz)).2
    have h₂ : ‖∫ r, (r : ℂ) * clockRadialKernel z r ^ 2 ∂clockRadialMeasure‖ ≤ 4 := by
      simpa only [hreal, mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num] using (hM₂ z (norm_le_half hz)).2
    linarith
  · convert hHa using 1
    funext z
    simp [clockHProfile]
  · exact ((analyticOnNhd_const.mul hM₁a).add hM₂a).congr Metric.isOpen_ball
      (fun z hz => (he z (mem_insert_of_mem _ hz)).symm)

theorem radial_boundary {p : ℝ → ℂ} (hp : Measurable p)
    (hp₁ : ∀ r ∈ Icc (0 : ℝ) 1, ‖p r‖ ≤ 1) :
    let K (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, p r * clockRadialKernel z r
    (∀ z ∈ insert 0 U,
      IntervalIntegrable (fun r => p r * clockRadialKernel z r) volume 0 1 ∧ ‖K z‖ ≤ 4) ∧
    AnalyticOnNhd ℂ K U := by
  intro K
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hmem : ∀ᵐ r ∂μ, r ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => Ioc_subset_Icc_self hr
  have hmass : μ.real univ = 1 := by simp [μ, Measure.real, Real.volume_Ioc]
  obtain ⟨hi, ha⟩ := radial_integral hmem hp hp₁ (Or.inl rfl : (1 : ℕ) = 1 ∨ 1 = 2)
  simp only [pow_one] at hi ha
  refine ⟨fun z hz => ⟨?_, ?_⟩, ?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hi z (norm_le_half hz)).1
  · have hb := (hi z (norm_le_half hz)).2
    rw [hmass, mul_one] at hb
    dsimp only [K]
    rw [intervalIntegral.integral_of_le zero_le_one, norm_mul, Complex.norm_ofNat]
    linarith
  · simpa only [K, intervalIntegral.integral_of_le zero_le_one] using analyticOnNhd_const.mul ha

private theorem measurable_percolation_expectation (L : ℕ) (F : ℝ≥0 → (Bond → Bool) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun b => ∫⁻ config, F b config ∂percolationMeasure L b := by
  open PercLib.Percolation.Bond in
  let q := intensityProfile (Bridge.boxKernel L)
  let cfg := fun (p : ℝ≥0 × (Sym2 Site → unitInterval)) =>
    Bridge.toBondConfig {e | p.2 e ≤ q p.1 e}
  have hm : Measurable cfg := by
    apply Bridge.measurable_toBondConfig.comp
    apply measurable_set_iff.mpr
    intro e
    apply measurableSet_setOfPred.mp
    change MeasurableSet {p : ℝ≥0 × (Sym2 Site → unitInterval) | (p.2 e : ℝ) ≤ (q p.1 e : ℝ)}
    exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply e).comp measurable_snd))
      ((PercLib.Percolation.Bond.continuous_intensityProfile (Bridge.boxKernel L) e).measurable.comp
        measurable_fst)
  let ν := Measure.infinitePi fun _ : Sym2 Site => (volume : Measure unitInterval)
  have hμ (b : ℝ≥0) : percolationMeasure L b = ν.map (fun u => cfg (b, u)) := by
    rw [Bridge.percolationMeasure_eq_map]
    change (PercLib.Probability.prodBernoulli (q b)).map _ = _
    rw [← PercLib.Probability.infinitePi_volume_map_setOf_le_eq_prodBernoulli,
      Measure.map_map Bridge.measurable_toBondConfig]
    · rfl
    · exact measurable_set_iff.mpr fun e => ((measurable_pi_apply e) measurableSet_Iic).mem
  convert (hF.comp (measurable_fst.prodMk hm)).lintegral_prod_right' (ν := ν) using 1
  funext b
  rw [hμ, lintegral_map (show Measurable (F b) from hF.comp measurable_prodMk_left)
    (show Measurable (fun u => cfg (b, u)) from hm.comp measurable_prodMk_left)]
  rfl

theorem measurable_clock_measures (L : ℕ) :
    (∀ S : Set ℕ, Measurable fun β => clockH L β S) ∧
    (∀ S : Set ℕ, Measurable fun β => clockM L β S) := by
  have hE {f : (Bond → Bool) → ℝ≥0∞} (hf : Measurable f) :
      Measurable fun β => lintegral (percolationMeasure L β) f :=
    measurable_percolation_expectation L (fun _ => f) (hf.comp measurable_snd)
  have hoff (F : Finset Site) (k l : ℕ) (x y : Site) :
      Measurable fun β => offDeficit L β F k l x y := by
    have hm (n : ℕ) (z : Site) :
        Measurable fun config => ((clusterOff F config z).encard : ℝ≥0∞) ^ n :=
      (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' F z)).pow_const n
    have hs : MeasurableSet {config | clusterOff F config x ≠ clusterOff F config y} := by
      have e : {config | clusterOff F config x = clusterOff F config y} =
          ⋂ z : Site, {config | z ∈ clusterOff F config x ↔ z ∈ clusterOff F config y} := by
        ext config
        simp only [mem_ofPred_eq, mem_iInter]
        exact Set.ext_iff
      change MeasurableSet {config | clusterOff F config x = clusterOff F config y}ᶜ
      rw [e]
      exact (MeasurableSet.iInter fun z =>
        (Auxiliary47.measurable_clusterOff' F x (measurableSet_mem z)).iff
          (Auxiliary47.measurable_clusterOff' F y (measurableSet_mem z))).compl
    unfold offDeficit offMoment
    simp_rw [← lintegral_indicator hs]
    exact ((hE (hm k x)).ennreal_toReal.mul (hE (hm l y)).ennreal_toReal).sub
      (hE (((hm k x).mul (hm l y)).indicator hs)).ennreal_toReal
  have hdef (F : Finset Site) (k l : ℕ+) (b c : Site) :
      Measurable fun β => clockDeficit L β F k l b c := by
    unfold clockDeficit F18.contactSum
    exact Measurable.tsum fun x => Measurable.tsum fun y =>
      measurable_const.mul (hoff F k l x y)
  have hseed (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
      Measurable fun β => F18.seedClockMass L β F E b c N := by
    simp_rw [Auxiliary629.mass_atom]
    exact hE (Auxiliary629.atom_meas F E b c N)
  have hsum {α : Type} [MeasurableSpace α]
      (K : ℝ≥0 → Finset Site → Finset Bond → Site → Site → ℕ → Measure α)
      {S : Set α} (hs : MeasurableSet S)
      (hK : ∀ F E b c N, Measurable fun β => K β F E b c N S) :
      Measurable fun β => F18.seedClockSum L β (K β) S := by
    simp only [F18.seedClockSum, Measure.sum_apply _ hs, sum_apply, smul_apply, smul_eq_mul]
    exact Measurable.tsum fun F => Finset.measurable_fun_sum _ fun E _ =>
      Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
        Measurable.tsum fun N => (hseed F E b c N).mul (hK F E b c N)
  have hseedH (S : Set (Finset Site × ℕ)) (hs : MeasurableSet S) :
      Measurable fun β => clockSeedH L β S := by
    unfold clockSeedH
    refine hsum (fun β F _ b c N =>
      ENNReal.ofReal (clockDeficit L β F 1 1 b c) • Measure.dirac (F, N)) hs ?_
    intro F _ b c _
    exact (hdef F 1 1 b c).ennreal_ofReal.mul_const _
  have hH (S : Set ℕ) : Measurable fun β => clockMuH L β S := by
    have hs := S.to_countable.measurableSet
    simpa only [clockMuH, Measure.map_apply measurable_snd hs] using
      hseedH (Prod.snd ⁻¹' S) (measurable_snd hs)
  have hZH (S : Set ℕ) : Measurable fun β => clockMuZH L β S := by
    have hs := S.to_countable.measurableSet
    simp only [clockMuZH, Measure.map_apply measurable_snd hs,
      withDensity_apply _ (measurable_snd hs)]
    simp_rw [← lintegral_indicator (measurable_snd hs), lintegral_countable']
    exact Measurable.tsum fun p => measurable_const.mul (hseedH {p} (measurableSet_singleton p))
  have hK (S : Set ℕ) : Measurable fun β => clockMuK L β S := by
    unfold clockMuK
    refine hsum (fun β F _ b c N =>
      ENNReal.ofReal (clockDeficit L β F 1 2 b c) • Measure.dirac N) S.to_countable.measurableSet ?_
    intro F _ b c _
    exact (hdef F 1 2 b c).ennreal_ofReal.mul_const _
  have hzeta : Measurable (zetaReal L) := by
    have hm : Measurable (volumeSecondMoment L) :=
      hE ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).pow_const 2)
    exact (hm.ennreal_toReal.comp measurable_real_toNNReal).div (Auxiliary121.meas_chi L)
  have hlambda : Measurable (flowLambda L) := by
    have hm : Measurable (spatialSecondMoment L) := by
      unfold spatialSecondMoment
      simp_rw [Bridge.tsum_cluster_eq_indicator]
      exact hE (Bridge.measurable_tsum_indicator_sqLength.comp (Bridge.measurable_cluster 0))
    have hχ := Auxiliary121.meas_chi L
    have hS : Measurable (flowS L) :=
      ((hm.ennreal_toReal.comp measurable_real_toNNReal).div hχ).div hχ
    have hV : Measurable (flowV L) := hzeta.div (hχ.pow_const 2)
    exact measurable_const.mul ((hV.pow_const 2).div (hS.pow_const 3))
  have hU : Measurable fun β => cycleUnitU L β 2 := by
    simp_rw [cycleUnitU_two]
    exact ((((Auxiliary121.meas_G L).pow_const 2).mul ((Auxiliary121.meas_chi L).pow_const 3)).mul
      hlambda).comp NNReal.continuous_coe.measurable
  have hZ := hzeta.comp NNReal.continuous_coe.measurable
  have h := (hU.mul hZ).inv.ennreal_ofReal
  refine ⟨fun S => ?_, fun S => ?_⟩
  · convert hU.inv.ennreal_ofReal.mul (hH S) using 1
    funext x
    simp only [clockH, smul_apply, smul_eq_mul, Pi.mul_apply, Pi.inv_apply]
  · convert (h.mul (hZH S)).add (h.mul (hK S)) using 1
    funext x
    simp only [clockM, clockK, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
      Pi.add_apply, Pi.inv_apply, Function.comp_apply]

private theorem measurable_clockScale (L : ℕ) :
    Measurable (clockScale L) := by
  have hc : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hsw : Measurable (switchingFactor L) := by
    unfold switchingFactor
    fun_prop
  exact (((Auxiliary121.meas_G L).mul (Auxiliary121.meas_chi L)).comp hc).div hsw

private theorem strict_time {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a < flowTime L b := by
  have h (x : ℝ) (hx : x ∈ Icc a b) :
      ContinuousAt (flowTime L) x ∧ 0 < deriv (flowTime L) x := by
    have hx₀ := ha.trans_le hx.1
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    have hχ := chiReal_pos hxc
    have hG := Auxiliary243.flowG_pos hL (β := x.toNNReal) hxc
    rw [Real.coe_toNNReal x hx₀.le] at hG
    refine ⟨((Auxiliary269.analyticOnNhd_chiReal L x ⟨hx₀, hxc⟩).continuousAt.log hχ.ne'), ?_⟩
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_flowTime hx₀.le hxc]
    exact mul_pos hG hχ
  exact (strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x hx => (h x hx).1.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).2))
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

theorem weighted_interval {L : ℕ} (hL : 1 ≤ L) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L) (f : ℝ≥0 → ℝ) :
    F18.weightedTimeIntegral L (flowTime L a) (flowTime L b) f =
      ∫ x in a..b, flowLambda L x * (flowG L x * chiReal L x) * f x.toNNReal := by
  have hac := (ENNReal.ofReal_le_ofReal hab).trans_lt hb
  have he : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L x ∈ Ioc (flowTime L a) (flowTime L b)} = Ioc a b := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨hx, hxc, hax, hxb⟩
      exact ⟨lt_of_not_ge fun h => hax.not_ge (Auxiliary269.flowTime_mono_real hx h hac),
        le_of_not_gt fun h => hxb.not_gt (strict_time hL (ha.trans_le hab) h hxc)⟩
    · rintro ⟨hax, hxb⟩
      have hxc := (ENNReal.ofReal_le_ofReal hxb).trans_lt hb
      exact ⟨ha.le.trans hax.le, hxc, strict_time hL ha hax hxc,
        Auxiliary269.flowTime_mono_real (ha.le.trans hax.le) hxb hb⟩
  have hempty : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L x ∈ Ioc (flowTime L b) (flowTime L a)} = ∅ := by
    rw [Ioc_eq_empty (Auxiliary269.flowTime_mono_real ha.le hab hb).not_gt]
    simp
  unfold F18.weightedTimeIntegral
  dsimp only
  rw [he, hempty, setIntegral_empty, sub_zero, intervalIntegral.integral_of_le hab]
  simp only [mul_right_comm]

theorem integrate_parts {L : ℕ} (hL : 1 ≤ L) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    {f : ℝ≥0 → ℂ}
    (hf : Integrable (fun x => ((flowLambda L x * (flowG L x * chiReal L x) : ℝ) : ℂ) * f x.toNNReal)
      (volume.restrict (Ioc a b))) :
    Complex.mk (F18.weightedTimeIntegral L (flowTime L a) (flowTime L b) (fun x => (f x).re))
      (F18.weightedTimeIntegral L (flowTime L a) (flowTime L b) (fun x => (f x).im)) =
      ∫ x in Ioc a b, ((flowLambda L x * (flowG L x * chiReal L x) : ℝ) : ℂ) * f x.toNNReal := by
  apply Complex.ext
  · dsimp only
    rw [weighted_interval hL ha hab hb, intervalIntegral.integral_of_le hab,
      ← RCLike.re_eq_complex_re, ← integral_re hf]
    exact integral_congr_ae (ae_of_all _ fun _ => by simp)
  · dsimp only
    rw [weighted_interval hL ha hab hb, intervalIntegral.integral_of_le hab,
      ← RCLike.im_eq_complex_im, ← integral_im hf]
    exact integral_congr_ae (ae_of_all _ fun _ => by simp)

theorem scale_at {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (hE : EntryHistory L δ M c₀ K K' T) (hl : c₀⁻¹ * entryJ L ≤ 1 / 8)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T) :
    1 / 4 ≤ clockScale L β := by
  obtain ⟨a, ha, haβ, hat⟩ := Auxiliary269.exists_entry_time hL hβ hs
  have hac := (ENNReal.ofReal_le_ofReal haβ).trans_lt (show ENNReal.ofReal (β : ℝ) <
    criticalIntensity L by simpa using hβ)
  let q (b : ℝ) := Real.log (flowG L b) + flowTime L b
  have hfun (b : ℝ) (hb : b ∈ Icc a (β : ℝ)) :
      DifferentiableAt ℝ q b ∧ 0 ≤ deriv q b := by
    have hb₀ : 0 < b := by linarith [hb.1]
    have hbc := (ENNReal.ofReal_le_ofReal hb.2).trans_lt (show ENNReal.ofReal (β : ℝ) <
      criticalIntensity L by simpa using hβ)
    have hbN := Real.coe_toNNReal b hb₀.le
    have hg := Auxiliary243.flowG_pos hL (β := b.toNNReal) hbc
    rw [hbN] at hg
    have hbcN : (b.toNNReal : ℝ≥0∞) < criticalIntensity L := hbc
    have hχ := chiReal_pos hbc
    have hbL := Auxiliary269.flowTime_mono_real (show 0 ≤ a by linarith) hb.1 hbc
    rw [hat] at hbL
    have hbt := (Auxiliary269.flowTime_mono_real hb₀.le hb.2 (by simpa using hβ)).trans ht
    have hlam := flowLambda_pos hL hb₀ hbc
    have hlam₁ := (Auxiliary269.lambda_le_of_stopped hL hE hbcN
      (by rwa [hbN]) (by rwa [hbN])).2
    rw [hbN] at hlam₁
    have hg_rate := (hE.1.2.2.2 b hb₀.le hbc
      ((by linarith [Auxiliary269.one_le_entryS0 hL] : entryS0 L / 2 ≤ entryS0 L).trans hbL) hbt).1
    have hD := (abs_le.mp hg_rate).1
    have hg₁ : -1 ≤ gRate L b := by
      have h := (le_div_iff₀ hlam).mp (show -(3 + δ) ≤ gRate L b / flowLambda L b by linarith)
      have hm := mul_le_mul_of_nonneg_right (show (3 + δ) ≤ 4 by linarith [hE.1.2.1]) hlam.le
      nlinarith [hlam₁.trans hl]
    have hχa := Auxiliary269.analyticOnNhd_chiReal L b ⟨hb₀, hbc⟩
    have hGd : DifferentiableAt ℝ (flowG L) b := by
      refine (hχa.deriv.differentiableAt.div (hχa.differentiableAt.pow 2) (pow_ne_zero _ hχ.ne')
        ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hb₀] with y hy
      exact flowG_eq_deriv L hy
    have hlog := hGd.log hg.ne'
    have htime : DifferentiableAt ℝ (flowTime L) b := hχa.differentiableAt.log hχ.ne'
    have hq : HasDerivAt q
        (deriv (fun y => Real.log (flowG L y)) b + deriv (flowTime L) b) b :=
      hlog.hasDerivAt.add htime.hasDerivAt
    refine ⟨hq.differentiableAt, ?_⟩
    rw [hq.deriv, ← derivWithin_of_mem_nhds (Ici_mem_nhds hb₀)
      (f := flowTime L), derivWithin_flowTime hb₀.le hbc]
    rw [gRate, timeDeriv_eq _ hb₀.le hbc, derivWithin_of_mem_nhds (Ici_mem_nhds hb₀),
      le_div_iff₀ (mul_pos hg hχ)] at hg₁
    linarith
  have hqab : q a ≤ q β := monotoneOn_of_deriv_nonneg (convex_Icc a (β : ℝ))
    (fun b hb => (hfun b hb).1.continuousAt.continuousWithinAt)
    (fun b hb => (hfun b (interior_subset hb)).1.differentiableWithinAt)
    (fun b hb => (hfun b (interior_subset hb)).2)
    (left_mem_Icc.mpr haβ) (right_mem_Icc.mpr haβ) haβ
  have hG (b : ℝ) (hb : 0 ≤ b) (hbc : ENNReal.ofReal b < criticalIntensity L) :
      0 < flowG L b := by
    have h := Auxiliary243.flowG_pos hL (β := b.toNNReal) hbc
    rwa [Real.coe_toNNReal b hb] at h
  have ha₀ : 0 ≤ a := by linarith
  have hGa := hG a ha₀ hac
  have hb₀ : 0 < (β : ℝ) := (by linarith : 0 < a).trans_le haβ
  have hβc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hexp (b : ℝ) (hb : 0 ≤ b) (hbc : ENNReal.ofReal b < criticalIntensity L) :
      Real.exp (q b) = flowG L b * chiReal L b := by
    dsimp only [q]
    rw [Real.exp_add, Real.exp_log (hG b hb hbc), exp_flowTime hbc]
  have hh := Real.exp_le_exp.mpr hqab
  rw [hexp a ha₀ hac, hexp β hb₀.le hβc] at hh
  let α : ℝ≥0 := ⟨a, ha₀⟩
  have haχ : 1 ≤ chiReal L a := one_le_chiReal hac
  have hac' : (α : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact hac
  have haG : 1 / 2 ≤ flowG L a := (hE.2 α hac' 
    (by change entryS0 L / 2 ≤ flowTime L a; linarith [Auxiliary269.one_le_entryS0 hL])
    (by exact hat.le)).1
  have hmass : 1 / 2 ≤ flowG L β * chiReal L β := by
    exact ((le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 1 / 2) haχ).trans
      (mul_le_mul_of_nonneg_right haG (zero_le_one.trans haχ))).trans hh
  have hj := entryJ_pos hL
  have hswd : 0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb₀ hj))
  have hsw : 0 < switchingFactor L β := div_pos hj hswd
  have hsw' : switchingFactor L β ≤ 2 := by
    unfold switchingFactor
    apply (div_le_iff₀ hswd).2
    have h₁ := Real.add_one_le_exp ((β : ℝ) * entryJ L)
    nlinarith [mul_le_mul_of_nonneg_right (ha.trans haβ) hj.le]
  unfold clockScale
  exact (le_div_iff₀ hsw).2 (by linarith)

theorem weight_int {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    let w (x : ℝ) := flowLambda L x * (flowG L x * chiReal L x)
    IntervalIntegrable w volume a b ∧ ∀ x ∈ Icc a b, 0 ≤ w x := by
  intro w
  have hsub (x : ℝ) (hx : x ∈ Icc a b) : 0 < x ∧ ENNReal.ofReal x < criticalIntensity L :=
    ⟨ha.trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb⟩
  have hG : ContinuousOn (flowG L) (Icc a b) := by
    refine (show ContinuousOn (fun x => deriv (chiReal L) x / chiReal L x ^ 2) (Icc a b) from
      fun x hx => ?_).congr fun x hx => (flowG_eq_deriv L (hsub x hx).1)
    have h := Auxiliary269.analyticOnNhd_chiReal L x (hsub x hx)
    exact (h.deriv.continuousAt.div (h.continuousAt.pow 2)
      (pow_ne_zero _ (chiReal_pos (hsub x hx).2).ne')).continuousWithinAt
  refine ⟨ContinuousOn.intervalIntegrable ?_, fun x hx => ?_⟩
  · rw [uIcc_of_le hab]
    exact ((Common.ParametricScore.flowLambda_continuousOn hL).mono hsub).mul
      (hG.mul fun x hx => (Auxiliary269.analyticOnNhd_chiReal L x (hsub x hx)).continuousAt.continuousWithinAt)
  · have h := hsub x hx
    exact mul_nonneg (flowLambda_pos hL h.1 h.2).le
      (mul_nonneg (flowG_nonneg h.2) (chiReal_pos h.2).le)

theorem clock_weighted {L : ℕ} {ν : Measure ℝ} {w : ℝ → ℝ} {μ : ℝ≥0 → Measure ℕ}
    {A : ℝ} (hw : Integrable w ν) (hw₀ : ∀ᵐ a ∂ν, 0 ≤ w a)
    (hb : ∀ᵐ a ∂ν,
      1 / 4 ≤ clockScale L a.toNNReal ∧ μ a.toNNReal univ < ⊤ ∧ (μ a.toNNReal).real univ ≤ A)
    (hm : ∀ S : Set ℕ, Measurable fun β => μ β S) :
    let F (z : ℂ) (a : ℝ) := (w a : ℂ) * ∫ N, clockTest (clockScale L a.toNNReal) z N ∂μ a.toNNReal
    (∀ z ∈ insert 0 U, Integrable (F z) ν ∧ ‖∫ a, F z a ∂ν‖ ≤ A * ∫ a, w a ∂ν) ∧
      AnalyticOnNhd ℂ (fun z => ∫ a, F z a ∂ν) U := by
  have hscale := Complex.continuous_ofReal.measurable.comp
    ((measurable_clockScale L).comp measurable_real_toNNReal)
  have hatom (N : ℕ) : AEStronglyMeasurable (fun a : ℝ => (μ a.toNNReal).real {N}) ν :=
    ((hm {N}).ennreal_toReal.comp measurable_real_toNNReal).aestronglyMeasurable
  refine weighted_transform hw hw₀ hb (fun z hz => ?_) (fun z hz => ?_)
  · refine atom_integral_measurable hatom (fun N => ?_) (hb.mono fun a h => ?_)
    · exact ((measurable_const.sub (measurable_const.div hscale)).pow_const N).aestronglyMeasurable
    · let : IsFiniteMeasure (μ a.toNNReal) := ⟨h.2.1⟩
      exact ((transform_regular h.1).1 z hz).1
  · refine atom_integral_measurable hatom (fun N => ?_) (hb.mono fun a h => ?_)
    · exact ((measurable_const.mul ((measurable_const.sub
        (measurable_const.div hscale)).pow_const (N - 1))).mul
        hscale.inv.neg).aestronglyMeasurable
    · let : IsFiniteMeasure (μ a.toNNReal) := ⟨h.2.1⟩
      exact ((transform_regular h.1).2 z hz).1

theorem clock_test_integrable {n : ℝ} (hn : 1 / 4 ≤ n)
    {μ : Measure ℕ} [IsFiniteMeasure μ] {z : ℂ} (hz : z ∈ insert 0 U) :
    Integrable (clockTest n z) μ :=
  ((transform_regular hn).1 z hz).1

/-- The H mass uses the susceptibility forcing and the provisional bounds on the susceptibility rate
and variance. -/
theorem stopped_H_mass {L : ℕ} (hL : 1 ≤ L) {δ M_B T : ℝ}
    (hstop : ClockStoppedBounds L δ M_B (entryS0 L) T)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T) :
    clockH L β univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 := by
  obtain ⟨a, ha, hab, _⟩ := Auxiliary269.exists_entry_time hL hβ hs
  have hpos : 0 < (β : ℝ) := (by linarith : 0 < a).trans_le hab
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hlam := flowLambda_pos hL hpos hβ'
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hβ'
  obtain ⟨hgr, _, _, heta, _⟩ := hstop.1.2.2.2 β β.2 hβ' hs ht
  obtain ⟨_, _, _, hint, hforce⟩ := g_forcing_identity hL hβ
  have he : (eta1 L β).toReal ≤ flowLambda L β := by
    simp only [Real.toNNReal_coe] at heta
    exact ENNReal.toReal_le_of_le_ofReal hlam.le (le_self_add.trans (le_self_add.trans heta))
  let d := flowG L β ^ 2 * chiReal L β ^ 3
  have hd : 0 < d := by dsimp [d]; positivity
  have hδ := hstop.1.2.1
  have hg := (le_div_iff₀ hlam).1 (show -(3 + δ) ≤ gRate L β / flowLambda L β
    by linarith [(abs_le.mp hgr).1])
  have hq : lossQ L β ≤ 3 * cycleUnitU L β 2 := by
    have hf : ((lossP L β).toReal + 2 * lossQ L β) / d ≤ (5 + δ) * flowLambda L β := by
      change gRate L β = _ - _ / d at hforce
      linarith
    have hp := (div_le_iff₀ hd).1 hf
    have hh := mul_le_mul_of_nonneg_right (show (5 + δ) * flowLambda L β ≤
      6 * flowLambda L β by nlinarith) hd.le
    have hg' : 0 ≤ (lossP L β).toReal := ENNReal.toReal_nonneg
    rw [cycleUnitU_two]
    change lossQ L β ≤ 3 * (d * flowLambda L β)
    linarith only [hp, hh, hg']
  have hu : 0 < cycleUnitU L β 2 := by rw [cycleUnitU_two]; positivity
  have hmass : clockH L β univ = ENNReal.ofReal ((cycleUnitU L β 2)⁻¹ * lossQ L β) := by
    rw [clockH, smul_apply, Auxiliary635.clockMuH_univ_eq_ofReal_lossQ hβ hint, smul_eq_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hu.le)]
  refine ⟨hmass ▸ ENNReal.ofReal_lt_top, ?_⟩
  simp only [clockHTransform, clockTest, zero_div, sub_zero, one_pow, integral_const, smul_eq_mul,
    mul_one, Measure.real, hmass, ENNReal.toReal_ofReal']
  rw [← div_eq_inv_mul]
  exact max_le ((div_le_iff₀ hu).2 hq) (by norm_num)

/-- The subcritical clock integrability near zero gives finiteness of the untested M law at positive
intensity. -/
theorem finite_M_mass {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : clockM L β univ < ⊤ := by
  obtain ⟨ε, hε, hreg, -⟩ := clock_transport_integrals_contDiff_near_zero L hL β β hpos le_rfl hβ
  have hi := ((hreg β ⟨le_rfl, le_rfl⟩).2.2 0 ⟨neg_neg_of_pos hε, hε⟩).2
  have hOne : Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) := by
    convert hi using 1
    funext N
    simp [clockTest]
  exact ((integrable_const_iff.mp hOne).resolve_left one_ne_zero).measure_univ_lt_top

end
end ClockIntegratedErrorsOnFilterDisk
end Z6
