module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.PhiBounds
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.LargeContactLowFrequencyCap
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-!
# The scalar Fourier attachment ratio

We use the derivative and initial Taylor premises on the terminal half-window. Since the
reciprocal premise only applies after entry and at the specified cutoff, we prove the no-crossing
estimate directly on this window.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary439

private abbrev Site := Fin 6 → ℤ

private noncomputable def raw (L : ℕ) (θ : UnitAddTorus (Fin 6)) (x : ℝ) :=
  ∑' z, (twoPoint L x.toNNReal z).toReal * (mFourier z θ).re

private theorem raw_analytic {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hsub : ENNReal.ofReal x < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    AnalyticAt ℝ (raw L θ) x := by
  let F (A : Set Site) := ∑' z : A, (mFourier z.1 θ).re
  have hF (A : Finset Site) : |F A| ≤ 1 * ((A.card : ℝ) + 1) ^ 1 := by
    unfold F; rw [Finset.tsum_subtype' A (fun z => (mFourier z θ).re), one_mul, pow_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun z _ => Auxiliary23.abs_re_mFourier_le θ z)).trans (by simp)
  have han := PercLib.Percolation.Bond.analyticOnNhd_integral_cluster_functional_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L) (Bridge.boxKernel_summable L)
    0 F zero_le_one 1 hF x ⟨hx, by rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]; exact hsub⟩
  apply han.congr
  filter_upwards [(isOpen_lt ENNReal.continuous_ofReal continuous_const).mem_nhds hsub] with y hy
  have hy' : (y.toNNReal : ℝ≥0∞) < criticalIntensity L := hy
  let g (z : Site) := {ω : Bond → Bool | z ∈ cluster ω 0}.indicator
    (fun _ => (mFourier z θ).re)
  let μ := percolationMeasure L y.toNNReal
  have hi (z : Site) : Integrable (g z) μ :=
    (integrable_const _).indicator (measurableSet_mem_cluster z)
  have hs : Summable fun z => ∫ ω, ‖g z ω‖ ∂μ := by
    refine (summable_twoPoint_toReal hy').of_norm_bounded fun z => ?_
    simp only [g, norm_indicator_eq_indicator_norm, integral_indicator (measurableSet_mem_cluster z),
      setIntegral_const, smul_eq_mul, measureReal_def, norm_mul, Real.norm_of_nonneg
      ENNReal.toReal_nonneg, norm_norm]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.abs_re_mFourier_le θ z)
  have hi' : (∫ ω, F (cluster ω 0) ∂μ) = raw L θ y := by
    simp only [F, tsum_subtype (cluster _ 0) (fun z => (mFourier z θ).re)]
    have heq (ω : Bond → Bool) (z : Site) :
        (cluster ω 0).indicator (fun z => (mFourier z θ).re) z = g z ω := by
      simp [indicator_apply, g]
    simp_rw [heq]
    rw [← integral_tsum_of_summable_integral_norm hi hs]
    apply tsum_congr
    intro z
    unfold g; rw [integral_indicator (measurableSet_mem_cluster z), setIntegral_const, smul_eq_mul]
    rfl
  have hm : AEStronglyMeasurable (fun ω => F (cluster ω 0)) μ :=
    by
      have heq : (fun ω => F (cluster ω 0)) = (fun ω => ∑' z, g z ω) := by
        ext ω
        unfold F; rw [tsum_subtype (cluster ω 0) (fun z => (mFourier z θ).re)]
        exact tsum_congr fun z => by simp [indicator_apply, g]
      rw [heq]
      exact (Measurable.tsum (fun z => measurable_const.indicator
        (measurableSet_mem_cluster z))).aestronglyMeasurable
  unfold μ at hi' hm
  rw [Bridge.percolationMeasure_eq_map] at hi' hm
  rw [integral_map Bridge.measurable_toBondConfig.aemeasurable hm] at hi'
  simp only [Bridge.cluster_toBondConfig] at hi'
  exact hi'

-- Cauchy's mean value theorem only needs the derivative bound strictly before the stop.
private theorem variation {s b D : ℝ} {a t : ℝ → ℝ} (hsb : s ≤ b)
    (ha : ∀ x ∈ Icc s b, DifferentiableAt ℝ a x)
    (ht : ∀ x ∈ Icc s b, DifferentiableAt ℝ t x ∧ 0 < deriv t x)
    (hmono : t s ≤ t b)
    (hd : ∀ x ∈ Ioo s b, |deriv a x / deriv t x| ≤ D) :
    |a b - a s| ≤ D * (t b - t s) := by
  rcases hsb.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨x, hx, he⟩ := exists_ratio_deriv_eq_ratio_slope a hlt
    (fun y hy => (ha y hy).continuousAt.continuousWithinAt)
    (fun y hy => (ha y (Ioo_subset_Icc_self hy)).differentiableWithinAt) t
    (fun y hy => (ht y hy).1.continuousAt.continuousWithinAt)
    (fun y hy => (ht y (Ioo_subset_Icc_self hy)).1.differentiableWithinAt)
  have he' : a b - a s = deriv a x / deriv t x * (t b - t s) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ht x (Ioo_subset_Icc_self hx)).2.ne', mul_comm (deriv a x)]
    exact he.symm
  rw [he', abs_mul, abs_of_nonneg (sub_nonneg.mpr hmono)]
  exact mul_le_mul_of_nonneg_right (hd x hx) (sub_nonneg.mpr hmono)

private theorem continuation {s b D B Q : ℝ} {a q t : ℝ → ℝ} (hsb : s ≤ b)
    (ha : ∀ x ∈ Icc s b, DifferentiableAt ℝ a x)
    (ht : ∀ x ∈ Icc s b, DifferentiableAt ℝ t x ∧ 0 < deriv t x)
    (hmono : MonotoneOn t (Icc s b))
    (hq : ∀ x ∈ Icc s b, HasDerivAt q ((q x + (1 - a x)) * deriv t x) x)
    (hd : ∀ x ∈ Icc s b, (∀ y ∈ Icc s x, q y < Q) → |deriv a x / deriv t x| ≤ D)
    (hD : 0 ≤ D) (hQ : 0 < Q)
    (hB : |a s - 1| + D * (t b - t s) ≤ B)
    (hinit : q s + B < Q * Real.exp (t s - t b)) : |a b - 1| ≤ B := by
  have hs : s ∈ Icc s b := left_mem_Icc.mpr hsb
  have hb : b ∈ Icc s b := right_mem_Icc.mpr hsb
  have hB0 : 0 ≤ B := (add_nonneg (abs_nonneg _)
    (mul_nonneg hD (sub_nonneg.mpr (hmono hs hb hsb)))).trans hB
  have local_bound (u : ℝ) (hu : u ∈ Icc s b)
      (hgood : ∀ y ∈ Ico s u, q y < Q) : |a u - 1| ≤ B := by
    have hsub : Icc s u ⊆ Icc s b := Icc_subset_Icc_right hu.2
    have hvar := variation hu.1 (fun x hx => ha x (hsub hx))
      (fun x hx => ht x (hsub hx)) (hmono hs hu hu.1)
      (fun x hx => hd x (hsub (Ioo_subset_Icc_self hx))
        (fun y hy => hgood y ⟨hy.1, hy.2.trans_lt hx.2⟩))
    refine (abs_sub_le _ (a s) _).trans ?_
    linarith only [hvar, hB, mul_le_mul_of_nonneg_left (hmono hu hb hu.2) hD]
  apply local_bound b hb
  intro v hv
  by_contra! hbad
  have hcont : ContinuousOn q (Icc s b) := fun x hx => (hq x hx).continuousAt.continuousWithinAt
  have hc : IsCompact (Icc s b ∩ q ⁻¹' Ici Q) :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨u, ⟨hu, hqu⟩, hmin⟩ := hc.exists_isMinOn
    ⟨v, ⟨hv.1, hv.2.le⟩, hbad⟩ continuousOn_id
  have hgood (y : ℝ) (hy : y ∈ Ico s u) : q y < Q := by
    by_contra! h
    exact hy.2.not_ge (hmin (show y ∈ Icc s b ∩ q ⁻¹' Ici Q from
      ⟨⟨hy.1, hy.2.le.trans hu.2⟩, h⟩))
  let F (x : ℝ) := (q x + B) * Real.exp (t s - t x)
  have hf (x : ℝ) (hx : x ∈ Icc s b) :
      HasDerivAt F ((1 - a x - B) * deriv t x * Real.exp (t s - t x)) x := by
    apply (((hq x hx).add_const B).mul
      (((ht x hx).1.hasDerivAt.const_sub (t s)).exp)).congr_deriv
    ring
  have hanti : AntitoneOn F (Icc s u) := by
    have sub : Icc s u ⊆ Icc s b := Icc_subset_Icc_right hu.2
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s u)
      (fun x hx => (hf x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (sub (interior_subset hx))).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' := sub (Ioo_subset_Icc_self hx)
    have hax := local_bound x hx' (fun y hy => hgood y ⟨hy.1, hy.2.trans hx.2⟩)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [(abs_le.mp hax).1]) (ht x hx').2.le) (Real.exp_pos _).le
  have hh := hanti (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
  simp only [F, sub_self, Real.exp_zero, mul_one] at hh
  have hle : Q * Real.exp (t s - t b) ≤ (q u + B) * Real.exp (t s - t u) :=
    mul_le_mul (le_add_of_le_of_nonneg hqu hB0)
      (Real.exp_le_exp.mpr (sub_le_sub_left (hmono hu hb hu.2) _))
      (Real.exp_pos _).le (hQ.le.trans (le_add_of_le_of_nonneg hqu hB0))
  exact hinit.not_ge (hle.trans hh)

private theorem small (C : ℝ) :
    ∃ η > (0 : ℝ), ∀ d : ℝ, 0 < d → d ≤ η →
      d ≤ 1 ∧ 1 ≤ Real.log (1 / d) ∧
      ∀ R : ℝ, 1 ≤ R → R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
        C * R ^ 4 * d * Real.log (1 / d) ≤ Real.sqrt d / 4 := by
  have hlim : Tendsto (fun d : ℝ => (|C| * 4 ^ 4) *
      (Real.log (1 / d) * d ^ (15 / 32 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [one_div, Real.log_inv, neg_mul, mul_neg, mul_zero, neg_zero] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 15 / 32) (by norm_num)).const_mul
        (|C| * 4 ^ 4)).neg
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ 1 ∧ 1 ≤ Real.log (1 / d) ∧
      ∀ R : ℝ, 1 ≤ R → R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
        C * R ^ 4 * d * Real.log (1 / d) ≤ Real.sqrt d / 4 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),
      hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with d hd hl h
    have hd0 : 0 < d := hd.1
    have hH : 1 ≤ Real.log (1 / d) := by rw [one_div, Real.log_inv]; linarith
    refine ⟨hd.2.le, hH, fun R hR hf => ?_⟩
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    have hH0 := zero_le_one.trans hH
    have hr : (d ^ (-(1 / 128 : ℝ))) ^ 4 * d = d ^ (15 / 32 : ℝ) * Real.sqrt d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, Real.sqrt_eq_rpow, ← Real.rpow_add hd0,
        ← Real.rpow_add_one hd0.ne']
      norm_num
    calc
      _ ≤ |C| * (4 * d ^ (-(1 / 128 : ℝ))) ^ 4 * d * Real.log (1 / d) := by
        gcongr
        exact le_abs_self C
      _ = (|C| * 4 ^ 4 * (Real.log (1 / d) * d ^ (15 / 32 : ℝ))) * Real.sqrt d := by
        rw [mul_pow]
        linear_combination |C| * 4 ^ 4 * Real.log (1 / d) * hr
      _ ≤ 1 / 4 * Real.sqrt d := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
      _ = _ := by ring
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  exact ⟨η, hη, fun d hd hde => hs ⟨hd, hde⟩⟩

private theorem initial {d H R I D a q ρ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hH : 1 ≤ H) (hR : 1 ≤ R) (hI : 0 < I) (hD : 0 < D)
    (he : (2 * I + D) * R ^ 4 * d * H ≤ Real.sqrt d / 4)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2 * R ^ 2 * Real.sqrt d / 12)
    (ha : |a - 1| ≤ I * (d * ρ + ρ ^ 2)) (hq : |q - ρ| ≤ I * ρ ^ 2) :
    |a - 1| + D * R ^ 4 * d * (H / 2) ≤ (2 * I + D) * R ^ 4 * d * H ∧
    q + (2 * I + D) * R ^ 4 * d * H < (1 + R ^ 2 / 6) * Real.sqrt d := by
  have hR4 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hh : ρ ≤ R ^ 2 * Real.sqrt d := hr'.trans (by
    linarith only [show 0 ≤ R ^ 2 * Real.sqrt d by positivity])
  have h1 : d * ρ ≤ R ^ 4 * d := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hh.trans ((mul_le_of_le_one_right (sq_nonneg _)
      (Real.sqrt_le_one.mpr hd1)).trans hR4)) hd.le
  have h2 : ρ ^ 2 ≤ R ^ 4 * d := by
    refine (pow_le_pow_left₀ hr hh 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hd.le]; ring
  have h3 : I * (R ^ 4 * d) ≤ I * R ^ 4 * d * H := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hH
  have h4 : 0 ≤ D * R ^ 4 * d * H := by have : 0 ≤ H := zero_le_one.trans hH; positivity
  constructor
  · linarith only [ha, mul_le_mul_of_nonneg_left (add_le_add h1 h2) hI.le, h3, h4]
  · linarith only [(abs_le.mp hq).2, hr', mul_le_mul_of_nonneg_left h2 hI.le,
      h3, h4, he, Real.sqrt_pos.mpr hd]

private theorem rho_bound {d R k ξ x E : ℝ} (hd : 0 < d) (hξ : 0 < ξ)
    (hk : 0 ≤ k * ξ) (hR : k * ξ ≤ R)
    (he : |x / ξ ^ 2 / Real.sqrt d - 1| ≤ E) (hE : E ≤ 1) :
    k ^ 2 * x / 12 ≤ 2 * R ^ 2 * Real.sqrt d / 12 := by
  have hx : x ≤ 2 * (ξ ^ 2 * Real.sqrt d) := by
    rw [← div_le_iff₀ (by positivity), ← div_div]
    linarith only [hE, (abs_le.mp he).2]
  calc
    _ ≤ k ^ 2 * (2 * (ξ ^ 2 * Real.sqrt d)) / 12 := by gcongr
    _ = 2 * (k * ξ) ^ 2 * Real.sqrt d / 12 := by ring
    _ ≤ _ := by gcongr

private theorem threshold {φ R : ℝ} (hp : 0 < φ)
    (hq : φ⁻¹ - 1 < 1 + R ^ 2 / 6) : 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < φ := by
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  have h : 1 < (2 + R ^ 2 / 6) * φ :=
    (div_lt_iff₀ hp).mp (by rw [one_div]; linarith)
  linarith

private theorem omega_eq {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hsub : ENNReal.ofReal x < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    (∑' z, (sigmaLaw L x z : ℂ) • mFourier z θ).re =
      deriv (raw L θ) x / deriv (chiReal L) x := by
  have hb : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := hsub
  have hD : flowG L x * chiReal L x ^ 2 = deriv (chiReal L) x := by
    rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hx),
      div_mul_cancel₀ _ (pow_ne_zero _ (chiReal_pos hsub).ne')]
  have he (z : Site) : sigmaLaw L x z = Auxiliary825.pointDeriv L x z / deriv (chiReal L) x := by
    rw [sigmaLaw, hD, Auxiliary825.pointDeriv_eq]
  have hs : Summable (Auxiliary825.pointDeriv L x) := by
    refine (ENNReal.summable_toReal (Auxiliary825.tsum_joinedBound_lt_top hb).ne).of_norm_bounded
      fun z => ?_
    have hm := (Auxiliary825.pointDeriv_data hL le_rfl hb z).2
    rw [Real.coe_toNNReal _ hx.le] at hm
    rw [Real.norm_of_nonneg hm.1]
    exact hm.2
  have hσ : Summable (fun z => sigmaLaw L x z) := by
    simp_rw [he]
    exact hs.div_const _
  have hs' : Summable (fun z => (sigmaLaw L x z : ℂ) • mFourier z θ) :=
    hσ.norm.of_norm_bounded fun z => by
      rw [norm_smul, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ z)
  have hg : ∀ z : Site, ‖(mFourier z θ).re‖ ≤ 1 := fun z => Auxiliary23.abs_re_mFourier_le θ z
  have hr := Auxiliary825.hasDerivWithinAt_marked hL hb hg
  rw [Real.coe_toNNReal _ hx.le] at hr
  unfold raw
  rw [Complex.re_tsum hs', (hr.hasDerivAt (Ici_mem_nhds hx)).deriv, ← tsum_div_const]
  refine tsum_congr fun z => ?_
  rw [smul_eq_mul, Complex.re_ofReal_mul, he, div_mul_eq_mul_div]

private theorem flow_data {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hsub : ENNReal.ofReal x < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let p (b : ℝ) := phi L b.toNNReal θ
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / p b ^ 2
    let q (b : ℝ) := (p b)⁻¹ - 1
    DifferentiableAt ℝ a x ∧
    (DifferentiableAt ℝ (flowTime L) x ∧ 0 < deriv (flowTime L) x) ∧
    HasDerivAt q ((q x + (1 - a x)) * deriv (flowTime L) x) x := by
  intro p ω a q
  have hb : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := hsub
  have hG := Auxiliary243.flowG_pos hL hb
  rw [Real.coe_toNNReal _ hx.le] at hG
  have hχ := chiReal_pos hsub
  have hdχ : 0 < deriv (chiReal L) x := by
    rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at hG
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hχ)).mp hG
  have hp : 0 < p x := (phi_bounds hL hb θ).2.2.1.trans_le (phi_bounds hL hb θ).2.2.2
  have hr := raw_analytic hx hsub θ
  have hc := Auxiliary269.analyticOnNhd_chiReal L x ⟨hx, hsub⟩
  have ht : HasDerivAt (flowTime L) (deriv (chiReal L) x / chiReal L x) x :=
    hc.differentiableAt.hasDerivAt.log hχ.ne'
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, 0 < y ∧ ENNReal.ofReal y < criticalIntensity L :=
    (eventually_gt_nhds hx).and ((isOpen_lt ENNReal.continuous_ofReal
      continuous_const).mem_nhds hsub)
  have he : p =ᶠ[𝓝 x] raw L θ / chiReal L := by
    filter_upwards [hnear] with y hy
    have hy' : (y.toNNReal : ℝ≥0∞) < criticalIntensity L := hy.2
    simp only [p, Auxiliary23.phi_eq_tsum hy', Real.coe_toNNReal _ hy.1.le, Pi.div_apply, raw]
  have hω : ω =ᶠ[𝓝 x] deriv (raw L θ) / deriv (chiReal L) :=
    hnear.mono fun _ hy => omega_eq hL hy.1 hy.2 θ
  have hdω : DifferentiableAt ℝ ω x :=
    (hr.deriv.differentiableAt.div hc.deriv.differentiableAt hdχ.ne').congr_of_eventuallyEq hω
  have hdp := (hr.differentiableAt.hasDerivAt.div hc.differentiableAt.hasDerivAt
    hχ.ne').congr_of_eventuallyEq he
  refine ⟨hdω.div (hdp.differentiableAt.pow 2) (pow_ne_zero _ hp.ne'),
    ⟨ht.differentiableAt, ht.deriv.symm ▸ div_pos hdχ hχ⟩, ?_⟩
  apply ((hdp.inv hp.ne').sub_const 1).congr_deriv
  have hraw : raw L θ x = p x * chiReal L x := (div_eq_iff hχ.ne').mp he.eq_of_nhds.symm
  dsimp only [q, a]
  rw [ht.deriv, hraw, hω.eq_of_nhds, Pi.div_apply]
  field_simp
  ring

private theorem window {L : ℕ} (hL : 1 ≤ L) {s b : ℝ≥0}
    (hs : (0 : ℝ) < s) (hsb : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {R D B : ℝ} (hD : 0 ≤ D) :
    let ω (x : ℝ) := (∑' z, (sigmaLaw L x z : ℂ) • mFourier z θ).re
    let a (x : ℝ) := ω x / phi L x.toNNReal θ ^ 2
    (∀ x ∈ Icc s b, (∀ y ∈ Icc s x, 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < phi L y θ) →
      |timeDeriv L a x| ≤ D) →
    |a s - 1| + D * (flowTime L b - flowTime L s) ≤ B →
    (phi L s θ)⁻¹ - 1 + B < (1 + R ^ 2 / 6) * Real.exp (flowTime L s - flowTime L b) →
    |a b - 1| ≤ B := by
  intro ω a hder hbound hinit
  let q (x : ℝ) := (phi L x.toNNReal θ)⁻¹ - 1
  have hsub (x : ℝ) (hx : x ∈ Icc (s : ℝ) (b : ℝ)) :
      ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hb)
  have hf (x : ℝ) (hx : x ∈ Icc (s : ℝ) (b : ℝ)) :=
    flow_data hL (hs.trans_le hx.1) (hsub x hx) θ
  refine continuation (a := a) (q := q) (t := flowTime L) (Q := 1 + R ^ 2 / 6)
    (NNReal.coe_le_coe.mpr hsb) (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2.1)
    (fun x hx y hy hxy => Auxiliary269.flowTime_mono_real (hs.le.trans hx.1) hxy (hsub y hy))
    (fun x hx => (hf x hx).2.2) ?_ hD (by positivity) hbound (by simpa only
      [q, Real.toNNReal_coe] using hinit)
  intro x hx hq
  have hx0 := hs.trans_le hx.1
  have hxe := Real.coe_toNNReal x hx0.le
  have hx' : x.toNNReal ∈ Icc s b := by
    constructor <;> rw [← NNReal.coe_le_coe, hxe]
    · exact hx.1
    · exact hx.2
  have hh := hder x.toNNReal hx' (by
    intro y hy
    have hyb := hy.2.trans hx'.2
    have hp := (phi_bounds hL ((ENNReal.coe_le_coe.mpr hyb).trans_lt hb) θ).2.2
    apply threshold (hp.1.trans_le hp.2)
    simpa only [q, Real.toNNReal_coe] using
      hq y ⟨NNReal.coe_le_coe.mpr hy.1, (NNReal.coe_le_coe.mpr hy.2).trans_eq hxe⟩)
  rwa [hxe, timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds hx0),
    derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at hh

private theorem exp_start {s b d : ℝ} (hd : 0 < d)
    (he : s = b - Real.log (1 / d) / 2) :
    Real.exp (s - b) = Real.sqrt d := by
  rw [he, one_div, Real.log_inv, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd]
  congr 1
  ring

end Auxiliary439

open Auxiliary439

set_option linter.unusedVariables false in
theorem scalar_fourier_attachment_ratio_estimate_of_inputs
    (h_scalar_ratio_derivative_before_crossing : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let H := Real.log (1 / d)
    let cR := (4 * (1 + R ^ 2 / 12))⁻¹
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    ∀ βs : ℝ≥0, βs ≤ β → flowTime L βs = flowTime L β - H / 2 →
    1 / 2 < phi L βs θ ∧ ∀ b ∈ Set.Icc βs β,
      Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧ flowLambda L b ≤ 2 * d ∧
      |xiSqReal L b / xiSqReal L β / Real.exp (flowTime L b - flowTime L β) - 1| ≤ C * d * H ∧
      ((∀ v ∈ Set.Icc βs b, 2 * cR < phi L v θ) → |timeDeriv L a b| ≤ C * R ^ 4 * d))
    (h_scalar_ratio_initial_taylor_estimates : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cσ : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let H := Real.log (1 / d)
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    ∀ b y : ℝ≥0, b ≤ β → flowTime L β - H / 2 ≤ flowTime L b →
      y ≤ b → flowTime L y = flowTime L b - H / 2 →
      Summable (fun z => (sigmaLaw L y z : ℂ) • mFourier z θ) ∧
      |(phi L y θ)⁻¹ - 1 - ρ y| ≤ C * ρ y ^ 2 ∧
      |a y - 1| ≤ C * (d * ρ y + ρ y ^ 2) ∧
      |phi L y θ - 1 + ρ y| ≤ C * ρ y ^ 2 ∧
      |ω y - 1 + (2 + uRate L y) * ρ y| ≤ C * ρ y ^ 2 ∧
      torusFreqNorm θ * corrLength L y ≤ C * R * d ^ (1 / 4 : ℝ))
    (h_scalar_fourier_reciprocal_estimate : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cσ : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cσ : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) := by
  obtain ⟨D, hD, ND, hder⟩ :=
    h_scalar_ratio_derivative_before_crossing δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨I, hI, NI, htay⟩ :=
    h_scalar_ratio_initial_taylor_estimates δ M c₀ K K' hδ hc₀ hc₀₁ Cσ
  obtain ⟨_, _, NW, hw⟩ := stopped_history_availability_of_inputs
    stopped_reciprocal_coupling stopped_growth_lower_bound
    (fun L hL => Auxiliary2967.chi_bijection_from_mean hL (fun _ hβ => Auxiliary415.hmean_of hL hβ))
    (1 / 2) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨η, hη, hsmall⟩ := small (2 * I + D)
  obtain ⟨N, hn⟩ := Auxiliary269.exists_entryJ_small hc₀ hη
  refine ⟨2 * I + D, by positivity, max (max 1 N) (max ND (max NI NW)), ?_⟩
  intro L hL T hist hσ β hβ hentry hT θ d R hfreq ω a
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL, hN⟩, hND, hNI, hNW⟩ := hL
  obtain ⟨hb, hdle⟩ := Auxiliary269.lambda_le_of_stopped hL hist hβ hentry hT
  obtain ⟨_, hd, hξ, _⟩ := Auxiliary269.stopped_facts hL hβ hb
  let H := Real.log (1 / d)
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨hd1, hH, he⟩ := hsmall d hd (hdle.trans (hn L hN hL))
  have he' := he R hR hfreq
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  obtain ⟨hlook, hhalf⟩ := hw L hNW T hist
  obtain ⟨s, hsb, hs0, hst⟩ := hlook β hβ hentry hT
  have hst' : flowTime L s = flowTime L β - H / 2 := by
    rw [hst]
    change flowTime L β - 1 / 2 * H = _
    ring
  have hsT : flowTime L s ≤ T := by linarith only [hst', hH0, hT]
  have hs : (0 : ℝ) < s := lt_of_lt_of_le (by norm_num)
    (hhalf s ((ENNReal.coe_le_coe.mpr hsb).trans_lt hβ) hs0 hsT).1
  have hwin := (hder L hND T hist β hβ hentry hT θ hfreq s hsb hst').2
  refine ⟨(hwin β (right_mem_Icc.mpr hsb)).1, ?_⟩
  obtain ⟨_, hq, ha, _⟩ := htay L hNI T hist hσ β hβ hentry hT θ hfreq
    β s le_rfl (sub_le_self _ (div_nonneg hH0 (by norm_num : (0 : ℝ) ≤ 2))) hsb hst'
  have hE : D * d * H ≤ 1 := by
    calc
      _ ≤ (2 * I + D) * R ^ 4 * d * H := by
        have hDR : D ≤ (2 * I + D) * R ^ 4 :=
          (show D ≤ 2 * I + D by linarith).trans
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
        gcongr
      _ ≤ Real.sqrt d / 4 := he'
      _ ≤ 1 := by linarith only [Real.sqrt_le_one.mpr hd1]
  have hexp := exp_start hd hst'
  have hscale := (hwin s (left_mem_Icc.mpr hsb)).2.2.1
  rw [hexp, ← corrLength_sq L β] at hscale
  have hr : (torusFreqNorm θ * corrLength L s) ^ 2 / 12 ≤
      2 * R ^ 2 * Real.sqrt d / 12 := by
    rw [mul_pow, corrLength_sq]
    exact rho_bound hd hξ (by unfold torusFreqNorm; positivity) (le_max_right _ _) hscale hE
  obtain ⟨hvar, hi⟩ := initial hd hd1 hH hR hI hD he' (by positivity) hr ha hq
  apply window hL hs hsb hβ θ (R := R) (D := D * R ^ 4 * d) (by positivity)
    (fun x hx => (hwin x hx).2.2.2)
  · rw [hst', sub_sub_cancel]
    exact hvar
  · rw [hexp]
    exact hi

end Z6
