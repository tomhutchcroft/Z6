module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.ChiBijection
import Z6.Assembly.EntryDeletionSpectrumBounds
import Z6.Assembly.EntryDyadicKernelNorms
import Z6.Assembly.EntryDyadicWeightedLoop
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.PhiTimeDerivativeRayleigh
import all Z6.Proofs.EntryCoarseSquareStopCloses
import all Z6.Proofs.EntryCoarseBootstrapSetup
import all Z6.Proofs.EntryFourierLogisticInequality
import Z6.Proofs.EntryFirstMergerLoss
import all Z6.Proofs.EntryInitialSpatialScale
import all Z6.Proofs.EntryStoppedDyadicHistoryAndKernelBounds
import Z6.Proofs.EntryStoppedVolumeAndSpatialMomentsAux
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux
import Z6.Assembly.SpatialMomentFlow

/-!
# Lower bound on the entry coupling

For the lower bound on the coupling, the first-merger estimates suffice for the susceptibility and
spatial scale, together with the Fourier estimate that improves the square bound.
-/

public section

open Classical Filter Set MeasureTheory UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6.Auxiliary1343

private abbrev Site := Fin 6 → ℤ
private abbrev Torus := UnitAddTorus (Fin 6)

private noncomputable def symbol (L : ℕ) (θ : Torus) : ℂ :=
  ∑' z : Site, (interaction L z : ℂ) * mFourier z θ

private noncomputable def gap (L : ℕ) (θ : Torus) : ℝ := 1 - (symbol L θ).re

noncomputable def walkEnd (L : ℕ) : ℝ≥0 :=
  (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal

theorem crit {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb

private theorem chi_one {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    1 ≤ chiReal L b := by
  have h := flowTime_nonneg (crit hb)
  have hc := chiReal_pos (crit hb)
  simpa [flowTime, Real.exp_log hc] using (Real.exp_le_exp.2 h)

private theorem phi_defect {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : Torus) :
    HasSum (fun x : Site => normalizedTwoPoint L b x * (1 - (mFourier x θ).re))
      (1 - phi L b θ) := by
  have hmass : HasSum (normalizedTwoPoint L b) 1 :=
    tsum_normalizedTwoPoint hb ▸ (summable_normalizedTwoPoint hb).hasSum
  have hphi : HasSum (fun x => normalizedTwoPoint L b x * (mFourier x θ).re) (phi L b θ) := by
    rw [Auxiliary23.phi_eq_tsum hb θ]
    simpa only [normalizedTwoPoint, div_mul_eq_mul_div] using
      (Auxiliary23.summable_twoPoint_mul_re hb θ).hasSum.div_const (chiReal L b)
  simpa only [mul_sub, mul_one] using hmass.sub hphi

private theorem direct_gap {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hh : 1 / 2 ≤ (b : ℝ)) (θ : Torus) :
    gap L θ / (4 * chiReal L b) ≤ 1 - phi L b θ := by
  have hj := Bridge.summable_interaction L
  have hsum : HasSum (fun z : Site => interaction L z * (1 - (mFourier z θ).re)) (gap L θ) := by
    have hmass : HasSum (interaction L) 1 :=
      Auxiliary269.tsum_interaction_eq_one hL ▸ hj.hasSum
    have hcomplex : Summable (fun z : Site => (interaction L z : ℂ) * mFourier z θ) :=
      Summable.of_norm_bounded hj fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L z)]
        exact mul_le_of_le_one_right (Bridge.interaction_nonneg L z) (Auxiliary269.norm_mFourier_le_one _ _)
    have hre := Complex.hasSum_re hcomplex.hasSum
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    simpa only [gap, symbol, mul_sub, mul_one] using hmass.sub hre
  have hχ := chiReal_pos (crit hb)
  refine hasSum_le (fun x => ?_) (hsum.div_const _) (phi_defect hb θ)
  have hphase : 0 ≤ 1 - (mFourier x θ).re := sub_nonneg.mpr ((le_abs_self _).trans (Auxiliary23.abs_re_mFourier_le θ x))
  rw [← div_mul_eq_mul_div, normalizedTwoPoint]
  apply mul_le_mul_of_nonneg_right _ hphase
  rw [← div_div, div_le_div_iff_of_pos_right hχ, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  simpa only [mul_comm] using Auxiliary519.direct hL hh x

private theorem taylor_gap {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < b) (θ : Torus) :
    torusFreqNorm θ ^ 2 * xiSqReal L b / 12 -
      3 * torusFreqNorm θ ^ 4 * twoPointMoment L b 4 ≤ 1 - phi L b θ := by
  have hsecond := spatial_moment_flow hL hb₀ hb 2
  have hfourth := spatial_moment_flow hL hb₀ hb 4
  have h2 := hsecond.1
  have h4 := hfourth.1
  let w := normalizedTwoPoint L b
  have h2' : Summable fun x : Site => w x * ∑ i, (x i : ℝ) ^ 2 := by
    simpa [Auxiliary519.wsq, w, mul_comm] using h2
  have h4' : Summable fun x : Site => w x * (∑ i, (x i : ℝ) ^ 2) ^ 2 := by
    simpa [w, pow_mul (‖latticeEuclid _‖) 2 2, Auxiliary519.wsq, mul_comm] using h4
  have h := Auxiliary383.taylor_cos (normalizedTwoPoint_nonneg L b)
    (Auxiliary383.normalizedTwoPoint_reflect L b) (Auxiliary383.normalizedTwoPoint_swap L b)
    (summable_normalizedTwoPoint hb) h2' h4' θ
  have hcos : (∑' x, w x * (mFourier x θ).re) = phi L b θ := by
    rw [Auxiliary23.phi_eq_tsum hb θ, ← tsum_div_const]
    simp only [w, normalizedTwoPoint, div_mul_eq_mul_div]
  have hn₂ : (∑' x : Site, w x * ∑ i, (x i : ℝ) ^ 2) = xiSqReal L b := by
    rw [← hsecond.2.2.2.2.1]
    simp [twoPointMoment, w, Auxiliary519.wsq, mul_comm]
  have hn₄ : (∑' x : Site, w x * (∑ i, (x i : ℝ) ^ 2) ^ 2) = twoPointMoment L b 4 := by
    simp [twoPointMoment, w, pow_mul (‖latticeEuclid _‖) 2 2, Auxiliary519.wsq, mul_comm]
  rw [hcos, tsum_normalizedTwoPoint hb, hn₂, hn₄] at h
  linarith only [(abs_le.mp h).2]

private theorem gap_at_level {χ d k q s moment m M W rho : ℝ}
    (hh : χ * d = rho) (hχ : 0 < χ)
    (hm : 0 < m) (hM : 0 < M) (hW : 0 < W) (hρ : 0 < rho)
    (hlo : m * q * k ^ 2 ≤ d) (hhi : d ≤ M * q * k ^ 2)
    (hs : q * χ / 4 ≤ s) (hmm : moment ≤ W * (q * χ) ^ 2)
    (hρsmall : 3 * W * (rho / m) ^ 2 ≤ rho / (96 * M)) :
    rho / (96 * M) ≤ k ^ 2 * s / 12 - 3 * k ^ 4 * moment := by
  have hlo' : m * (q * χ * k ^ 2) ≤ rho := by
    rw [← hh]
    convert mul_le_mul_of_nonneg_right hlo hχ.le using 1 <;> ring
  have hhi' : rho ≤ M * (q * χ * k ^ 2) := by
    rw [← hh]
    convert mul_le_mul_of_nonneg_right hhi hχ.le using 1 <;> ring
  have hqk : 0 ≤ q * χ * k ^ 2 := by
    by_contra! hn
    exact hρ.not_ge (hhi'.trans (mul_neg_of_pos_of_neg hM hn).le)
  have hpow : (q * χ * k ^ 2) ^ 2 ≤ (rho / m) ^ 2 :=
    pow_le_pow_left₀ hqk ((le_div_iff₀ hm).2 (by linarith only [hlo'])) 2
  have hrem : 3 * k ^ 4 * moment ≤ rho / (96 * M) := by
    calc
      _ ≤ 3 * k ^ 4 * (W * (q * χ) ^ 2) :=
        mul_le_mul_of_nonneg_left hmm (by positivity)
      _ = 3 * W * (q * χ * k ^ 2) ^ 2 := by ring
      _ ≤ 3 * W * (rho / m) ^ 2 := by gcongr
      _ ≤ _ := hρsmall
  have hmass : rho / (48 * M) ≤ k ^ 2 * s / 12 := by
    have ha := mul_le_mul_of_nonneg_left hs (sq_nonneg k)
    apply (div_le_iff₀ (by positivity : 0 < 48 * M)).2
    have hb := mul_le_mul_of_nonneg_right ha hM.le
    nlinarith only [hb, hhi']
  linarith only [hmass, hrem, show rho / (48 * M) = 2 * (rho / (96 * M)) by ring]

private theorem inv_profile {t z : ℝ → ℝ} {a b mu : ℝ} (hab : a ≤ b)
    (hmu : 0 < mu) (dt : ∀ x ∈ Icc a b, DifferentiableAt ℝ t x)
    (dz : ∀ x ∈ Icc a b, DifferentiableAt ℝ z x)
    (hderiv : ∀ x ∈ Icc a b, deriv t x * (mu * z x - 1) ≤ deriv z x) :
    Real.exp (mu * (t b - t a)) * (z a - mu⁻¹) ≤ z b - mu⁻¹ := by
  let f := fun x => Real.exp (-(mu * t x)) * (z x - mu⁻¹)
  have hf (x) (hx : x ∈ Icc a b) : HasDerivAt f
      (Real.exp (-(mu * t x)) * (deriv z x - deriv t x * (mu * z x - 1))) x := by
    have h := (((dt x hx).hasDerivAt.const_mul mu).neg.exp).mul ((dz x hx).hasDerivAt.sub_const mu⁻¹)
    apply h.congr_deriv
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; positivity [sub_nonneg.mpr (hderiv x (interior_subset hx))])
  have h := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hn := mul_le_mul_of_nonneg_left h (Real.exp_pos (mu * t b)).le
  dsimp only [f] at hn
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hn
  convert hn using 1
  · congr 2
    ring
  · simp

private theorem phi_at_most_one {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : Torus) : phi L b θ ≤ 1 := by
  apply sub_nonneg.mp
  rw [← (phi_defect hb θ).tsum_eq]
  exact tsum_nonneg fun x => mul_nonneg (normalizedTwoPoint_nonneg L b x)
    (sub_nonneg.mpr ((le_abs_self _).trans (Auxiliary23.abs_re_mFourier_le θ x)))

private theorem positive_gap {L : ℕ} (hL : 1 ≤ L) {b a : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (ha : (a : ℝ≥0∞) < criticalIntensity L)
    (haHalf : 0 < (a : ℝ)) (hab : a ≤ b) {e loss : ℝ} (he : 0 ≤ e)
    (heGap : e ≤ loss / 4) (hloss : loss ≤ 1 / 2) (hloss₀ : 0 < loss)
    (ht : e * flowTime L b ≤ 1) (θ : Torus)
    (hstart : phi L a θ ≤ 1 - loss)
    (hphi : ∀ x ∈ Icc a b, 0 < phi L x θ ∧
      (markRayleigh L x θ).re - 1 ≤ -1 + phi L x θ + e) :
    Real.exp (-1) * (loss / 2) * (chiReal L b / chiReal L a) ≤ (phi L b θ)⁻¹ := by
  have ha' : (0 : ℝ) < a := haHalf
  have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.mpr hab
  have hsub (x : ℝ) (hx : x ∈ Icc (a : ℝ) b) :
      0 < x ∧ ENNReal.ofReal x < criticalIntensity L :=
    ⟨ha'.trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt (crit hb)⟩
  have hpos (x : ℝ) (hx : x ∈ Icc (a : ℝ) b) : 0 < phi L x.toNNReal θ :=
    (hphi _ ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hsub x hx).1.le]; exact hx.1,
      Real.toNNReal_le_iff_le_coe.mpr hx.2⟩).1
  let z (x : ℝ) := (phi L x.toNNReal θ)⁻¹
  let mu := 1 - e
  have hmu : 0 < mu := by dsimp [mu]; linarith
  have hdiff (x : ℝ) (hx : x ∈ Icc (a : ℝ) b) :
      HasDerivAt (fun y : ℝ => phi L y.toNNReal θ)
        ((flowG L x * chiReal L x) * ((markRayleigh L x.toNNReal θ).re - 1) *
          phi L x.toNNReal θ) x := by
    obtain ⟨hx₀, hxc⟩ := hsub x hx
    obtain ⟨hd, hr⟩ := phi_time_derivative_rayleigh hL
      (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hxc) θ
    rw [Real.coe_toNNReal _ hx₀.le] at hd hr
    have h := (hd.differentiableAt (Ici_mem_nhds hx₀)).hasDerivAt
    rw [timeDeriv_eq _ hx₀.le hxc, derivWithin_of_mem_nhds (Ici_mem_nhds hx₀)] at hr
    refine h.congr_deriv ?_
    have hspeed := mul_pos ((flowG_flowV_bounds hL (show
      (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hxc)).1) (chiReal_pos hxc)
    rw [Real.coe_toNNReal _ hx₀.le] at hspeed
    linear_combination (div_eq_iff hspeed.ne').1 hr
  have hder (x : ℝ) (hx : x ∈ Icc (a : ℝ) b) :
      HasDerivAt z (-(flowG L x * chiReal L x) * ((markRayleigh L x.toNNReal θ).re - 1) * z x) x := by
    apply ((hdiff x hx).inv (hpos x hx).ne').congr_deriv
    dsimp only [z]
    field_simp [(hpos x hx).ne']
  have hod := inv_profile (t := flowTime L) (z := z) hab' hmu
    (fun x hx => (Auxiliary616.hasDerivAt_flowTime (hsub x hx).1 (hsub x hx).2).differentiableAt)
    (fun x hx => (hder x hx).differentiableAt) (fun x hx => ?_)
  · simp only [z, Real.toNNReal_coe] at hod
    have hinv : mu⁻¹ ≤ 1 + loss / 2 := by
      rw [inv_le_iff_one_le_mul₀ hmu]
      have hsmall : e ≤ 1 / 8 := by linarith
      nlinarith only [heGap, mul_le_mul_of_nonneg_right hsmall (show 0 ≤ loss / 2 by positivity)]
    have hl : 1 + loss ≤ (phi L a θ)⁻¹ := by
      rw [← one_div, le_div_iff₀ (hphi a (left_mem_Icc.mpr hab)).1]
      nlinarith only [mul_le_mul_of_nonneg_right hstart (show 0 ≤ 1 + loss by positivity), sq_nonneg loss]
    have hχa := chiReal_pos (crit ha)
    have hχb := chiReal_pos (crit hb)
    have htimeA := flowTime_nonneg (crit ha)
    have hcomp : Real.exp (-1) * (chiReal L b / chiReal L a) ≤
        Real.exp (mu * (flowTime L b - flowTime L a)) := by
      rw [← exp_flowTime (crit hb), ← exp_flowTime (crit ha), ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
      dsimp only [mu]
      nlinarith only [ht, mul_nonneg he htimeA]
    calc
      _ ≤ Real.exp (mu * (flowTime L b - flowTime L a)) * ((phi L a θ)⁻¹ - mu⁻¹) := by
        rw [mul_right_comm]
        exact mul_le_mul hcomp (by linarith only [hl, hinv]) (by positivity) (by positivity)
      _ ≤ (phi L b θ)⁻¹ - mu⁻¹ := hod
      _ ≤ _ := sub_le_self _ (inv_nonneg.mpr hmu.le)
  · obtain ⟨hx₀, hxc⟩ := hsub x hx
    have hxmem : x.toNNReal ∈ Icc a b := ⟨by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx₀.le]; exact hx.1,
      Real.toNNReal_le_iff_le_coe.mpr hx.2⟩
    have hp := hpos x hx
    have hr := (hphi _ hxmem).2
    have hG := (flowG_flowV_bounds hL (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hxc)).1
    rw [Real.coe_toNNReal _ hx₀.le] at hG
    rw [(Auxiliary616.hasDerivAt_flowTime hx₀ hxc).deriv, (hder x hx).deriv]
    rw [show -(flowG L x * chiReal L x) * ((markRayleigh L x.toNNReal θ).re - 1) * z x =
      (flowG L x * chiReal L x) * (-((markRayleigh L x.toNNReal θ).re - 1) * z x) by ring]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hG.le (chiReal_pos hxc).le)
    calc
      _ = (1 - phi L x.toNNReal θ - e) * z x := by dsimp [mu, z]; field_simp [hp.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hr]) (inv_nonneg.mpr hp.le)

private theorem starting_gap {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hhalf : (1 / 2 : ℝ≥0) ≤ b)
    (hχhalf : chiReal L (1 / 2 : ℝ≥0) ≤ 2)
    {rho m M W radius c loss : ℝ}
    (hρ : 0 < rho) (hρc : rho < c) (hm : 0 < m) (hM : 0 < M) (hW : 0 < W)
    (hloss : loss ≤ min (rho / 16) (rho / (96 * M)))
    (hρsmall : 3 * W * (rho / m) ^ 2 ≤ rho / (96 * M))
    (hlo : ∀ k : Torus, torusFreqNorm k ≤ radius / L →
      m * entryQJ L * torusFreqNorm k ^ 2 ≤ gap L k ∧
        gap L k ≤ M * entryQJ L * torusFreqNorm k ^ 2)
    (hhi : ∀ k : Torus, radius / L ≤ torusFreqNorm k → c ≤ gap L k)
    (hmom : ∀ x ∈ Icc (1 / 2 : ℝ≥0) b,
      entryQJ L * chiReal L x / 4 ≤ xiSqReal L x ∧
      twoPointMoment L x 4 ≤ W * (entryQJ L * chiReal L x) ^ 2)
    (θ : Torus) (hθ : rho ≤ chiReal L b * gap L θ) :
    ∃ a ∈ Icc (1 / 2 : ℝ≥0) b, phi L a θ ≤ 1 - loss ∧
      chiReal L a * gap L θ ≤ max 4 rho := by
  let a₀ : ℝ≥0 := 1 / 2
  have ha₀ : (a₀ : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hhalf).trans_lt hb
  have hd : 0 < gap L θ := by
    by_contra! hn
    exact hρ.not_ge (hθ.trans (mul_nonpos_of_nonneg_of_nonpos (chiReal_pos (crit hb)).le hn))
  rcases le_or_gt rho (chiReal L a₀ * gap L θ) with h | h
  · have hgap := direct_gap hL ha₀ (by norm_num [a₀]) θ
    have hgap' : rho / 16 ≤ gap L θ / (4 * chiReal L a₀) := by
      have hχa := chiReal_pos (crit ha₀)
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hχhalf hd.le
      have h2 := mul_le_mul_of_nonneg_left hχhalf hρ.le
      nlinarith only [h, h1, h2]
    refine ⟨a₀, ⟨le_rfl, hhalf⟩, by linarith [hloss.trans (min_le_left _ _)], ?_⟩
    have htwo : gap L θ ≤ 2 := by unfold gap symbol; linarith [Auxiliary616.neg_one_le_re_Jhat hL θ]
    calc chiReal L a₀ * gap L θ ≤ 2 * 2 := mul_le_mul hχhalf htwo hd.le (by norm_num)
      _ = 4 := by norm_num
      _ ≤ _ := le_max_left _ _
  · obtain ⟨hmχ, honto, _⟩ := chi_bijection hL
    have hmin : chiReal L a₀ ≤ rho / gap L θ := (le_div_iff₀ hd).2 h.le
    have hmax : rho / gap L θ ≤ chiReal L b := (div_le_iff₀ hd).2 hθ
    obtain ⟨x, hx, hχx⟩ := show rho / gap L θ ∈ chiReal L ''
        {x | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L} from
      honto.symm ▸ (show rho / gap L θ ∈ Ici (1 : ℝ) from (chi_one ha₀).trans hmin)
    let a := x.toNNReal
    have ha : (a : ℝ≥0∞) < criticalIntensity L := hx.2
    have hax : (a : ℝ) = x := Real.coe_toNNReal _ hx.1
    have hχa : chiReal L a = rho / gap L θ := by rwa [hax]
    have hmem : a ∈ Icc a₀ b := by
      rw [mem_Icc, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, hax]
      exact ⟨(hmχ.le_iff_le ⟨a₀.coe_nonneg, crit ha₀⟩ hx).mp (hχx ▸ hmin),
        (hmχ.le_iff_le hx ⟨b.coe_nonneg, crit hb⟩).mp (hχx ▸ hmax)⟩
    have hlevel : chiReal L a * gap L θ = rho := by rw [hχa, div_mul_cancel₀ _ hd.ne']
    have hdsmall : gap L θ < c := by linarith only [le_mul_of_one_le_left hd.le (chi_one ha), hlevel, hρc]
    obtain ⟨hglo, hghi⟩ := hlo θ (le_of_not_ge fun hrad => hdsmall.not_ge (hhi θ hrad))
    have aPos : 0 < a := (by norm_num : (0 : ℝ≥0) < 1 / 2).trans_le hmem.1
    have htail := taylor_gap hL ha aPos θ
    have h0 := gap_at_level hlevel (chiReal_pos (crit ha)) hm hM hW hρ hglo hghi
      (hmom a hmem).1 (hmom a hmem).2 hρsmall
    refine ⟨a, hmem, ?_, hlevel.le.trans (le_max_right _ _)⟩
    linarith only [h0, htail, hloss.trans (min_le_right _ _)]

private theorem profile_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hL : 1 ≤ L) {rho e loss : ℝ} (hρ : 0 < rho) (he : 0 ≤ e)
    (heGap : e ≤ loss / 4) (hloss : loss ≤ 1 / 2) (hloss₀ : 0 < loss)
    (ht : e * flowTime L b ≤ 1) (θ : Torus)
    (hstarts : rho ≤ chiReal L b * gap L θ →
      ∃ a ∈ Icc (1 / 2 : ℝ≥0) b, phi L a θ ≤ 1 - loss ∧
        chiReal L a * gap L θ ≤ max 4 rho)
    (hphi : ∀ x ∈ Icc (1 / 2 : ℝ≥0) b, 0 < phi L x θ ∧
      (markRayleigh L x θ).re - 1 ≤ -1 + phi L x θ + e) :
    phi L b θ ≤ (1 + rho + max 4 rho / (Real.exp (-1) * (loss / 2))) /
      (1 + chiReal L b * gap L θ) := by
  let d := gap L θ
  let x := chiReal L b * d
  let H := max 4 rho / (Real.exp (-1) * (loss / 2))
  have hd : 0 ≤ d := sub_nonneg.mpr (Auxiliary616.re_Jhat_le_one hL θ)
  have hx : 0 ≤ x := mul_nonneg (chiReal_pos (crit hb)).le hd
  have hH : 0 ≤ H := by unfold H; positivity
  rw [le_div_iff₀ (show 0 < 1 + x by positivity)]
  have hp := phi_at_most_one hb θ
  rcases le_or_gt x rho with h | h
  · calc
      _ ≤ 1 * (1 + x) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ _ := by linarith
  · obtain ⟨a, ha, hagap, haχ⟩ := hstarts h.le
    have ha' : (a : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr ha.2).trans_lt hb
    have hapos : 0 < (a : ℝ) := by exact_mod_cast (by norm_num : (0 : ℝ≥0) < 1 / 2).trans_le ha.1
    have hp₀ := (hphi b ⟨ha.1.trans ha.2, le_rfl⟩).1
    have h := positive_gap hL hb ha' hapos ha.2 he heGap hloss hloss₀ ht θ hagap
      (fun c hc => hphi c ⟨ha.1.trans hc.1, hc.2⟩)
    have hp' : phi L b θ * x ≤ H := by
      have Hpos : 0 < Real.exp (-1) * (loss / 2) := by positivity
      have hg := (le_div_iff₀ hp₀).1 (show
        Real.exp (-1) * (loss / 2) * (chiReal L b / chiReal L a) ≤ 1 / phi L b θ by
        rw [one_div]; exact h)
      have haχp := chiReal_pos (crit ha')
      apply (le_div_iff₀ Hpos).2
      have hg' : phi L b θ * (Real.exp (-1) * (loss / 2) * chiReal L b) ≤ chiReal L a := by
        simpa only [one_mul] using (div_le_iff₀ haχp).1 (show
          phi L b θ * (Real.exp (-1) * (loss / 2) * chiReal L b) / chiReal L a ≤ 1 from calc
          _ = (Real.exp (-1) * (loss / 2) * (chiReal L b / chiReal L a)) * phi L b θ := by ring
          _ ≤ 1 := hg)
      calc
        _ = (phi L b θ * (Real.exp (-1) * (loss / 2) * chiReal L b)) * d := by dsimp [x]; ring
        _ ≤ chiReal L a * d := mul_le_mul_of_nonneg_right hg' hd
        _ ≤ _ := haχ
    rw [mul_add, mul_one]
    linarith only [hp, hp', hρ]

@[expose] noncomputable def squareHeight (L : ℕ) (b : ℝ≥0) : ℝ≥0∞ :=
  let τ₂ := twoPoint L b ⋆ᵣ₊ twoPoint L b
  ⨆ z, ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z

@[expose] def good (L : ℕ) (A : ℝ) (b : ℝ≥0) : Prop :=
  9 / 10 ≤ flowG L b ∧ |flowS L b / entryQJ L - b| ≤ 1 / 4 ∧
    squareHeight L b ≤ ENNReal.ofReal (A * entryJ L * chiReal L b)

private theorem beta_upper {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 9 / 10 ≤ flowG L b) : (b : ℝ) ≤ 10 / 9 := by
  have h := beta_le_flowB hL hb
  rw [flowB, le_div_iff₀ (by linarith : 0 < flowG L b)] at h
  have hs := (Real.sqrt_le_sqrt (flowG_flowV_bounds hL hb).2.2.2).trans_eq Real.sqrt_one
  nlinarith only [h, hs, mul_le_mul_of_nonneg_left hG b.coe_nonneg]

theorem stopped_moments {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {D : ℝ} (hD : 1 ≤ D) {A : ℝ}
    (hwalk : ∀ x ≤ walkEnd L, 9 / 10 ≤ flowG L x ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x z) ∧
      twoPointMoment L x 4 ≤ D * (entryQJ L * chiReal L x) ^ 2)
    (hgood : ∀ x, walkEnd L < x → x ≤ b → good L A x) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z) ∧
    twoPointMoment L b 4 ≤ (6 * (6 * (16 * (D + 1))) ^ 2 * 24) *
      (entryQJ L * chiReal L b) ^ 2 := by
  let p : Auxiliary1319.Piv L := by
    refine ⟨fun b hb => (entry_pivotal_pointwise_inequalities hL hb).1,
      fun b hb => (entry_pivotal_pointwise_inequalities hL hb).2.1, ?_⟩
    intro t ht z
    have h := (entry_pivotal_pointwise_inequalities hL ht).2.2.2.2.1 z
    exact ⟨h.1, h.2.2.2.2.2.2.1.trans_eq (Auxiliary1319.toK ht z).symm⟩
  have hU i n := Auxiliary1319.ubound p hL hb (D := D + 1) (by linarith) rfl i
    (fun x hx => ?_) n
  · refine ⟨(Auxiliary1319.radial 2 (normalizedTwoPoint_nonneg L b) (fun i => Auxiliary1319.sx hL hb i 2)).1, ?_⟩
    have h := Auxiliary1319.mu_bound hL hb hU 2
    norm_num [Auxiliary1319.B, Auxiliary1319.S, Nat.factorial] at h
    convert h using 1; ring
  · have hxc := (ENNReal.coe_le_coe.mpr hx).trans_lt hb
    rcases le_or_gt x (walkEnd L) with hw | hs
    · obtain ⟨hG, hsum, hm⟩ := hwalk x hw
      exact ⟨hG, Auxiliary1319.initial_second hL hxc hD hsum hm i⟩
    · obtain ⟨hG, hS, _⟩ := hgood x hs hx
      have hupper := beta_upper hL hxc hG
      exact ⟨hG, (Auxiliary1319.stopped_second hL hxc (by linarith [(abs_le.mp hS).2]) i).trans
        (by linarith)⟩

theorem continuous_stops {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < b) {A : ℝ} :
    ContinuousAt (fun x : ℝ≥0 => flowG L x) b ∧
    ContinuousAt (fun x : ℝ≥0 => |flowS L x / entryQJ L - x|) b ∧
    ContinuousAt (squareHeight L) b ∧
    ContinuousAt (fun x : ℝ≥0 => ENNReal.ofReal (A * entryJ L * chiReal L x)) b := by
  have hmem := Ici_mem_nhds (NNReal.coe_pos.mpr hb₀ : 0 < (b : ℝ))
  have hd (x : ℝ≥0) (hx : (x : ℝ≥0∞) < criticalIntensity L) : Auxiliary519.Loss L x :=
    ⟨fun z => (entry_first_merger_loss hx z).1, fun z => (entry_first_merger_loss hx z).2.1,
      fun z => (entry_first_merger_loss hx z).2.2.2.1,
      fun z => (entry_first_merger_loss hx z).2.2.2.2⟩
  have hS := ((Auxiliary519.s_deriv hL hb hd).1.differentiableWithinAt).differentiableAt hmem
  have hχ := ((entry_pivotal_pointwise_inequalities hL hb).2.1.differentiableAt hmem).continuousAt
  have hcoe := NNReal.continuous_coe.continuousAt (x := b)
  have hS' : ContinuousAt (flowS L) b := by
    rw [Auxiliary519.S_eq]
    exact hS.continuousAt.div (hχ.pow 2) (pow_ne_zero 2 (chiReal_pos (crit hb)).ne')
  refine ⟨((g_forcing_identity hL hb).1.differentiableAt hmem).continuousAt.comp hcoe,
    ((hS'.comp hcoe).div_const _ |>.sub hcoe).abs, Auxiliary513.fourth_cont hL hb (hχ.comp hcoe),
    ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul (hχ.comp hcoe))⟩

theorem from_scales {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb₁ : (1 / 2 : ℝ) ≤ b) {A K : ℝ} (hg : good L A b) (hK : 0 < K)
    (hK₁ : entryJ L * entryQJ L ^ 3 ≤ K) :
    continuumC4 / (512 * K) * entryJ L ≤ flowLambda L b := by
  have hG : 9 / 10 ≤ flowG L b := hg.1
  have hβG := beta_le_flowB hL hb
  unfold flowB at hβG
  rw [le_div_iff₀ (by linarith : 0 < flowG L b)] at hβG
  have hV : 1 / 8 ≤ flowV L b := by
    have h := mul_le_mul hb₁ hG (by norm_num) b.coe_nonneg
    have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 20) (show
        (9 / 20 : ℝ) ≤ Real.sqrt (flowV L b) by linarith) 2
    rw [Real.sq_sqrt (flowV_pos (crit hb)).le] at h'
    linarith
  have hq := Auxiliary519.qpos hL
  have hS : flowS L b ≤ 2 * entryQJ L := (div_le_iff₀ hq).1
    (by linarith [(abs_le.mp hg.2.1).2, beta_upper hL hb hG])
  have hSp := flowS_pos hL (by linarith) (crit hb)
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hj := entryJ_pos hL
  have hi : entryJ L * flowS L b ^ 3 ≤ 8 * K := calc
    _ ≤ entryJ L * (2 * entryQJ L) ^ 3 := by gcongr
    _ = 8 * (entryJ L * entryQJ L ^ 3) := by ring
    _ ≤ _ := by gcongr
  rw [flowLambda, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hC4.le
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hv := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hV 2
  nlinarith only [hi, mul_le_mul_of_nonneg_right hv (show 0 ≤ 512 * K by positivity)]

theorem small_parameters {K E ell : ℝ} (hK : 0 < K) (hE : 0 < E) (hell : 0 < ell) :
    ∀ᶠ L : ℕ in atTop, K * entryJ L * (1 + entryS0 L) < 1 / 10 ∧
      E * entryJ L * (1 + entryS0 L) ^ 2 < 1 / 4 ∧
      8 * K * entryJ L * (1 + entryS0 L) ≤ ell / 4 ∧
      (8 * K * entryJ L * (1 + entryS0 L)) * entryS0 L ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four (2 * K)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four (4 * E)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four (16 * K)).eventually
      (gt_mem_nhds (by positivity : 0 < ell / 4)),
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four (16 * K)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL h1 h2 h3 h4
  have hj := entryJ_pos hL
  have hR := one_le_entryR hL
  have hR2 : 1 ≤ entryS0 L := one_le_pow₀ hR
  have hR4 : entryS0 L ^ 2 = entryR L ^ 4 := by unfold entryS0; ring
  have hb1 : 1 + entryS0 L ≤ 2 * entryR L ^ 4 := by
    have h := pow_le_pow_right₀ hR (show 2 ≤ 4 by decide)
    change entryS0 L ≤ entryR L ^ 4 at h
    linarith
  have hb2 : (1 + entryS0 L) ^ 2 ≤ 4 * entryR L ^ 4 := by
    rw [← hR4]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR2) (show 0 ≤ 3 * entryS0 L + 1 by positivity)]
  have hb3 : (1 + entryS0 L) * entryS0 L ≤ 2 * entryR L ^ 4 := by
    rw [← hR4]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR2) (show 0 ≤ entryS0 L by positivity)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hK.le hj.le)
    linarith only [h, h1]
  · have h := mul_le_mul_of_nonneg_left hb2 (mul_nonneg hE.le hj.le)
    linarith only [h, h2]
  · have h := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 8 * K * entryJ L by positivity)
    linarith only [h, h3]
  · have h := mul_le_mul_of_nonneg_left hb3 (show 0 ≤ 8 * K * entryJ L by positivity)
    linarith only [h, h4]

theorem square_from_profile {W : ℝ} (hW : 0 < W) :
    ∃ C ell : ℝ, 0 < C ∧ 0 < ell ∧
    ∀ (L : ℕ), 1 ≤ L → ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      (1 / 2 : ℝ≥0) ≤ b → chiReal L (1 / 2 : ℝ≥0) ≤ 2 →
      entryR L ^ 6 ≤ chiReal L b →
      ∀ err : ℝ, 0 ≤ err → err ≤ ell / 4 → err * flowTime L b ≤ 1 →
      (∀ x ∈ Icc (1 / 2 : ℝ≥0) b, entryQJ L * chiReal L x / 4 ≤ xiSqReal L x ∧
        twoPointMoment L x 4 ≤ W * (entryQJ L * chiReal L x) ^ 2) →
      (∀ x ∈ Icc (1 / 2 : ℝ≥0) b, ∀ θ : UnitAddTorus (Fin 6),
        0 < phi L x θ ∧ (markRayleigh L x θ).re - 1 ≤ -1 + phi L x θ + err) →
      squareHeight L b ≤ ENNReal.ofReal (2 * C * entryJ L * chiReal L b) := by
  obtain ⟨B, c, r, hB, hc, _, hheat⟩ := entry_walk_heat_kernel
  obtain ⟨_, cq, Cq, hcq, hCq, hq⟩ := entry_parameters
  let m := c / Cq
  let M := B / cq
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  let rho := min 1 (min (c / 2) (m ^ 2 / (288 * M * W)))
  have hρ : 0 < rho := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hρhalf : rho ≤ c / 2 := (min_le_right (1 : ℝ) _).trans (min_le_left _ _)
  have hρc : rho < c := hρhalf.trans_lt (half_lt_self hc)
  have hρsmall : 3 * W * (rho / m) ^ 2 ≤ rho / (96 * M) := by
    have h := (min_le_right (1 : ℝ) _).trans
      (min_le_right (c / 2) (m ^ 2 / (288 * M * W)))
    have hh := (le_div_iff₀ (by positivity : 0 < 288 * M * W)).1 h
    have hh' := mul_le_mul_of_nonneg_left hh hρ.le
    rw [div_pow, ← mul_div_assoc]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith only [hh'])
  let ell := min (rho / 16) (rho / (96 * M))
  have hell : 0 < ell := lt_min (by positivity) (by positivity)
  have hell' : ell ≤ 1 / 2 := by
    have h : rho ≤ 1 := min_le_left _ _
    have h1 : ell ≤ rho / 16 := min_le_left _ _
    linarith
  let Af := 1 + rho + max 4 rho / (Real.exp (-1) * (ell / 2))
  let m' := min 1 c
  have hm' : 0 < m' := lt_min one_pos hc
  let C := max (Af ^ 4 * (2 / m') ^ 4 * (6 ^ 6 * 729)) (Af ^ 4 * (2 / m') ^ 4 * B)
  have hC : 0 < C := by dsimp only [C, Af]; positivity
  refine ⟨C, ell, hC, hell, ?_⟩
  intro L hL b hbc hbHalf hχHalf hRχ err hErr hEl hEt hMom hPhi
  obtain ⟨_, hi, hmass, hlo, hhi⟩ := hheat L hL
  have hnorm (θ : Torus) : 0 ≤ gap L θ := sub_nonneg.mpr (Auxiliary616.re_Jhat_le_one hL θ)
  have hχ := chiReal_pos (crit hbc)
  have hJ : Continuous (symbol L) := (Auxiliary269.fourier_facts _ (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L)).2.1
  have hfGap (θ : Torus) : m' * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ gap L θ ∨ m' ≤ gap L θ := by
    rcases le_total (torusFreqNorm θ) (r / L) with hl | hh
    · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg _)) (sq_nonneg _)) (hlo θ hl).1)
    · exact Or.inr ((min_le_right _ _).trans (hhi θ hh))
  have henv θ : 0 < phi L b θ ∧ phi L b θ ≤ Af / (1 + chiReal L b * gap L θ) := by
    refine ⟨(hPhi b ⟨hbHalf, le_rfl⟩ θ).1, profile_bound hbc hL hρ hErr
      hEl hell' hell hEt θ ?_ (fun x hx => hPhi x hx θ)⟩
    refine starting_gap hL hbc hbHalf hχHalf hρ hρc hm hM hW le_rfl hρsmall
      (fun k hk => ?_) hhi hMom θ
    have hLow : m * entryQJ L ≤ c * (L : ℝ) ^ 2 := by
      dsimp [m]; rw [div_mul_eq_mul_div, div_le_iff₀ hCq]
      nlinarith only [mul_le_mul_of_nonneg_left (hq L hL).2.1 hc.le]
    have hHigh : B * (L : ℝ) ^ 2 ≤ M * entryQJ L := by
      dsimp [M]; rw [div_mul_eq_mul_div, le_div_iff₀ hcq]
      nlinarith only [mul_le_mul_of_nonneg_left (hq L hL).1 hB.le]
    exact ⟨(mul_le_mul_of_nonneg_right hLow (sq_nonneg _)).trans (hlo k hk).1,
      (hlo k hk).2.trans (mul_le_mul_of_nonneg_right hHigh (sq_nonneg _))⟩
  obtain ⟨hi', hbound⟩ := Auxiliary1050.square_integral (A := Af) (B := B) (C := C)
    hL hχ hm' (min_le_left _ _) (le_max_left _ _) (le_max_right _ _) hJ
    (Auxiliary616.norm_Jhat_le_one hL) hi hmass (gap L) (continuous_const.sub (Complex.continuous_re.comp hJ))
    hnorm hfGap
  have hinv := Auxiliary1050.square_inversion hL hbc (symbol L) (fun _ => rfl) (gap L) henv hi'
  have h := mul_le_mul_of_nonneg_left hRχ (mul_nonneg hC.le (entryJ_pos hL).le)
  refine hinv.trans (ENNReal.ofReal_le_ofReal (hbound.trans ?_))
  calc
    _ ≤ C * entryJ L * chiReal L b + C * entryJ L * chiReal L b := add_le_add le_rfl h
    _ = _ := by ring

@[expose] noncomputable def height (L : ℕ) (b : ℝ≥0) : ℝ≥0∞ :=
  ⨆ z, ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊
    (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) z

structure ScaleData (L : ℕ) (b : ℝ≥0) (K : ℝ) : Prop where
  triangle : height L b ≤ ENNReal.ofReal (K * entryJ L * (1 + flowTime L b))
  G_nonneg : 0 ≤ 1 - flowG L b
  G_defect : 1 - flowG L b ≤ (((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊
    (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) 0).toReal
  weighted : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L b z *
    ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b)) z) ≤
    ENNReal.ofReal (K * entryJ L * entryQJ L * chiReal L b)

theorem scale_data {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, A ≤ K ∧ ∀ L : ℕ, 1 ≤ L → ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      (∀ x ≤ b, 9 / 10 ≤ flowG L x ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x z) ∧
        twoPointMoment L x 4 ≤ A * (entryQJ L * chiReal L x) ^ 2 ∧
        squareHeight L x ≤ ENNReal.ofReal (A * entryJ L * chiReal L x)) →
      ScaleData L b K := by
  obtain ⟨K₃, _, hk3⟩ := entry_dyadic_kernel_norms (9 / 10) A (by norm_num) hA
  obtain ⟨Kw, _, hw⟩ := entry_dyadic_weighted_loop (9 / 10) A (by norm_num) hA
    0 1 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let K := max A (max K₃ Kw)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro L hL b hbc hpast
  have hmonoχ := (chi_bijection hL).1
  have hist (y : ℝ≥0) (hy : (y : ℝ≥0∞) < criticalIntensity L) (_ : 1 ≤ chiReal L y)
      (hxy : chiReal L y ≤ chiReal L b) :=
    hpast y (NNReal.coe_le_coe.mp
      ((hmonoχ.le_iff_le ⟨y.coe_nonneg, crit hy⟩ ⟨b.coe_nonneg, crit hbc⟩).1 hxy))
  have h3 := (hk3 L hL b hbc hist).2.1
  have hj := (entryJ_pos hL).le
  have hq := (Auxiliary519.qpos hL).le
  have h3' : height L b ≤ ENNReal.ofReal (K * entryJ L * (1 + flowTime L b)) :=
    h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left K₃ Kw).trans (le_max_right A _)) hj)
      (add_nonneg zero_le_one (flowTime_nonneg (crit hbc)))))
  have hfin := ((le_iSup _ (0 : Site)).trans h3').trans_lt ENNReal.ofReal_lt_top
  obtain ⟨h0, hdef⟩ := Auxiliary1318.mass_deficit hL hbc (fun x hx => entry_first_merger_loss hx) hfin
  have atom (f : Site → ℝ≥0∞) : ((fun z : Site => if z = 0 then 1 else 0) ⋆ᵣ₊ f) = f := by
    ext z
    rw [Auxiliary516.conv_eq_tsum, tsum_eq_single 0]
    · simp
    · intro y hy; simp [hy]
  have hweighted := hw L hL b hbc hist
  change (∑' z, Auxiliary519.w z * (((fun y : Site => if y = 0 then 1 else 0) ⋆ᵣ₊ twoPoint L b) z) *
    Auxiliary519.K L b z) ≤ ENNReal.ofReal (Kw * entryJ L * entryQJ L ^ 1 * chiReal L b ^ 1) at hweighted
  rw [atom, pow_one, pow_one] at hweighted
  exact ⟨h3', h0, by
    have hreal := ENNReal.toReal_mono hfin.ne hdef
    rwa [ENNReal.toReal_ofReal h0] at hreal,
    hweighted.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right K₃ Kw).trans (le_max_right A _)) hj) hq) (chiReal_pos (crit hbc)).le))⟩

theorem spatial_stop {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {K : ℝ} (hK : 0 < K) (hEs : ((4 * (1 + K) * K + K) / (9 / 10)) *
      entryJ L * (1 + flowTime L b) ^ 2 < 1 / 4)
    (hdata : ∀ x ≤ b, ScaleData L x K ∧ 9 / 10 ≤ flowG L x ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x z) ∧
      twoPointMoment L x 4 ≤ K * (entryQJ L * chiReal L x) ^ 2) :
    |flowS L b / entryQJ L - b| < 1 / 4 := by
  have hq₀ := Auxiliary519.qpos hL
  let E := (4 * (1 + K) * K + K) / (9 / 10)
  have hE : 0 < E := by dsimp [E]; positivity
  have hfirst (x : ℝ≥0) (hx : (x : ℝ≥0∞) < criticalIntensity L) : Auxiliary519.Loss L x :=
    ⟨fun z => (entry_first_merger_loss hx z).1, fun z => (entry_first_merger_loss hx z).2.1,
      fun z => (entry_first_merger_loss hx z).2.2.2.1,
      fun z => (entry_first_merger_loss hx z).2.2.2.2⟩
  have hxI : ∀ y ∈ Icc (0 : ℝ) (b : ℝ), Auxiliary519.Point L y (9 / 10) E := by
    intro y hy
    let t := y.toNNReal
    have ht : t ≤ b := Real.toNNReal_le_iff_le_coe.mpr hy.2
    have htc := (ENNReal.coe_le_coe.mpr ht).trans_lt hb
    obtain ⟨hd, hG, hsum, hM⟩ := hdata t ht
    have h := Auxiliary519.point (by norm_num : 0 < (9 / 10 : ℝ)) hK hL htc hfirst hG
      (entry_pivotal_pointwise_inequalities hL htc).2.1 hd.G_nonneg hd.G_defect hsum hM
      ((le_iSup _ _).trans hd.triangle) hd.weighted
    rwa [Real.coe_toNNReal _ hy.1] at h
  have hB := Auxiliary519.integrated b.coe_nonneg hL hE hxI
  rw [show flowS L b / entryQJ L - b = (flowS L b - entryQJ L * b) / entryQJ L by
    field_simp, abs_div, abs_of_pos hq₀, div_lt_iff₀ hq₀]
  have hh : E * entryJ L * (1 + flowTime L b) ^ 2 < 1 / 4 := hEs
  exact hB.trans_lt (by convert mul_lt_mul_of_pos_right hh hq₀ using 1; ring)

theorem rayleigh_stop {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {K : ℝ} (hK : 0 < K) (hd : ScaleData L b K)
    (hsq : squareHeight L b ≤ ENNReal.ofReal (K * entryJ L * chiReal L b))
    (hsmall : K * entryJ L * (1 + flowTime L b) ≤ 1 / 2) (θ : UnitAddTorus (Fin 6)) :
    0 < phi L b θ ∧ (markRayleigh L b θ).re - 1 ≤
      -1 + phi L b θ + 8 * K * entryJ L * (1 + flowTime L b) := by
  obtain ⟨_, _, hspec⟩ := entry_deletion_spectrum_bounds
  have hs := (hspec L hL b hb).2.2.2.2 θ
  have hH := hd.G_defect.trans
    (ENNReal.toReal_mono (hd.triangle.trans_lt ENNReal.ofReal_lt_top).ne (le_iSup _ _))
  have hError := (logistic_error_estimate hK (entryJ_pos hL) (flowTime_nonneg (crit hb))
    (chiReal_pos (crit hb)) hd.G_nonneg hH hd.triangle hsq hsmall).2.2.2.2
  have hray := logistic_rayleigh hs.1 (phi_at_most_one hb θ) (hspec L hL b hb).2.1
    (sub_nonneg.mp hd.G_nonneg) (Auxiliary616.re_Jhat_le_one hL θ) hs.2.2.2.2.1
  rw [← ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne, ← chiReal_coe] at hray
  let E := (flowG L b)⁻¹ - 1 +
    (height L b + 2 * (squareHeight L b / ENNReal.ofReal (chiReal L b))).toReal / flowG L b
  change E ≤ _ at hError
  change _ ≤ -1 + phi L b θ + E at hray
  exact ⟨hs.1, hray.trans (add_le_add le_rfl hError)⟩

structure WalkData (L : ℕ) (D : ℝ) : Prop where
  half : (1 / 2 : ℝ≥0) ≤ walkEnd L
  chi_half : chiReal L (1 / 2 : ℝ≥0) ≤ 2
  chi_end : entryR L ^ 6 ≤ chiReal L (walkEnd L)
  time_end : flowTime L (walkEnd L) < entryS0 L / 8
  bounds : ∀ x ≤ walkEnd L, (x : ℝ≥0∞) < criticalIntensity L ∧ 9 / 10 ≤ flowG L x ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x z) ∧
    twoPointMoment L x 4 ≤ D * (entryQJ L * chiReal L x) ^ 2 ∧
    squareHeight L x ≤ ENNReal.ofReal (D * entryJ L * chiReal L x)

theorem walk_data : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ L in atTop, 1 ≤ L ∧ WalkData L D := by
  obtain ⟨D, hD, hwalk⟩ := entry_walk_initial_bounds
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hRlim : Tendsto entryR atTop atTop := tendsto_atTop_mono
    (fun L => by rw [entryR_eq]; linarith) tendsto_log_rangeCount
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), Auxiliary1319.walk_small hD,
    Auxiliary1050.eventually_entry hD₀, (tendsto_atTop.1 hRlim) (Real.log D + 1),
    (tendsto_atTop.1 hRlim) 16] with L hL hsmall ⟨heHalf, heR⟩ hlog hR
  let e := walkEnd L
  obtain ⟨hec, _, _, _, _, hχe, hχe', _, _, _, _, _, _, _⟩ := hwalk L hL e le_rfl
  refine ⟨hL, ⟨heHalf, ?_, heR.trans hχe, ?_, ?_⟩⟩
  · have h := (hwalk L hL (1 / 2) heHalf).2.2.2.1
    have hh : (1 / 2 : ℝ) ≤ (chiReal L (1 / 2 : ℝ≥0))⁻¹ := by
      convert h using 1
      norm_num
    rw [inv_eq_one_div, le_div_iff₀ (chiReal_pos (crit (hwalk L hL _ heHalf).1))] at hh
    linarith
  · have hj := entryJ_pos hL
    have hpow := Real.rpow_lt_one hj.le (Auxiliary521.entryJ_lt_one hL) (by norm_num : (0 : ℝ) < 1 / 100)
    have hgap : 1 - (e : ℝ) = entryJ L ^ (1 / 100 : ℝ) := by
      dsimp only [e, walkEnd]
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hpow.le)]
      ring
    have hloggap : Real.log ((1 - (e : ℝ))⁻¹) = (entryR L - 1) / 100 := by
      rw [hgap, Real.log_inv, Real.log_rpow hj, entryR, Real.log_inv]
      ring
    have h := Real.log_le_log (chiReal_pos (crit hec)) hχe'
    rw [Real.log_mul hD₀.ne' (show 0 < (1 - (e : ℝ))⁻¹ by rw [hgap]; positivity).ne', hloggap] at h
    change flowTime L e < _
    unfold flowTime entryS0
    nlinarith only [h, hlog, hR, mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ entryR L by linarith)]
  · intro x hx
    obtain ⟨hxc, _, _, _, _, _, _, _, _, hg, htri, hsq, hsum, hM⟩ := hwalk L hL x hx
    have hle := (le_iSup _ (0 : Site)).trans (htri.trans (ENNReal.ofReal_le_ofReal (hsmall x hx)))
    exact ⟨hxc, by linarith only [hg.trans (ENNReal.toReal_le_of_le_ofReal (by norm_num) hle)],
      hsum, hM, hsq⟩

theorem close_stops {L : ℕ} (hL : 1 ≤ L) {e : ℝ≥0}
    (hec : (e : ℝ≥0∞) < criticalIntensity L) (he₀ : 0 < e) (heEnd : flowTime L e < entryS0 L)
    {A : ℝ}
    (improve : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → e ≤ b → flowTime L b ≤ entryS0 L →
      (∀ x, e < x → x ≤ b → good L A x) →
      9 / 10 < flowG L b ∧ |flowS L b / entryQJ L - b| < 1 / 4 ∧
        squareHeight L b < ENNReal.ofReal (A * entryJ L * chiReal L b)) :
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L e ≤ flowTime L β →
      flowTime L β ≤ entryS0 L → good L A β := by
  obtain ⟨hmonoχ, _, hsurj⟩ := chi_bijection hL
  have hmono := Auxiliary1050.time_mono hmonoχ
  have hgood_open (b : ℝ≥0) (hbc : (b : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < b)
      (hs' : 9 / 10 < flowG L b ∧ |flowS L b / entryQJ L - b| < 1 / 4 ∧
        squareHeight L b < ENNReal.ofReal (A * entryJ L * chiReal L b)) :
      ∀ᶠ x in 𝓝 b, good L A x := by
    obtain ⟨hg, hs, hk, hc'⟩ := continuous_stops hL hbc hb₀ (A := A)
    filter_upwards [hg.eventually (lt_mem_nhds hs'.1), hs.eventually (gt_mem_nhds hs'.2.1),
      hk.eventually_lt hc' hs'.2.2] with x h1 h2 h3 using ⟨h1.le, h2.le, h3.le⟩
  have heGood := improve e hec le_rfl heEnd.le (fun _ hx hx' => (hx.not_ge hx').elim)
  have hbad (b : ℝ≥0) (hbc : (b : ℝ≥0∞) < criticalIntensity L) (heb : e < b)
      (hng : ¬ good L A b) : ∀ᶠ x in 𝓝 b, ¬ good L A x := by
    obtain ⟨hg, hs, hk, hc'⟩ := continuous_stops hL hbc (he₀.trans heb) (A := A)
    by_cases hG : 9 / 10 ≤ flowG L b
    · by_cases hS : |flowS L b / entryQJ L - b| ≤ 1 / 4
      · have hh := lt_of_not_ge (fun h3 => hng ⟨hG, hS, h3⟩)
        filter_upwards [hc'.eventually_lt hk hh] with x hx
        exact fun hh => hx.not_ge hh.2.2
      · filter_upwards [hs.eventually (lt_mem_nhds (lt_of_not_ge hS))] with x hx
        exact fun hh => hx.not_ge hh.2.1
    · filter_upwards [hg.eventually (gt_mem_nhds (lt_of_not_ge hG))] with x hx
      exact fun hh => hx.not_ge hh.1
  obtain ⟨heT, hTs, hgood⟩ := Auxiliary513.firstExit hec heEnd hmono (hgood_open e hec he₀ heGood) hbad
  have heT₀ : 0 < flowTime L e := by
    have hzero : ((0 : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr (show 0 ≤ e by positivity)).trans_lt hec
    simpa [Auxiliary745.flowTime_zero] using hmono hzero hec he₀
  have hclosed := Auxiliary1050.close_exit hmono hsurj heT₀ heT hTs hgood (fun b hbc hbt => by
    have heb := (hmono.le_iff_le hec hbc).1 (heT.le.trans hbt.ge)
    refine hgood_open b hbc (he₀.trans_le heb) (improve b hbc heb (hbt.le.trans hTs) ?_)
    intro x hex hxb
    have hxc := (ENNReal.coe_le_coe.mpr hxb).trans_lt hbc
    exact hgood x hxc ((hmono.le_iff_le hec hxc).2 hex.le)
      (((hmono.le_iff_le hxc hbc).2 hxb).trans hbt.le))
  exact fun b hb he hEnd => hgood b hb he (hEnd.trans hclosed.ge)

end Z6.Auxiliary1343

end
