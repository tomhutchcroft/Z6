module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.ChiBijection
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.EntryDeletionSpectrumBounds
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Assembly.PhiBounds
import Z6.Assembly.SpatialMomentFlow
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import all Z6.Proofs.EntryCoarseBootstrapSetup
import all Z6.Proofs.EntryCoarseSquareStopCloses
import all Z6.Proofs.EntryStoppedForcingBeforeVarianceTransient

/-!
# Estimates for the stopped scalar equations
For uniformity in the square threshold we first recover the absolute square estimate on the given
history.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1332

theorem sub {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb

theorem speed {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x)
    (hs : ENNReal.ofReal x < criticalIntensity L) : 0 < flowG L x * chiReal L x := by
  have hg := (flowG_flowV_bounds hL (β := x.toNNReal) hs).1
  rw [Real.coe_toNNReal _ hx] at hg
  exact mul_pos hg (chiReal_pos hs)

theorem clock {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x)
    (hs : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivWithinAt (flowTime L) (flowG L x * chiReal L x) (Ici 0) x := by
  rw [← derivWithin_flowTime hx hs]
  exact (differentiableWithinAt_of_derivWithin_ne_zero
    (by rw [derivWithin_flowTime hx hs]; exact (speed hL hx hs).ne')).hasDerivWithinAt

private theorem grow {a b δ D : ℝ} (hab : a ≤ b) {p t v r : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, 0 < p x ∧ 0 < v x ∧
      HasDerivWithinAt t (v x) (Ici 0) x ∧
      HasDerivWithinAt p ((r x - 1) * p x * v x) (Ici 0) x ∧
      r x ≤ (1 - δ) * D * p x + δ)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hd : δ * (t b - t a) ≤ 1)
    {X : ℝ} (hx : 0 ≤ X) (hs : X ≤ (p a)⁻¹ - D) :
    Real.exp (t b) / Real.exp (t a) / Real.exp 1 * X ≤ (p b)⁻¹ := by
  let E x := Real.exp (-(1 - δ) * t x)
  let F x := E x * ((p x)⁻¹ - D)
  let f x := E x * v x * (((1 - δ) * D * p x + δ - r x) / p x)
  have hf (x) (h₁ : x ∈ Icc a b) : HasDerivWithinAt F (f x) (Icc a b) x := by
    obtain ⟨hp, -, ht, hdp, -⟩ := h x h₁
    refine HasDerivWithinAt.mono (t := Ici (0 : ℝ)) ?_ (fun _ hy => ha.trans hy.1)
    refine (((ht.const_mul (-(1 - δ))).exp).mul
      ((hdp.inv hp.ne').sub_const D)).congr_deriv ?_
    simp only [f, E, Pi.inv_apply]
    field_simp
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousWithinAt) (f' := f)
    (fun x hx => (hf x (interior_subset hx)).mono interior_subset) (by
      intro x h₁
      obtain ⟨hp, hv, -, -, hr⟩ := h x (interior_subset h₁)
      exact mul_nonneg (mul_pos (Real.exp_pos _) hv).le (div_nonneg (sub_nonneg.mpr hr) hp.le))
  have hn := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  calc
    _ ≤ E a / E b * X := by
      apply mul_le_mul_of_nonneg_right _ hx
      unfold E
      rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_sub, Real.exp_le_exp]
      linarith
    _ ≤ (p b)⁻¹ - D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), mul_comm _ (E b)]
      exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans hn
    _ ≤ _ := sub_le_self _ hD

private theorem spectral {r J : ℂ} {p G H U δ d : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hg : 1/2 ≤ G) (hg' : G ≤ 1) (hdef : 1 - G ≤ δ/8)
    (hh : H ≤ δ/8) (hu : U ≤ δ/8) (hd : 0 ≤ d)
    (hj : J.re ≤ 1 - d) (hδ : δ ≤ 1/2)
    (hr : ‖r - J * (p / G : ℝ)‖ ≤ (H + 2*U) / G) :
    r.re ≤ (1 - δ) * (1 - d + 2*δ) * p + δ := by
  have h := (Complex.re_le_norm _).trans hr
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at h
  have hG : 0 < G := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hj (div_nonneg hp.le hG.le)
  have h2 : (1-d) * (p/G) ≤ (1-d)*p + (1-G)/G := by
    rw [← mul_div_assoc, ← sub_le_iff_le_add', div_sub' hG.ne', div_le_div_iff_of_pos_right hG]
    nlinarith [mul_le_of_le_one_left hp.le (show 1-d ≤ 1 by linarith),
      mul_le_mul_of_nonneg_right (show (1-d)*p ≤ 1 by nlinarith) (sub_nonneg.mpr hg')]
  have h3 : (1-G)/G + (H+2*U)/G ≤ δ := by
    rw [← add_div, div_le_iff₀ hG]; nlinarith
  have h4 : 1-d ≤ (1-δ)*(1-d+2*δ) := by nlinarith
  linarith only [h, h1, h2, h3, mul_le_mul_of_nonneg_right h4 hp.le]

private theorem taylor {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (h0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {M ρ : ℝ}
    (hm : 3 * M * ρ ≤ 1/48) (θ : UnitAddTorus (Fin 6))
    (hρ : chiReal L b * (entryQJ L * torusFreqNorm θ ^ 2) = ρ)
    (hs : 1/2 * entryQJ L * chiReal L b ≤ xiSqReal L b)
    (h4 : Summable fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z)
    (h4' : twoPointMoment L b 4 ≤ M * (entryQJ L * chiReal L b) ^ 2) :
    1 + ρ/48 ≤ (phi L b θ)⁻¹ := by
  obtain ⟨h2, -, -, -, he, -⟩ := spatial_moment_flow hL h0 hb 2
  have h := (abs_le.mp (Auxiliary383.phi_taylor hb θ h2 h4)).2
  rw [he] at h
  have hpos := chiReal_pos (sub hb)
  have hq := Auxiliary521.entryQJ_pos hL
  have hρ0 : 0 ≤ ρ := by rw [← hρ]; positivity
  have h1 : 3 * torusFreqNorm θ ^ 4 * twoPointMoment L b 4 ≤ ρ/48 := by
    calc
      _ ≤ 3 * torusFreqNorm θ ^ 4 * (M * (entryQJ L * chiReal L b) ^ 2) := by gcongr
      _ = 3 * M * ρ * ρ := by rw [← hρ]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hm hρ0]
  have h2' : phi L b θ ≤ 1 - ρ/48 := by
    linarith only [h, h1, hρ, mul_le_mul_of_nonneg_left hs (sq_nonneg (torusFreqNorm θ))]
  obtain ⟨-, -, hp, hp'⟩ := phi_bounds hL hb θ
  rw [← one_div, le_div_iff₀ (hp.trans_le hp')]
  nlinarith [mul_le_mul_of_nonneg_left h2' (show 0 ≤ 1 + ρ/48 by positivity)]

private theorem envelope {L : ℕ} (hL : 1 ≤ L) {e b : ℝ≥0} (he : 0 < e) (heb : e ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    {k d δ ρ : ℝ} (hk : 0 < k) (hk' : k ≤ 1/200) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hr : 0 < ρ) (hr' : ρ < 1) (hδ : 0 ≤ δ) (ht : δ * flowTime L b ≤ 1)
    (hsmall : 4 * δ * chiReal L e ≤ k * ρ)
    (hgap : ∀ y ∈ Icc e b, chiReal L y * d = ρ → 1 + ρ/48 ≤ (phi L y θ)⁻¹)
    (hspec : ∀ y : ℝ≥0, y ≤ b → (markRayleigh L y θ).re ≤
      (1 - δ) * (1 - k*d + 2*δ) * phi L y θ + δ) :
    0 < phi L b θ ∧ phi L b θ ≤ (2 + 2 * Real.exp 1 / k) / (1 + chiReal L b * d) := by
  obtain ⟨-, hp1, hx, hx'⟩ := phi_bounds hL hb θ
  have hp := hx.trans_le hx'
  have hc := chiReal_pos (sub hb)
  refine ⟨hp, (le_div_iff₀ (by positivity)).mpr ?_⟩
  by_cases h : chiReal L b * d < ρ
  · have := mul_le_of_le_one_left (show 0 ≤ 1 + chiReal L b * d by positivity) hp1
    linarith [show 0 < 2 * Real.exp 1 / k by positivity]
  have hec : (e : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr heb).trans_lt hb
  have heχ := one_le_chiReal (sub hec)
  let D := 1 - k*d + 2*δ
  have hD : 0 ≤ D := by unfold D; nlinarith
  have start : ∃ a : ℝ≥0, a ≤ b ∧ k/2 * d * chiReal L a ≤ (phi L a θ)⁻¹ - D := by
    by_cases h₀ : ρ ≤ chiReal L e * d
    · have hz : ((0 : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := by
        exact (ENNReal.coe_le_coe.mpr ((bot_le : (0 : ℝ≥0) ≤ b))).trans_lt hb
      obtain ⟨-, h1, h2, h3⟩ := phi_bounds hL hz θ
      have hs : 4 * δ ≤ k*d := by
        apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le heχ)
        linarith only [hsmall, mul_le_mul_of_nonneg_left h₀ hk.le]
      refine ⟨0, bot_le, ?_⟩
      rw [NNReal.coe_zero, Auxiliary815.chiReal_zero']
      unfold D
      linarith only [hs, (one_le_inv_iff₀.mpr ⟨h2.trans_le h3, h1⟩)]
    · have cont : ContinuousOn (fun y : ℝ≥0 => chiReal L y * d) (Icc e b) := by
        intro y hy
        have hyc := (ENNReal.coe_le_coe.mpr hy.2).trans_lt hb
        exact (((Auxiliary513.flow_cont hL (he.trans_le hy.1) hyc (flowG_flowV_bounds hL hyc).1).1
          ).mul continuousAt_const).continuousWithinAt
      obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc heb cont (show ρ ∈ Icc _ _ from
        ⟨le_of_not_ge h₀, le_of_not_gt h⟩)
      refine ⟨y, hy.2, ?_⟩
      change chiReal L y * d = ρ at hy'
      rw [mul_assoc, mul_comm d, hy']
      have hh : 4*δ ≤ k*ρ := (le_mul_of_one_le_right (by positivity) heχ).trans hsmall
      unfold D
      nlinarith only [hh, hr, mul_le_mul_of_nonneg_right hk' hr.le, hgap y hy hy', mul_nonneg hk.le hd]
  obtain ⟨a, ha, hstart⟩ := start
  have hac := (ENNReal.coe_le_coe.mpr ha).trans_lt hb
  have hca := chiReal_pos (sub hac)
  let p := fun x : ℝ => phi L x.toNNReal θ
  let v := fun x => flowG L x * chiReal L x
  let r := fun x : ℝ => (markRayleigh L x.toNNReal θ).re
  have hg := grow (p := p) (v := v) (r := r) (t := flowTime L) (δ := δ)
    (NNReal.coe_le_coe.mpr ha) (by
      intro x hI
      have hx0 := a.coe_nonneg.trans hI.1
      have hs := (ENNReal.ofReal_le_ofReal hI.2).trans_lt (sub hb)
      have hsp := speed hL hx0 hs
      obtain ⟨h1,h2⟩ := phi_time_derivative_rayleigh hL (β := x.toNNReal) hs θ
      rw [Real.coe_toNNReal _ hx0] at h1 h2
      have h3 := phi_bounds hL (β := x.toNNReal) hs θ
      refine ⟨h3.2.2.1.trans_le h3.2.2.2, hsp, clock hL hx0 hs, ?_,
        hspec _ (Real.toNNReal_le_iff_le_coe.mpr hI.2)⟩
      rw [timeDeriv_eq _ hx0 hs, div_eq_iff hsp.ne'] at h2
      exact h1.hasDerivWithinAt.congr_deriv h2) a.coe_nonneg hD
    ((mul_le_mul_of_nonneg_left (sub_le_self _ (flowTime_nonneg (sub hac))) hδ).trans ht)
    (by positivity) (by simpa only [p, Real.toNNReal_coe] using hstart :
      k / 2 * d * chiReal L a ≤ (p a)⁻¹ - D)
  rw [exp_flowTime (sub hb), exp_flowTime (sub hac), show p b = phi L b θ by simp [p],
    ← one_div (phi L b θ), le_div_iff₀ hp] at hg
  have hbound : phi L b θ * (chiReal L b * d) ≤ 2 * Real.exp 1 / k := by
    field_simp at hg ⊢
    linarith only [hg]
  linarith only [hp1, hbound]

theorem small (A : ℝ) (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, entryJ L ^ (1 / 100 : ℝ) * entryR L ^ 6 ≤ A := by
  filter_upwards [Auxiliary1050.eventually_entry (inv_pos.mpr hA), eventually_ge_atTop 1]
    with L h hL
  have hj := entryJ_pos hL
  have h1 := Real.rpow_lt_one hj.le (Auxiliary521.entryJ_lt_one hL) (by norm_num : (0:ℝ) < 1/100)
  have h2 := h.2
  rw [inv_inv, Real.coe_toNNReal _ (sub_pos.mpr h1).le, sub_sub_cancel, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hj _), mul_comm] at h2
  exact h2

theorem gap_sq {L : ℕ} (hL : 1 ≤ L) :
    entryJ L ≤ (entryJ L ^ (1/100 : ℝ)) ^ 2 := by
  rw [← Real.rpow_mul_natCast (entryJ_pos hL).le]
  simpa using Real.rpow_le_rpow_of_exponent_ge (entryJ_pos hL) (Auxiliary521.entryJ_lt_one hL).le
    (show (1/100 : ℝ) * (↑(2 : ℕ) : ℝ) ≤ 1 by norm_num)

private theorem estimate {L : ℕ} (hL : 1 ≤ L) {y : ℝ≥0} (hy : (y : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {w δ : ℝ} (hw : 0 ≤ w) (hδ : δ ≤ 1/2)
    (hj : (∑' z, (interaction L z : ℂ) * mFourier z θ).re ≤ 1 - w)
    (h : let τ := twoPoint L y
         let τ₂ := τ ⋆ᵣ₊ τ
         let J := fun z => ENNReal.ofReal (interaction L z)
         1/2 ≤ flowG L y ∧ 1 - flowG L y ≤ δ/8 ∧
         (⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ₂)) z) ≤ ENNReal.ofReal (δ/8) ∧
         (⨆ z, (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z) ≤ ENNReal.ofReal (δ/8 * chiReal L y)) :
    (markRayleigh L y θ).re ≤ (1-δ)*(1-w+2*δ)*phi L y θ + δ := by
  obtain ⟨hg, hdef, hh, hu⟩ := h
  have hG := (flowG_flowV_bounds hL hy).2.1
  have hd : 0 ≤ δ/8 := by linarith only [hdef,hG]
  have hc := chiReal_pos (sub hy)
  obtain ⟨_, _, hs⟩ := entry_deletion_spectrum_bounds
  obtain ⟨hp, -, -, -, hn, -⟩ := (hs L hL y hy).2.2.2.2 θ
  refine spectral hp (phi_bounds hL hy θ).2.1 hg hG hdef
    (ENNReal.toReal_le_of_le_ofReal hd hh) (U := δ/8) le_rfl hw hj hδ (hn.trans ?_)
  apply div_le_div_of_nonneg_right _ (flowG_flowV_bounds hL hy).1.le
  refine ENNReal.toReal_add_le.trans (add_le_add le_rfl ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_div, ← chiReal_coe]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mpr
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hd hc.le) hu)) (by norm_num)

/-- An absolute square constant from a threshold-dependent history estimate.
The Rayleigh estimate retains the real interaction transform all the way back to zero. -/
theorem square {M W c : ℝ} (hM : 0 < M) (_hW : 0 < W) (hc : 0 < c) :
    ∃ S > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ L : ℕ in atTop,
    let J := fun z => ENNReal.ofReal (interaction L z)
    let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
    let sq := fun y : ℝ≥0 =>
      let τ := twoPoint L y
      let τ₂ := τ ⋆ᵣ₊ τ
      ⨆ z, (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z
    Integrable (fun θ => ‖Jhat θ‖) → (∫ θ, ‖Jhat θ‖) ≤ W * entryJ L * entryR L ^ 6 →
    (∀ θ, c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ 1 - (Jhat θ).re ∨ c ≤ 1 - (Jhat θ).re) →
    ∀ e b : ℝ≥0, 0 < e → e ≤ b → (b : ℝ≥0∞) < criticalIntensity L →
    flowTime L b ≤ entryS0 L → entryR L ^ 6 ≤ chiReal L e →
    chiReal L e ≤ (entryJ L ^ (1/100 : ℝ))⁻¹ →
    (∀ y : ℝ≥0, y ≤ b →
      let τ := twoPoint L y
      let H := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
      1/2 ≤ flowG L y ∧ ENNReal.ofReal (1 - flowG L y) ≤ H 0 ∧
      (⨆ z, H z) ≤ ENNReal.ofReal (B * entryJ L * (1 + flowTime L y)) ∧
      sq y ≤ ENNReal.ofReal (B * entryJ L * chiReal L y)) →
    (∀ y ∈ Icc e b, 1/2 * entryQJ L * chiReal L y ≤ xiSqReal L y ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L y z) ∧
      twoPointMoment L y 4 ≤ M * (entryQJ L * chiReal L y) ^ 2) →
    sq b ≤ ENNReal.ofReal (S * entryJ L * chiReal L b) := by
  obtain ⟨l,u,hl,hu,params⟩ := entry_parameters.2
  let m := min 1 l
  let k := min (1/200) (min c (c/u))
  let ρ := min (1/2) (1/(144*M))
  have hm : 0 < m := lt_min one_pos hl
  have hk : 0 < k := by unfold k; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let A := 2 + 2 * Real.exp 1 / k
  let C := max (A ^ 4 * (2 / m) ^ 4 * (6 ^ 6 * 729)) (A ^ 4 * (2 / m) ^ 4 * W)
  have hC : 0 < C := by unfold C A; positivity
  refine ⟨2*C, by positivity, fun B hB => ?_⟩
  filter_upwards [eventually_ge_atTop 1, small (k*ρ/(64*B)) (by positivity)]
    with L hL hs
  intro J Jhat sq hi hmass hj e b he heb hb ht helo hehi hhist hmom
  have hjp := entryJ_pos hL
  have hq := Auxiliary521.entryQJ_pos hL
  have hR := one_le_entryR hL
  have hχ := chiReal_pos (sub hb)
  let d := fun θ => min 1 (entryQJ L * torusFreqNorm θ ^ 2)
  have hd (θ) : 0 ≤ d θ := by unfold d; positivity
  let δ := 16 * B * entryJ L * entryR L ^ 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hk' : k ≤ 1/200 := min_le_left _ _
  have hkr : k*ρ ≤ 1 := by nlinarith
  have hp := Real.rpow_pos_of_pos hjp (1/100)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 64*B)] at hs
  have hsm : 4*δ*chiReal L e ≤ k*ρ := by
    calc
      _ ≤ 4 * (16 * B * (entryJ L ^ (1/100:ℝ)) ^ 2 * entryR L ^ 6) *
          (entryJ L ^ (1/100:ℝ))⁻¹ := by
        have := chiReal_pos (sub ((ENNReal.coe_le_coe.mpr heb).trans_lt hb))
        unfold δ
        gcongr
        · exact gap_sq hL
        · norm_num
      _ = _ * (64 * B) := by field_simp; ring
      _ ≤ _ := hs
  have hRχ := helo.trans (Auxiliary603.chiReal_mono (NNReal.coe_le_coe.mpr heb) (sub hb))
  have hδt : δ * flowTime L b ≤ 1 := by
    have h₁ : entryR L ^ 2 ≤ chiReal L e :=
      (pow_le_pow_right₀ hR (by decide : 2 ≤ 6)).trans helo
    exact (mul_le_mul_of_nonneg_left (ht.trans h₁) hδ.le).trans (by linarith)
  have hδ' : δ ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left ((one_le_pow₀ hR (n := 6)).trans helo) hδ.le
    linarith
  obtain ⟨hql, hqu, -⟩ := params L hL
  have env (θ) : 0 < phi L b θ ∧ phi L b θ ≤ A / (1 + chiReal L b * d θ) := by
    refine envelope hL he heb hb θ hk hk' (hd θ) (min_le_left _ _) hr hr' hδ.le hδt hsm ?_ ?_
    · intro y hy heq
      have hyc := (ENNReal.coe_le_coe.mpr hy.2).trans_lt hb
      obtain ⟨hξ,h4,h4'⟩ := hmom y hy
      have hd1 : d θ < 1 := by
        nlinarith [one_le_chiReal (sub hyc), hd θ]
      have hd2 : entryQJ L * torusFreqNorm θ ^ 2 ≤ 1 :=
        le_of_not_ge fun h => hd1.ne (min_eq_left h)
      rw [show d θ = _ from min_eq_right hd2] at heq
      refine taylor hL (he.trans_le hy.1) hyc ?_ θ heq hξ h4 h4'
      linarith only [(le_div_iff₀ (by positivity : 0 < 144*M)).mp
        (show ρ ≤ 1/(144*M) from min_le_right _ _)]
    · intro y hy
      have hyc := (ENNReal.coe_le_coe.mpr hy).trans_lt hb
      refine estimate hL hyc θ (mul_nonneg hk.le (hd θ)) hδ' ?_ ?_
      · change (Jhat θ).re ≤ _
        suffices k * d θ ≤ 1 - (Jhat θ).re by linarith
        rcases hj θ with h|h
        · refine le_trans ?_ h
          have hku := (le_div_iff₀ hu).mp (show k ≤ c/u from
            (min_le_right _ _).trans (min_le_right _ _))
          calc
            _ ≤ k * (u * (L : ℝ)^2 * torusFreqNorm θ ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ hk.le
              exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hqu (sq_nonneg _))
            _ ≤ _ := by rw [← mul_assoc, ← mul_assoc]; gcongr
        · exact (mul_le_of_le_one_right hk.le (min_le_left _ _)).trans
            (((min_le_right _ _).trans (min_le_left _ _)).trans h)
      · obtain ⟨hG,hg,hH,hK⟩ := hhist y hy
        have hyT := (Auxiliary603.flowTime_mono (NNReal.coe_le_coe.mpr hy) (sub hb)).trans ht
        have hBδ : B * entryJ L * (1+flowTime L y) ≤ δ/8 := by
          unfold δ
          have hh : 1+flowTime L y ≤ 2 * entryR L ^ 2 := by
            unfold entryS0 at hyT; nlinarith
          linarith only [mul_le_mul_of_nonneg_left hh (mul_pos hB hjp).le]
        have hH' := hH.trans (ENNReal.ofReal_le_ofReal hBδ)
        refine ⟨hG, (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ δ/8)).mp
          (hg.trans ((le_iSup _ 0).trans hH')), hH', hK.trans (ENNReal.ofReal_le_ofReal ?_)⟩
        apply mul_le_mul_of_nonneg_right _ (chiReal_pos (sub hyc)).le
        exact (le_mul_of_one_le_right (mul_pos hB hjp).le
          (le_add_of_nonneg_right (flowTime_nonneg (sub hyc)))).trans hBδ
  have hJ : Continuous Jhat := (Auxiliary269.fourier_facts _ (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L)).2.1
  have hdcont : Continuous d := by unfold d torusFreqNorm; fun_prop
  obtain ⟨hf, hbnd⟩ := Auxiliary1050.square_integral (A := A) (C := C) hL hχ hm (min_le_left _ _)
    (le_max_left _ _) (le_max_right _ _) hJ (Auxiliary616.norm_Jhat_le_one hL) hi hmass d hdcont hd
    (fun θ => by
      unfold d
      rcases min_choice (1:ℝ) (entryQJ L * torusFreqNorm θ ^ 2) with h|h <;> rw [h]
      · exact Or.inr (min_le_left _ _)
      · left
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hql) (sq_nonneg _))
  refine (Auxiliary1050.square_inversion hL hb Jhat (fun _ => rfl) d env hf).trans
    (ENNReal.ofReal_le_ofReal (hbnd.trans ?_))
  linarith only [mul_le_mul_of_nonneg_left hRχ (mul_pos hC hjp).le]

private theorem scalar {L : ℕ} (hL : 1 ≤ L) {a b F : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) {f α : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ f (Ici 0) x ∧ |α x| ≤ 1/2 ∧
      |timeDeriv L f x + (1 + α x) * f x| ≤ F) :
    |f b| ≤ Real.exp (-(1/4) * (flowTime L b - flowTime L a)) * |f a| + 2 * F := by
  let r x := timeDeriv L f x + (1 + α x) * f x
  have hs {x} (hx : x ∈ Icc a b) := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hbnd := Auxiliary603.barrier hab (e := f) (α := α) (r := r) (ρ := F)
    (T := fun x => flowG L x * chiReal L x) (t := flowTime L)
    (fun _ hx => Auxiliary616.hasDerivAt_flowTime (ha.trans_le hx.1) (hs hx))
    (fun _ hx => (speed hL (ha.le.trans hx.1) (hs hx)).le)
    (by
      intro x hx
      have hp := ha.trans_le hx.1
      have hg := (flowG_flowV_bounds hL (β := x.toNNReal) (hs hx)).1
      rw [Real.coe_toNNReal _ hp.le] at hg
      exact (Auxiliary603.hasDerivAt_of_timeDeriv hp (hs hx) hg (h x hx).1).congr_deriv
        (by unfold r; ring))
    (fun _ hx => (h _ hx).2.2) (fun _ hx => (h _ hx).2.1)
  have hF := (abs_nonneg _).trans (h a (left_mem_Icc.mpr hab)).2.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, add_sq, mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add,
    show ∀ t : ℝ, -(1/4)*t + -(1/4)*t = -t/2 by intro t; ring]
  refine hbnd.trans ?_
  rw [mul_comm (f a ^ 2)]
  have ht := mul_nonneg (mul_nonneg (Real.exp_pos (-(1/4) * (flowTime L b - flowTime L a))).le
    (abs_nonneg (f a))) hF
  linarith only [ht]

theorem pair {L : ℕ} (hL : 1 ≤ L) {a b F : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (h : ∀ x ∈ Icc a b,
      DifferentiableWithinAt ℝ (vRate L) (Ici 0) x ∧ DifferentiableWithinAt ℝ (uRate L) (Ici 0) x ∧
      |gRate L x| + |vRate L x| + |uRate L x| ≤ 1/10 ∧
      ∃ V S : ℝ, timeDeriv L (vRate L) x + (1 + gRate L x + vRate L x / 3) * vRate L x =
          V - 3 * gRate L x ∧
        timeDeriv L (uRate L) x + (1 + gRate L x + uRate L x) * uRate L x = S - 2 * gRate L x ∧
        |gRate L x| + |V| + |S| ≤ F) :
    |vRate L b| + |uRate L b| ≤ Real.exp (-(1/4) * (flowTime L b - flowTime L a)) *
      (|vRate L a| + |uRate L a|) + 12 * F := by
  have hv := scalar hL ha hab hb (f := vRate L) (α := fun x => gRate L x + vRate L x / 3)
    (F := 3*F) (by
      intro x hx
      obtain ⟨hd,-,hc,V,S,hv,-,hF⟩ := h x hx
      refine ⟨hd, (abs_add_le _ _).trans ?_, ?_⟩
      · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
        linarith only [hc, abs_nonneg (uRate L x), abs_nonneg (vRate L x)]
      · rw [← add_assoc, hv]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
        linarith only [hF, abs_nonneg S, abs_nonneg V])
  have hu := scalar hL ha hab hb (f := uRate L) (α := fun x => gRate L x + uRate L x)
    (F := 3*F) (by
      intro x hx
      obtain ⟨-,hd,hc,V,S,-,hu,hF⟩ := h x hx
      refine ⟨hd, (abs_add_le _ _).trans ?_, ?_⟩
      · linarith only [hc, abs_nonneg (vRate L x)]
      · rw [← add_assoc, hu]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith only [hF, abs_nonneg S, abs_nonneg V, abs_nonneg (gRate L x)])
  linarith only [hv, hu]

private theorem move_bound {L : ℕ} (hL : 1 ≤ L) {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (f : ℝ → ℝ) (q : ℝ)
    (h : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x ∧ 0 < f x ∧ |f x / q - 1| ≤ 1 ∧
      |timeDeriv L (fun z => Real.log (f z)) x| ≤ M) :
    |f b / q - 1| ≤ |f a / q - 1| + 2 * M * (flowTime L b - flowTime L a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let v x := flowG L x * chiReal L x
  have hs {x} (hx : x ∈ Icc a b) := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have ht (x) (hx : x ∈ Icc a b) : HasDerivAt (flowTime L) (v x) x :=
    Auxiliary616.hasDerivAt_flowTime (ha.trans_le hx.1) (hs hx)
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hab
    (fun y hy => (h y hy).1.continuousAt.continuousWithinAt)
    (fun y hy => (h y (Ioo_subset_Icc_self hy)).1.hasDerivAt)
    (flowTime L) v (fun y hy => (ht y hy).continuousAt.continuousWithinAt)
    (fun y hy => ht y (Ioo_subset_Icc_self hy))
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨hd,hp,hf,hm⟩ := h x hx'
  have hpos := ha.trans hx.1
  have hv : 0 < v x := speed hL hpos.le (hs hx')
  rw [timeDeriv_eq _ hpos.le (hs hx'), derivWithin_of_mem_nhds (Ici_mem_nhds hpos),
    (hd.hasDerivAt.log hp.ne').deriv] at hm
  have ht' := sub_nonneg.mpr (Auxiliary603.flowTime_mono hab.le hb)
  have eq : f b / q - 1 = (f a / q - 1) + (deriv f x / f x / v x) * (f x / q) *
      (flowTime L b - flowTime L a) := by
    rw [show deriv f x / f x / v x * (f x / q) * (flowTime L b - flowTime L a) =
      ((flowTime L b - flowTime L a) * deriv f x / v x) / q by
        rw [div_eq_mul_inv (f x) q, ← mul_assoc, div_right_comm, div_mul_cancel₀ _ hp.ne']
        ring, he, mul_div_cancel_right₀ _ hv.ne']
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg ht', mul_comm 2]
  have hf' : |f x / q| ≤ 2 := by rw [abs_le] at hf ⊢; constructor <;> linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul hm hf' (abs_nonneg _) ((abs_nonneg _).trans hm)) ht'

theorem improve {L : ℕ} (hL : 1 ≤ L) {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (h : ∀ x ∈ Icc a b, |flowG L x - 1| + |flowV L x - 1| + |flowS L x / entryQJ L - 1| ≤ 1 ∧
      |gRate L x| + |vRate L x| + |uRate L x| ≤ M) :
    let drift (x : ℝ) := (|gRate L x| + |vRate L x| + |uRate L x|) * (flowG L x * chiReal L x)
    IntervalIntegrable drift volume a b ∧
    (∫ x in a..b, drift x) ≤ M * (flowTime L b - flowTime L a) ∧
    |flowG L b - 1| + |flowV L b - 1| + |flowS L b / entryQJ L - 1| ≤
      |flowG L a - 1| + |flowV L a - 1| + |flowS L a / entryQJ L - 1| +
      6 * M * (flowTime L b - flowTime L a) := by
  intro drift
  have hs {x} (hx : x ∈ Icc a b) := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hg {x} (hx : x ∈ Icc a b) : 0 < flowG L x :=
    pos_of_mul_pos_left (speed hL (ha.le.trans hx.1) (hs hx)) (chiReal_pos (hs hx)).le
  have hc : ContinuousOn (fun x => flowG L x * chiReal L x) (Icc a b) := fun x hx =>
    ((Auxiliary645.differentiableAt_flowG (ha.trans_le hx.1) (hs hx)).continuousAt.mul
      (Auxiliary269.analyticOnNhd_chiReal L x ⟨ha.trans_le hx.1, hs hx⟩).continuousAt).continuousWithinAt
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have hi' : IntervalIntegrable drift volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine ContinuousOn.mul (f := fun x => |gRate L x| + |vRate L x| + |uRate L x|) ?_ hc
    intro x hx
    have hp := ha.trans_le hx.1
    have hG : 0 < flowG L x.toNNReal := by rw [Real.coe_toNNReal _ hp.le]; exact hg hx
    have hh := (Auxiliary513.flow_cont hL (Real.toNNReal_pos.mpr hp) (hs hx) hG).2.2
    apply ContinuousAt.continuousWithinAt
    refine (hh.comp (continuous_real_toNNReal.continuousAt (x := x))).congr ?_
    filter_upwards [lt_mem_nhds hp] with y hy using by simp [Real.coe_toNNReal _ hy.le]
  refine ⟨hi', (intervalIntegral.integral_mono_on hab hi' (hi.const_mul M)
    (fun _ hx => mul_le_mul_of_nonneg_right (h _ hx).2
      (speed hL (ha.le.trans hx.1) (hs hx)).le)).trans_eq ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => by rw [uIcc_of_le hab] at hx
                      exact Auxiliary616.hasDerivAt_flowTime (ha.trans_le hx.1) (hs hx)) hi]
  · have g := move_bound hL ha hab hb (flowG L) 1 (M := M) (by
      intro x hx
      refine ⟨Auxiliary645.differentiableAt_flowG (ha.trans_le hx.1) (hs hx), hg hx, ?_, ?_⟩
      · rw [div_one]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans (h x hx).1)
      · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans (h x hx).2))
    have v := move_bound hL ha hab hb (flowV L) 1 (M := M) (by
      intro x hx
      refine ⟨Auxiliary645.differentiableAt_flowV (ha.trans_le hx.1) (hs hx), flowV_pos (hs hx), ?_, ?_⟩
      · rw [div_one]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans (h x hx).1)
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans (h x hx).2))
    have s := move_bound hL ha hab hb (flowS L) (entryQJ L) (M := M) (by
      intro x hx
      exact ⟨Auxiliary645.differentiableAt_flowS (ha.trans_le hx.1) (hs hx),
        flowS_pos hL (ha.trans_le hx.1) (hs hx),
        (le_add_of_nonneg_left (by positivity)).trans (h x hx).1,
        (le_add_of_nonneg_left (by positivity)).trans (h x hx).2⟩)
    simp only [div_one] at g v
    linarith only [g,v,s]

theorem initial {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    ∃ I > (0:ℝ), ∀ᶠ L : ℕ in atTop,
      let p := entryJ L ^ (1/100 : ℝ)
      let e := (1 - p).toNNReal
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L e
      let τ2 := τ ⋆ᵣ₊ τ
      let majorant := (⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z) +
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L e
      1/2 ≤ (e : ℝ) ∧ entryR L ^ 6 ≤ chiReal L e ∧ chiReal L e ≤ p⁻¹ ∧
      (|vRate L e| ≤ V * majorant.toReal →
       |uRate L e| ≤ U * ((chiReal L e)⁻¹ + entryJ L * (1 + flowTime L e)) →
       |vRate L e| + |uRate L e| ≤ I * p) := by
  obtain ⟨W,hW,hw⟩ := entry_walk_initial_bounds
  have hw0 := zero_lt_one.trans_le hW
  refine ⟨V * (2*W) + U * (1 + W + 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Auxiliary1050.eventually_entry hw0,
    tendsto_log_rangeCount.eventually_gt_atTop (Real.log W), small 1 one_pos]
    with L hL he hlog hsm
  intro p e J τ τ2 majorant
  obtain ⟨hb,-,-,hlo,hhi,hχlo,hχhi,-,-,-,h3,h4,-⟩ := hw L hL e le_rfl
  have hc := chiReal_pos (sub hb)
  have hj := entryJ_pos hL
  have hp : 0 < p := Real.rpow_pos_of_pos hj _
  have hp' : p < 1 := Real.rpow_lt_one hj.le (Auxiliary521.entryJ_lt_one hL) (by norm_num)
  have hgap : 1 - (e:ℝ) = p := by unfold e; rw [Real.coe_toNNReal _ (sub_pos.mpr hp').le]; ring
  have hχ : chiReal L e ≤ p⁻¹ := by
    rw [hgap] at hlo
    exact (le_inv_comm₀ hc hp).mpr hlo
  refine ⟨by exact_mod_cast he.1, he.2.trans hχlo, hχ, fun hv hu => ?_⟩
  have hr := one_le_entryR hL
  have hjr : entryJ L * entryR L ^ 2 ≤ p := by
    calc
      _ ≤ p^2 * entryR L ^ 6 := mul_le_mul (gap_sq hL) (pow_le_pow_right₀ hr (by decide))
        (sq_nonneg _) (sq_nonneg _)
      _ = p * (p * entryR L ^ 6) := by ring
      _ ≤ _ := mul_le_of_le_one_right hp.le hsm
  have hjr' := (mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)) hj.le).trans hjr
  have hjp := (le_mul_of_one_le_right hj.le hr).trans hjr'
  obtain ⟨-,hlog',ht⟩ := Auxiliary513.entry_log hL (Auxiliary521.entryJ_lt_one hL) hw0 hlog
  have hm : majorant.toReal ≤ 2*W*p := by
    refine ENNReal.toReal_add_le.trans ?_
    rw [ENNReal.toReal_div, ← chiReal_coe]
    have hk := (div_le_iff₀ hc).mpr (ENNReal.toReal_le_of_le_ofReal
      (show 0 ≤ W * entryJ L * chiReal L e by positivity) h4)
    have hh := ENNReal.toReal_le_of_le_ofReal (show 0 ≤ W * entryJ L * entryR L by positivity)
      (h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlog' (mul_pos hw0 hj).le)))
    linarith only [hk, hh, mul_le_mul_of_nonneg_left hjp hw0.le, mul_le_mul_of_nonneg_left hjr' hw0.le]
  have hu' : (chiReal L e)⁻¹ + entryJ L * (1 + flowTime L e) ≤ (1 + W + 2) * p := by
    rw [hgap] at hhi
    have ht' : flowTime L e < entryR L ^ 2 := ht hχhi hc
    linarith only [hhi, hjp, mul_le_mul_of_nonneg_left hjp hw0.le, hjr,
      mul_le_mul_of_nonneg_left ht'.le hj.le]
  linarith only [hv, hu, mul_le_mul_of_nonneg_left hm hV.le, mul_le_mul_of_nonneg_left hu' hU.le]

theorem finish {I D P K ε tol : ℝ} (hI : 0 < I) (hD : 0 < D) (hP : 0 < P)
    (hK : 0 < K) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (ht : flowTime L b ≤ entryS0 L) :
    let p := entryJ L ^ (1/100 : ℝ)
    let R := entryR L
    let j := entryJ L
    let t := flowTime L
    let s x := |flowG L x - 1| + |flowV L x - 1| + |flowS L x / entryQJ L - 1|
    let r x := |gRate L x| + |vRate L x| + |uRate L x|
    let drift x := r x * (flowG L x * chiReal L x)
    p * R ^ 6 ≤ min tol (ε/16) / (I + 26*P) →
    s a < ε/2 → |vRate L a| + |uRate L a| ≤ I*p →
    (∀ x ∈ Icc a b, s x ≤ ε ∧ r x ≤ ε ∧
      DifferentiableWithinAt ℝ (vRate L) (Ici 0) x ∧ DifferentiableWithinAt ℝ (uRate L) (Ici 0) x ∧
      ∃ V S : ℝ, timeDeriv L (vRate L) x + (1 + gRate L x + vRate L x / 3) * vRate L x =
          V - 3 * gRate L x ∧
        timeDeriv L (uRate L) x + (1 + gRate L x + uRate L x) * uRate L x = S - 2 * gRate L x ∧
        |gRate L x| + |V| + |S| ≤ 2*P*j*R ∧
        (t a + K*R ≤ t x → |gRate L x| + |V| + |S| ≤ D*j)) →
    IntervalIntegrable drift volume a b ∧ (∫ x in a..b, drift x) ≤ tol ∧
    s b < ε ∧ r b < ε ∧
    |vRate L b| + |uRate L b| ≤ (I+13*D+1)*Real.exp (-(1/4)*(t b-t a))*p + 24*P*j*R ∧
    (t a + (K+4)*R ≤ t b → r b ≤ (I+13*D+1)*j) := by
  intro p R j t s r drift hsm hsa hinit h
  have hj : 0 < j := entryJ_pos hL
  have hp : 0 < p := Real.rpow_pos_of_pos hj _
  have hjp : j ≤ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hj
      (Auxiliary521.entryJ_lt_one hL).le (by norm_num : (1/100:ℝ) ≤ 1)
  have hR : 1 ≤ R := one_le_entryR hL
  have hr : 0 < R := one_pos.trans_le hR
  have hta : 0 ≤ t a := flowTime_nonneg ((ENNReal.ofReal_le_ofReal hab).trans_lt hb)
  let M := (I + 26*P)*p*R
  have hM : 0 < M := by unfold M; positivity
  have hlim : M * R^2 ≤ min tol (ε/16) := by
    rw [le_div_iff₀ (by positivity : 0 < I+26*P)] at hsm
    calc
      _ = p*R^3*(I+26*P) := by unfold M; ring
      _ ≤ p*R^6*(I+26*P) := by gcongr; norm_num
      _ ≤ _ := hsm
  have hMe := ((le_mul_of_one_le_right hM.le (one_le_pow₀ hR (n:=2))).trans hlim).trans
    (min_le_right _ _)
  have decay (x) (hx : x ∈ Icc a b) :
      |vRate L x| + |uRate L x| ≤ Real.exp (-(1/4)*(t x-t a)) * (I*p) + 24*P*j*R := by
    refine (pair hL ha hx.1 ((ENNReal.ofReal_le_ofReal hx.2).trans_lt hb) (F := 2*P*j*R) ?_).trans ?_
    · intro y hy
      obtain ⟨-,hy',v,u,V,S,hv,hu,hf,-⟩ := h y ⟨hy.1,hy.2.trans hx.2⟩
      exact ⟨v,u,hy'.trans hε',V,S,hv,hu,hf⟩
    · exact add_le_add (mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le) (by linarith)
  have bound (x) (hx : x ∈ Icc a b) : r x ≤ M := by
    obtain ⟨-,-,-,-,V,S,-,-,hf,-⟩ := h x hx
    have hex : Real.exp (-(1/4)*(t x-t a)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr
        (Auxiliary603.flowTime_mono hx.1 ((ENNReal.ofReal_le_ofReal hx.2).trans_lt hb))))
    unfold r M
    linarith only [abs_nonneg V, abs_nonneg S, hf, decay x hx,
      mul_le_of_le_one_left (mul_pos hI hp).le hex, le_mul_of_one_le_right (mul_pos hI hp).le hR,
      mul_le_mul_of_nonneg_right hjp (mul_pos hP hr).le]
  obtain ⟨hi,hint,hmove⟩ := improve hL ha hab hb (M := M)
    (fun x hx => ⟨(h x hx).1.trans (by linarith), bound x hx⟩)
  have hshort : M * (t b - t a) ≤ min tol (ε/16) :=
    (mul_le_mul_of_nonneg_left ((sub_le_self _ hta).trans ht) hM.le).trans hlim
  have hend := right_mem_Icc.mpr hab
  refine ⟨hi, hint.trans (hshort.trans (min_le_left _ _)), ?_,
    (bound b hend).trans_lt (by linarith), (decay b hend).trans ?_, ?_⟩
  · change s b ≤ s a + 6*M*(t b - t a) at hmove
    linarith only [hsa,hε,hmove,hshort.trans (min_le_right _ _)]
  · rw [← mul_assoc, mul_comm (Real.exp _) I]
    gcongr
    linarith
  intro hlate
  have htk : t a + K*R ≤ t b := by linarith
  obtain ⟨x,hx,he⟩ := (show t a + K*R ∈ t '' {z | 0 ≤ z ∧ ENNReal.ofReal z < criticalIntensity L}
    from by rw [show t = flowTime L from rfl, (chi_bijection hL).2.2]; exact add_nonneg hta (by positivity))
  have hmono := Real.strictMonoOn_log.comp (chi_bijection hL).1 (fun _ h => chiReal_pos h.2)
  have hax : a ≤ x := (hmono.le_iff_le ⟨ha.le,(ENNReal.ofReal_le_ofReal hab).trans_lt hb⟩ hx).mp
    (show t a ≤ t x by rw [he]; exact le_add_of_nonneg_right (by positivity))
  have hxb : x ≤ b := (hmono.le_iff_le hx ⟨ha.le.trans hab,hb⟩).mp (show t x ≤ t b by rwa [he])
  have hdec := pair hL (ha.trans_le hax) hxb hb (F := D*j) (by
    intro y hy
    obtain ⟨-,hy',v,u,V,S,hv,hu,-,hf⟩ := h y ⟨hax.trans hy.1,hy.2⟩
    exact ⟨v,u,hy'.trans hε',V,S,hv,hu,hf (he.ge.trans
      (Auxiliary603.flowTime_mono hy.1 ((ENNReal.ofReal_le_ofReal hy.2).trans_lt hb)))⟩)
  have hex : Real.exp (-(1/4)*(t b-t x)) ≤ j := by
    rw [← Real.le_log_iff_exp_le hj, he]
    have hRlog : R = 1 - Real.log j := by unfold R entryR j; rw [Real.log_inv]; ring
    linarith only [hRlog, hlate]
  have hx' : |vRate L x| + |uRate L x| ≤ 1 := by
    have := (h x ⟨hax,hxb⟩).2.1
    unfold r at this
    linarith only [this,hε',abs_nonneg (gRate L x)]
  obtain ⟨-,-,-,-,V,S,-,-,-,hf⟩ := h b hend
  unfold r
  change |vRate L b| + |uRate L b| ≤ Real.exp (-(1/4)*(t b-t x))*_ + _ at hdec
  linarith only [hdec, (mul_le_of_le_one_right (Real.exp_pos _).le hx').trans hex,
    hf htk, abs_nonneg V, abs_nonneg S, (mul_pos hI hj).le]

end Auxiliary1332
end Z6
