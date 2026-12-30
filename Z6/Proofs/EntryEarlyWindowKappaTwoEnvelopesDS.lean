module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EntryEarlyAnalyticEstimatesAux
import all Z6.Proofs.EntryEarlyAnalyticEstimates
import Z6.Evolution.StoppedCrudeVolumeMomentInductionAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Assembly.EntryDeletionSpectrumBounds
import Z6.Proofs.EntryWalkHeatKernel
import Z6.Proofs.EntryWalkPathDomination
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryStoppedVolumeAndSpatialMoments
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Proofs.EntryInitialSpatialScale
import all Z6.Proofs.AugmentedProvisionalBoundsAtAllSubcriticalTimes
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Assembly.FlowGFlowVBounds

/-!
# Early-window κ = 2 threshold and Fourier envelopes

Route. This gives the contraction `|r_k| ≤ τ` outside a fixed scaled ball on the whole logarithmic
history (hence the κ = 2 threshold, whose `φ ≥ a j²` premise is then not needed) and the φ
envelope. The q-hat envelope is the input entry:analytic#early-q-envelope, applied with `ς' = min
ς (1/10)`; on `|k|ξ ≤ wide·j^(-9/40)` its floor `j^(1-ς')` is absorbed into `(1+|k|ξ)^(-4+ς)`.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary2573

/-- On `w ≤ wide · j^(-9/40)` the floor `j^(1-ς')`, `ς' ≤ 1/10`, is below `(1+wide)⁴ (1+w)^(-4+ς)`. -/
private theorem floor_le {j w wide ς ς' : ℝ} (hj0 : 0 < j) (hj1 : j ≤ 1) (hw : 0 ≤ w)
    (hwide : 0 ≤ wide) (hς : 0 ≤ ς) (hς' : ς' ≤ 1 / 10)
    (hl : w ≤ wide * j ^ (-(9 / 40) : ℝ)) :
    j ^ (1 - ς') ≤ (1 + wide) ^ 4 * (1 + w) ^ (-4 + ς) := by
  set u := j ^ (-(9 / 40) : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj0 hj1 (by norm_num)
  have hx1 : 1 ≤ 1 + w := le_add_of_nonneg_right hw
  have hx : 1 + w ≤ (1 + wide) * u := by nlinarith
  have hu4 : u ^ 4 * j ^ (9 / 10 : ℝ) = 1 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le, ← Real.rpow_add hj0]
    norm_num
  have hupos : 0 < u := zero_lt_one.trans_le hu1
  have h1 : j ^ (1 - ς') ≤ j ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hj0 hj1 (by linarith)
  have h2 : (1 + w) ^ (-4 : ℝ) ≤ (1 + w) ^ (-4 + ς) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h3 : (1 + w) ^ (-4 : ℝ) = ((1 + w) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  have h4 : (1 + w) ^ 4 ≤ ((1 + wide) * u) ^ 4 := pow_le_pow_left₀ (by positivity) hx 4
  have hj910 : j ^ (9 / 10 : ℝ) = (u ^ 4)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hu4)
  calc j ^ (1 - ς') ≤ j ^ (9 / 10 : ℝ) := h1
    _ = (1 + wide) ^ 4 * (((1 + wide) * u) ^ 4)⁻¹ := by
      rw [hj910, mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (1 + wide) ^ 4 * ((1 + w) ^ 4)⁻¹ := by
      gcongr
    _ = (1 + wide) ^ 4 * (1 + w) ^ (-4 : ℝ) := by rw [h3]
    _ ≤ (1 + wide) ^ 4 * (1 + w) ^ (-4 + ς) := by gcongr

private theorem envelope_core {Cb c Cs Cco ς τ wide : ℝ} (hc : 0 < c) (hCs : 0 < Cs) (hς : 0 < ς)
    (hτ : 0 < τ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, 1 ≤ L → EntryEarlyG Cb L → EntryWeakThreeHalves Cb Cco L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β ≤ entryS0 L →
      Cb * entryR L ≤ flowTime L β → 1/2 ≤ (β : ℝ) → (β : ℝ) ≤ 3/2 →
      c ≤ flowV L β → entryJ L ^ (-(2:ℝ)) ≤ chiReal L β →
      0 < flowLambda L β → flowLambda L β ≤ Cs * entryJ L →
      ∀ θ : UnitAddTorus (Fin 6),
        let j := entryJ L; let w := torusFreqNorm θ * corrLength L β
        (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1/j) ≤ flowTime L b →
          R ≤ torusFreqNorm θ * corrLength L b → ‖markRayleigh L b θ‖ ≤ τ) ∧
        phi L β θ ≤ C * ((1 + min w (j^(-(1/4):ℝ)))^(-2+ς) + j^2) ∧
        (w ≤ wide * j^(-(9/40):ℝ) → phi L β θ ≤ C*(1+w)^(-2+ς)) := by
  obtain ⟨_, Q, _, hQ, qBound⟩ := entry_parameters.2
  obtain ⟨_, k, Rk, _, hk, _, heat⟩ := entry_walk_heat_kernel
  obtain ⟨Cv, hCv, spectra⟩ := entry_deletion_spectrum_bounds
  let s := min 1 (continuumC4 * c^2 / (Cs*Q)); have hs : 0 < s := lt_min one_pos (by unfold continuumC4; positivity)
  obtain ⟨Cφ,g,hCφ,hg,_,phiBound⟩ := Auxiliary598.early_coarse_phi (D := 256/s^2) (M := 200000*16^2) (by positivity) (by norm_num)
  let e := min τ (1/14); have he : 0 < e := lt_min hτ (by norm_num)
  let Uφ := 2 * Cφ * (1 + max (2*Q/k) k⁻¹); let R := 1 + 2*Uφ/e; have hUφ : 0 < Uφ := by unfold Uφ; positivity
  have hR₀ : 0 < R := by unfold R; positivity
  let Cm := (3 + 6 * Auxiliary536.weakConstant Cco) * Real.sqrt (max 1 Cs)
  have small (K p u : ℝ) (n : ℕ) (hp : 0 < p) (hu : 0 < u) : ∀ᶠ L in atTop, K * (entryJ L ^ p * entryR L ^ n) ≤ u := by
    have hlim : Tendsto (fun L : ℕ => K * (entryJ L ^ p * entryR L ^ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Auxiliary598.power_log_decay hp n).const_mul K
    exact hlim.eventually (ge_mem_nhds hu)
  have hsmall := (small Cm (1/8) 1 2 (by norm_num) one_pos).and ((small 15 (3/4) (min (1/10) (s/16)) 0 (by norm_num) (lt_min (by norm_num) (by positivity))).and
    ((small 120 (3/4) (min (g/4) (e/2)) 0 (by norm_num) (lt_min (by positivity) (by positivity))).and
    ((small 120 (3/4) (Real.log (4/3)) 2 (by norm_num) (Real.log_pos (by norm_num))).and
    ((small R (1/4) 1 0 (by norm_num) one_pos).and ((small 11 (1/2) 1 0 (by norm_num) one_pos).and
    (small wide (1/40) 1 0 (by norm_num) one_pos))))))
  obtain ⟨La, hsmall⟩ := eventually_atTop.1 hsmall
  refine ⟨Uφ, R, hUφ, hR₀, La, ?_⟩
  intro L hla hL₁ hG0 hWeak β hβ hhi hmargin hbhalf hβhi hβV hgrow hlampos hlam θ j w
  obtain ⟨hMass,hδ,hE,hexp,hcap,hgap,hwide⟩ := hsmall L hla
  simp only [pow_zero, mul_one] at hδ hE hcap hgap hwide; have hv₀ : 1/16 ≤ flowV L β := by
    have hgb := hG0 β hβ hmargin hhi; have h := (le_div_iff₀ ((by linarith only [hgb]) : 0 < flowG L β)).mp (beta_le_flowB hL₁ hβ)
    have hsqrt := Real.sq_sqrt (hc.le.trans hβV)
    have hh : 1/4 ≤ Real.sqrt (flowV L β) := (by norm_num : (1:ℝ)/4 = (1/2)*(1/2)) ▸ (mul_le_mul hbhalf hgb (by norm_num) β.coe_nonneg).trans h
    nlinarith only [hsqrt, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hh 2]
  have hj₀ : 0 < j := entryJ_pos hL₁; have hj : 0 ≤ j := hj₀.le; have hj₁ : j ≤ 1 := (Auxiliary521.entryJ_lt_one hL₁).le; let H := Real.log (1/j); let t := flowTime L β
  have hH : 0 ≤ H := Real.log_nonneg ((one_le_div hj₀).2 hj₁); let d := Real.sqrt (max 1 Cs) * j ^ (1/2:ℝ)
  have hdj : j ≤ j ^ (1/2:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_ge hj₀ hj₁ (by norm_num : (1/2:ℝ) ≤ 1)
  have hdlam : flowLambda L β ≤ d^2 := by
    refine hlam.trans ?_
    dsimp only [d]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hj, show (1/2:ℝ)*↑(2:ℕ) = 1 by norm_num, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hj
  have hmass := Auxiliary758.entry_mass hL₁ hβ (by linarith [hbhalf]) hhi hv₀
    (hdj.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (le_max_left _ _)))) hdlam
    (hWeak β hβ hmargin hhi)
  have hmass' : (∑' z, Auxiliary536.smoothed L β z ^ (3/2:ℝ)) ≤ ENNReal.ofReal (Real.sqrt (j^(3/4:ℝ))) := by
    refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show Real.sqrt (j^(3/4:ℝ)) = j^(3/8:ℝ) by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hj]; norm_num,
      show (3 + 6 * Auxiliary536.weakConstant Cco) * (d * entryR L ^ 2) = (Cm * (j^(1/8:ℝ)*entryR L^2)) * j^(3/8:ℝ) by
        unfold d Cm; rw [show (1/2:ℝ)=1/8+3/8 by norm_num, Real.rpow_add hj₀]; ring]
    exact mul_le_of_le_one_left (by positivity) hMass
  have hdel := Auxiliary598.deletion_history hL₁ hβ (by linarith [hbhalf]) (x := j ^ (3/4:ℝ))
    (by simpa using Real.rpow_le_rpow_of_exponent_ge hj₀ hj₁ (by norm_num : (3/4:ℝ) ≤ 1)) hmass'
  have htExp : Real.exp (120*j^(3/4:ℝ)*entryS0 L) ≤ 4/3 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<4/3), Real.exp_le_exp, entryS0]; simpa only [mul_assoc] using hexp
  have hS : s ≤ flowS L β / entryQJ L := by
    have hS0 := flowS_pos hL₁ (by linarith only [hbhalf]) (by simpa using hβ)
    have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
    have hscale : continuumC4 * flowV L β ^ 2 ≤ (Cs*j)*flowS L β ^ 3 := by
      apply (div_le_iff₀ (pow_pos hS0 3)).mp
      simpa only [flowLambda, mul_div_assoc] using hlam
    have hq := Auxiliary519.qpos hL₁; rw [← pow_le_pow_iff_left₀ hs.le (by positivity) (by norm_num : 3 ≠ 0), div_pow, le_div_iff₀ (pow_pos hq 3)]
    have hs3 : s^3 ≤ continuumC4*c^2/(Cs*Q) := (pow_le_of_le_one hs.le (min_le_left _ _) (by norm_num)).trans (min_le_right _ _)
    have h1 := (le_div_iff₀ (mul_pos hCs hQ)).mp hs3; have h2 := mul_le_mul_of_nonneg_left (qBound L hL₁).2.2.2 (by positivity : 0 ≤ Cs*s^3)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hβV 2) hc4.le
    apply le_of_mul_le_mul_left _ (hlampos.trans_le hlam)
    nlinarith only [h2, h1, h3, hscale]
  have hTime : 4*(15*j^(3/4:ℝ))*flowTime L β ≤ 120*j^(3/4:ℝ)*entryS0 L := by
    have hS0 : 0 ≤ entryS0 L := sq_nonneg _; have h60 : 0 ≤ 60*j^(3/4:ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hhi h60, mul_nonneg h60 hS0]
  have hspatial := early_spatial_history hL₁ hβ hβhi (δ := 15*j^(3/4:ℝ)) (by positivity)
    hδ hs (min_le_left _ _) hS ((Real.exp_le_exp.mpr hTime).trans htExp) (fun b hb => (hdel b hb).1)
  let E := 120*j^(3/4:ℝ); let U := j^(-(1/4):ℝ); have hsub (b : ℝ≥0) (hb : b ≤ β) := (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have hG' (b : ℝ≥0) (hb : b ≤ β) : 9/10 ≤ flowG L b := by linarith [(hdel b hb).1, (le_min_iff.mp hδ).1]
  have hRay (b : ℝ≥0) (hb : b ≤ β) (θ : UnitAddTorus (Fin 6)) : ‖markRayleigh L b θ‖ ≤ phi L b θ + E := by
    have h := (spectra L hL₁ b (hsub b hb)).2.2.2.2 θ; have hg' : 0 < flowG L b := by linarith [hG' b hb]
    let v := (∑' z, (interaction L z : ℂ) * mFourier z θ) * ((phi L b θ / flowG L b : ℝ) : ℂ)
    have herr : ‖markRayleigh L b θ - v‖ ≤ Auxiliary536.earlyDeletionError L b / flowG L b := h.2.2.2.2.1
    have hn := (norm_add_le (markRayleigh L b θ - v) v).trans (add_le_add herr le_rfl); rw [sub_add_cancel] at hn; dsimp only [v] at hn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg h.1.le hg'.le)] at hn
    refine hn.trans ((add_le_add (div_le_div_of_nonneg_right (hdel b hb).2 hg'.le)
      (mul_le_of_le_one_left (div_nonneg h.1.le hg'.le) (Auxiliary616.norm_Jhat_le_one hL₁ θ))).trans ?_)
    rw [← add_div, div_le_iff₀ hg']; have hhalf : 1/2 ≤ flowG L b := by linarith only [hG' b hb]
    nlinarith only [(hdel b hb).1, mul_le_of_le_one_left (sub_nonneg.mpr (flowG_flowV_bounds hL₁ (hsub b hb)).2.1)
      (phi_bounds hL₁ (hsub b hb) θ).2.1, mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ E)]
  have hχ (b : ℝ≥0) (hb : b ≤ β) (htime : t-H ≤ flowTime L b) : j⁻¹ ≤ chiReal L b := by
    have ht := Real.exp_le_exp.mpr htime; change Real.exp (flowTime L β - Real.log (1/j)) ≤ Real.exp (flowTime L b) at ht
    rw [Real.exp_sub, exp_flowTime (β := (β:ℝ)) (by simpa using hβ), exp_flowTime (β := (b:ℝ)) (by simpa using hsub b hb),
      Real.exp_log (by positivity : 0 < 1/j), one_div, div_inv_eq_mul] at ht
    refine le_trans ?_ ht
    calc j⁻¹ = j ^ (-(2:ℝ)) * j := by rw [Real.rpow_neg hj, Real.rpow_two]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right hgrow hj
  have hint (b : ℝ≥0) (hb : b ≤ β) (htime : t-H ≤ flowTime L b) : (9/10:ℝ) ≤ b := by
    by_contra! h
    have hb₁ : (b:ℝ) < 1 := by linarith only [h]
    have hden : 0 < 1-(b:ℝ) := sub_pos.mpr hb₁
    have hχ' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (entry_walk_path_domination L b (by exact_mod_cast hb₁)).2.1
    rw [← chiReal_coe, ENNReal.toReal_ofReal (inv_nonneg.mpr hden.le)] at hχ'
    have hj10 : 11 ≤ j⁻¹ := (le_inv_comm₀ (by norm_num) hj₀).2 (by
      rw [← one_div, le_div_iff₀ (by norm_num : (0:ℝ)<11)]
      linarith only [hgap, mul_le_mul_of_nonneg_left hdj (by norm_num : (0:ℝ)≤11)])
    have hu : (1-(b:ℝ))⁻¹ < 11 := by rw [← one_div, div_lt_iff₀ hden]; linarith only [h]
    exact (not_lt_of_ge (hj10.trans (hχ b hb htime))) (hχ'.trans_lt hu)
  have hcapφ (b : ℝ≥0) (hb : b ≤ β) (htime : t-H ≤ flowTime L b) : phi L b θ * (1 + min (torusFreqNorm θ * corrLength L b) U)^2 ≤ Uφ := by
    let D := 1-(∑' z, (interaction L z : ℂ) * mFourier z θ).re; let w' := torusFreqNorm θ * corrLength L b
    have hχb := chiReal_pos (L := L) (β := (b:ℝ)) (by simpa using hsub b hb)
    have hp := phiBound L hL₁ b (hsub b hb) (by exact_mod_cast show (1/2:ℝ) ≤ b by linarith [hint b hb htime]) E
      (by positivity) ((le_min_iff.mp hE).1) ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((Auxiliary269.time_mono hb (susceptibility_lt_top hβ).ne).trans hhi) (by positivity : 0 ≤ E))).trans htExp |>.trans (by norm_num))
      (fun a ha => by obtain ⟨hs',h4,hm⟩ := hspatial.2 a (ha.2.trans hb) ha.1
                      exact ⟨hs',h4,hm,fun θ => (Complex.re_le_norm _).trans (hRay a (ha.2.trans hb) θ)⟩) θ
    have hD : 0 ≤ D := sub_nonneg.mpr (Auxiliary616.re_Jhat_le_one hL₁ θ); have hw' : 0 ≤ w' := by dsimp only [w', torusFreqNorm, corrLength]; positivity
    obtain ⟨hn,hf⟩ := (heat L hL₁).2.2.2
    have hgeo : (min w' U)^2 ≤ max (2*Q/k) k⁻¹ * (chiReal L b * D) := by
      by_cases ht : torusFreqNorm θ ≤ Rk/L
      · refine (pow_le_pow_left₀ (le_min hw' (by positivity)) (min_le_left _ _) 2).trans ?_
        have hSx := (div_le_iff₀ (Auxiliary519.qpos hL₁)).mp (hspatial.1 b hb); have hξ : xiSqReal L b ≤ 2*Q*(L:ℝ)^2*chiReal L b := by
          refine (div_le_iff₀ hχb).mp (hSx.trans ?_)
          exact mul_le_mul_of_nonneg_left (qBound L hL₁).2.1 (by norm_num) |>.trans_eq (by ring)
        have hd := (hn θ ht).1; dsimp only [w', corrLength]; have hξ0 : 0 ≤ xiSqReal L b := div_nonneg ENNReal.toReal_nonneg hχb.le; rw [mul_pow, Real.sq_sqrt hξ0]
        refine (mul_le_mul_of_nonneg_left hξ (sq_nonneg _)).trans ?_
        have ht' : torusFreqNorm θ ^ 2 * (2*Q*(L:ℝ)^2*chiReal L b) ≤ (2*Q/k)*(chiReal L b*D) := by
          apply le_of_mul_le_mul_left _ hk
          rw [show k * (2*Q/k*(chiReal L b*D)) = 2*Q*(chiReal L b*D) by field_simp]
          nlinarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2*Q*chiReal L b)]
        exact ht'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hd := hf θ (le_of_not_ge ht)
        have hUχ : U^2 ≤ chiReal L b := by
          rw [show U = j ^ (-(1/4):ℝ) from rfl, ← Real.rpow_mul_natCast hj]; have h := hχ b hb htime; rw [← Real.rpow_neg_one] at h
          exact (Real.rpow_le_rpow_of_exponent_ge hj₀ hj₁ (by norm_num)).trans h
        have hu := (pow_le_pow_left₀ (le_min hw' (by positivity)) (min_le_right _ _) 2).trans hUχ
        exact hu.trans ((le_mul_of_one_le_right hχb.le ((one_le_div hk).2 hd)).trans (by
          rw [show chiReal L b * (D/k) = k⁻¹ * (chiReal L b*D) by ring]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hmult := (le_div_iff₀ (by linarith only [mul_nonneg hχb.le hD] : 0 < 1+chiReal L b*D)).mp hp
    have hφ0 : 0 ≤ phi L b θ := (phi_bounds hL₁ (hsub b hb) θ).1; unfold Uφ; have h := mul_le_mul_of_nonneg_left hgeo hφ0
    nlinarith only [h, mul_le_mul_of_nonneg_left hmult (by positivity : 0 ≤ 2*(1+max (2*Q/k) k⁻¹)),
      mul_nonneg hφ0 (sq_nonneg (min w' U-1)), mul_nonneg (by positivity : 0 ≤ max (2*Q/k) k⁻¹) hφ0,
      mul_nonneg hφ0 (mul_nonneg hχb.le hD)]
  have hU : R ≤ U := by dsimp only [U]; rw [Real.rpow_neg hj, ← one_div, le_div_iff₀ (by positivity)]; exact hcap
  have hcontract (b : ℝ≥0) (hb : b ≤ β) (htime : t-H ≤ flowTime L b) (hr : R ≤ torusFreqNorm θ * corrLength L b) : ‖markRayleigh L b θ‖ ≤ e := by
    let u := min (torusFreqNorm θ * corrLength L b) U; have hu := le_min hr hU; have hu0 : 0 ≤ u := hR₀.le.trans hu; have hφ := hcapφ b hb htime
    have haux : Uφ ≤ (e/2)*(1+u)^2 := by
      have hh := (div_le_iff₀ he).mp (by unfold R at hu; linarith only [hu] : 2*Uφ/e ≤ u)
      nlinarith only [hh, he.le, mul_nonneg he.le (sq_nonneg u), mul_nonneg he.le hu0]
    have hφ' := le_of_mul_le_mul_right (hφ.trans haux) (by positivity : 0 < (1+u)^2)
    exact (hRay b hb θ).trans (by linarith only [hφ', (le_min_iff.mp hE).2])
  have htH : t-H ≤ t := sub_le_self _ hH
  have hn : 0 ≤ w := by dsimp only [w, torusFreqNorm, corrLength]; positivity
  have hY : 1 ≤ 1 + min w U := le_add_of_nonneg_right (le_min hn (by positivity))
  have hp : phi L β θ ≤ Uφ * (1 + min w U) ^ (-2+ς) := by
    refine ((le_div_iff₀ (by positivity : 0 < (1 + min w U)^2)).2 (hcapφ β le_rfl htH)).trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg (by positivity)]
    gcongr; linarith
  have hU' (hl : w ≤ wide*j^(-(9/40):ℝ)) : w ≤ U := hl.trans (by
    change _ ≤ j ^ (-(1/4):ℝ); rw [show -(1/4:ℝ)= -(1/40) + -(9/40) by norm_num, Real.rpow_add hj₀]
    exact mul_le_mul_of_nonneg_right (by rw [Real.rpow_neg hj, ← one_div, le_div_iff₀ (by positivity)]; exact hwide) (by positivity))
  refine ⟨fun b hb htime hr => (hcontract b hb htime hr).trans (min_le_left _ _),
    hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg j)) hUφ.le),
    fun hl => by simpa only [min_eq_left (hU' hl)] using hp⟩

end Auxiliary2573

set_option linter.unusedVariables false in
/-- Conditional form of `entry_early_window_kappa_two_envelopes`. -/
theorem entry_early_window_kappa_two_envelopes_of_inputs
    (h_entry_early_window_common_boundary_hundredth_moment : ∀ (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)))
    (h_entry_early_window_q_envelope : ∀ (ς Klook : ℝ) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      ∀ θ : UnitAddTorus (Fin 6),
        (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)))
    (h_entry_early_alternating_operator :
    ∃ Cb Cabs : ℝ, 0 < Cb ∧ 0 < Cabs ∧
    (∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let G := flowG L β
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let raw (θ : UnitAddTorus (Fin 6)) :=
        F22.clusterOperatorNorm L β θ (fun f => B f -
          (Jhat θ ^ 2 * ((phi L β θ ^ 2 / G ^ 2 : ℝ) : ℂ)) • markProjection L β θ f)
      0 < G ∧ 0 ≤ 1 - G + entryJ L ^ 2 ∧
      boundaryMass L β ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2) ∧
      ∀ θ, raw θ ≤ ENNReal.ofReal (Cabs * Real.sqrt (1 - G + entryJ L ^ 2))) ∧
    ∀ Klook ≥ (0 : ℝ), ∃ C > (Cb : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      C * entryR L ≤ entryS0 L / 32 ∧ EntryOperatorProfiles Cb Cabs Klook C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        C * entryR L ≤ flowTime L β → flowTime L β < entryS0 L / 32 →
        let j := entryJ L
        let Ω := j ^ (-(1 / 128 : ℝ))
        let ξ := corrLength L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
          ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        Cb * entryR L ≤ flowTime L β - Klook * Real.log (1 / j) ∧
        boundaryMass L β ≤ ENNReal.ofReal (Cabs * j ^ 2) ∧
        (∀ θ, let R := max 1 (torusFreqNorm θ * ξ)
          R ≤ 4 * Ω →
          let ψ := F22.psiAtFrequency L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
          ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ ∧
          |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
          |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) ∧
        (∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
          F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
        (∀ θ, Ω < torusFreqNorm θ * ξ →
          F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
        (∀ θ, F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs ∧
        (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs)
    (h_entry_coarse_early_regime_v2 :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
    (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
        (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q))))
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
    timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
    timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
    |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (ς τ wide Klook : ℝ)
    (hς : 0 < ς) (hτ : 0 < τ) (hwide : 0 < wide) (hKlook : 0 ≤ Klook) :
    ∃ C radius a : ℝ, 0 < C ∧ 0 < radius ∧ 0 < a ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      ∀ θ : UnitAddTorus (Fin 6),
        (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / j) / 2 ≤ flowTime L b →
          radius ≤ torusFreqNorm θ * corrLength L b → a * j ^ 2 ≤ phi L b θ →
          ‖markRayleigh L b θ‖ ≤ τ) ∧
        (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) ∧
        phi L β θ ≤ C * ((1 + min (w θ) (j ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + j ^ 2) ∧
        (w θ ≤ wide * j ^ (-(9 / 40) : ℝ) →
          (markedKernelHat L β θ).re ≤ C * (1 + w θ) ^ (-4 + ς) ∧
          phi L β θ ≤ C * (1 + w θ) ^ (-2 + ς)) := by
  obtain ⟨Cb, Cc, c, hCb, hCc, hc, L₀c, hL₀c, hmain, heps, -, -, -⟩ := h_entry_coarse_early_regime_v2
  obtain ⟨Lε, hLε, hε⟩ := heps (1 / 4) (by norm_num)
  set ς' := min ς (1 / 10) with hς'def
  have hς'pos : 0 < ς' := lt_min hς (by norm_num)
  have hς'le : ς' ≤ ς := min_le_left _ _
  have hς'10 : ς' ≤ 1 / 10 := min_le_right _ _
  obtain ⟨Cq, hCq, Lq, hLq, hq⟩ := h_entry_early_window_q_envelope ς' Klook hς'pos hKlook
  obtain ⟨Cf, Rf, hCf, hRf, Lf, core⟩ := Auxiliary2573.envelope_core (Cb := Cb) (c := 3 / 4) (Cs := Cc)
    (Cco := Cc) (wide := wide) (by norm_num) hCc hς hτ
  -- For large `L`, `R = 1 + log(1/j)` is large.
  have hRlarge : ∀ᶠ L : ℕ in atTop, 32 * (Cb + Klook + 2) ≤ entryR L := by
    have hlim : Tendsto (fun L : ℕ => entryJ L ^ (1 : ℝ) * entryR L ^ (0 : ℕ)) atTop (𝓝 0) :=
      Auxiliary598.power_log_decay one_pos 0
    filter_upwards [hlim.eventually (ge_mem_nhds (Real.exp_pos (-(32 * (Cb + Klook + 2))))), eventually_ge_atTop 1]
      with L hL hL1
    simp only [Real.rpow_one, pow_zero, mul_one] at hL
    have hj0 := entryJ_pos hL1
    have hlog := Real.log_le_log hj0 hL
    rw [Real.log_exp] at hlog
    rw [entryR, Real.log_inv]
    linarith
  obtain ⟨Lr, hLr⟩ := eventually_atTop.1 hRlarge
  let C := max Cf (Cq * (1 + (1 + wide) ^ 4))
  have hCf' : Cf ≤ C := le_max_left _ _
  have hCq' : Cq * (1 + (1 + wide) ^ 4) ≤ C := le_max_right _ _
  have hCq1 : Cq ≤ C := le_trans (le_mul_of_one_le_right hCq.le
    (le_add_of_nonneg_right (by positivity))) hCq'
  refine ⟨C, Rf, 1, hCf.trans_le hCf', hRf, one_pos, max (max L₀c Lε) (max Lq (max Lf (max Lr 1))),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))), ?_⟩
  intro L hL β hβ hlo hhi j w θ
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLc, hLe⟩, hLq', hLf', hLr', hL₁⟩ := hL
  have hj0 : 0 < entryJ L := entryJ_pos hL₁
  have hj1 : entryJ L ≤ 1 := (Auxiliary521.entryJ_lt_one hL₁).le
  set H := Real.log (1 / entryJ L) with hHdef
  have hHR : H = entryR L - 1 := by rw [hHdef, entryR, one_div]; ring
  have hRM := hLr L hLr'
  have hR0 : 0 ≤ entryR L := (one_le_entryR hL₁).trans' zero_le_one
  have hRR : 32 * (Cb + Klook + 2) * entryR L ≤ entryR L * entryR L :=
    mul_le_mul_of_nonneg_right hRM hR0
  have hCbR : 0 ≤ Cb * entryR L := mul_nonneg hCb.le hR0
  have hs0 : entryS0 L = entryR L * entryR L := by rw [entryS0, sq]
  have hKH : Klook * H ≤ Klook * entryR L := mul_le_mul_of_nonneg_left (by linarith) hKlook
  have hlo' := hlo
  rw [hs0] at hlo'
  have hmargin : Cb * entryR L ≤ flowTime L β := by linarith
  have h2H : 2 * H ≤ flowTime L β := by linarith
  obtain ⟨hG0, -, hWeak, hdata⟩ := hmain L hLc
  obtain ⟨-, -, -, -, -, -, -, hlamlo, hlamhi, -⟩ := hdata β hβ hmargin hhi
  have hepsβ := hε L hLe β hβ hmargin hhi
  have hG34 : 3 / 4 ≤ flowG L β := by
    linarith [neg_abs_le (flowG L β - 1), abs_nonneg (flowV L β - 1),
      abs_nonneg (flowS L β / entryQJ L - 1)]
  have hV34 : 3 / 4 ≤ flowV L β := by
    linarith [neg_abs_le (flowV L β - 1), abs_nonneg (flowG L β - 1),
      abs_nonneg (flowS L β / entryQJ L - 1)]
  have hβhi : (β : ℝ) ≤ 3 / 2 := by
    have hb := beta_le_flowB hL₁ hβ
    rw [flowB] at hb
    have hV1 := (flowG_flowV_bounds hL₁ hβ).2.2.2
    have hsq : Real.sqrt (flowV L β) ≤ 1 := Real.sqrt_le_one.mpr hV1
    have hGpos : 0 < flowG L β := by linarith
    have hbG := (le_div_iff₀ hGpos).mp hb
    nlinarith
  -- `χ = e^t ≥ e^(2H) = j⁻²`.
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hjpow : entryJ L ^ (-(2 : ℝ)) = Real.exp (2 * H) := by
    rw [Real.rpow_def_of_pos hj0, hHdef, Real.log_div one_ne_zero hj0.ne', Real.log_one]
    ring_nf
  have hgrow : entryJ L ^ (-(2 : ℝ)) ≤ chiReal L β := by
    rw [hjpow, ← exp_flowTime hβ']
    exact Real.exp_le_exp.mpr h2H
  have hbhalf : 1 / 2 ≤ (β : ℝ) := by
    by_contra! h
    have hb₁ : (β : ℝ) < 1 := by linarith only [h]
    have hden : 0 < 1 - (β : ℝ) := sub_pos.mpr hb₁
    have hχ' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (entry_walk_path_domination L β (by exact_mod_cast hb₁)).2.1
    rw [← chiReal_coe, ENNReal.toReal_ofReal (inv_nonneg.mpr hden.le)] at hχ'
    have hu : (1 - (β : ℝ))⁻¹ < 2 := by
      rw [← one_div, div_lt_iff₀ hden]; linarith only [h]
    have hH1 : 1 ≤ H := by linarith
    have he : 3 ≤ Real.exp (2 * H) := by linarith [Real.add_one_le_exp (2 * H)]
    rw [hjpow] at hgrow
    linarith
  have hlampos : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hc hj0) hlamlo
  obtain ⟨hcon, hφ, hφw⟩ := core L hLf' hL₁ hG0 hWeak β hβ hhi hmargin hbhalf hβhi hV34 hgrow
    hlampos hlamhi θ
  have hqθ : (markedKernelHat L β θ).re ≤
      Cq * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς') + entryJ L ^ (1 - ς')) :=
    hq L hLq' β hβ hlo hhi θ
  have hw0 : 0 ≤ torusFreqNorm θ * corrLength L β := by
    dsimp only [torusFreqNorm, corrLength]; positivity
  have hx1 : 1 ≤ 1 + torusFreqNorm θ * corrLength L β := le_add_of_nonneg_right hw0
  have hxpow : (1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς') ≤
      (1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hjpow' : entryJ L ^ (1 - ς') ≤ entryJ L ^ (1 - ς) :=
    Real.rpow_le_rpow_of_exponent_ge hj0 hj1 (by linarith)
  have hHnn : 0 ≤ H := by linarith
  have hmin0 : 0 ≤ min (torusFreqNorm θ * corrLength L β) (entryJ L ^ (-(1 / 4) : ℝ)) :=
    le_min hw0 (Real.rpow_nonneg hj0.le _)
  refine ⟨fun b hb htime hr _ => hcon b hb (by linarith) hr, ?_, ?_, fun hl => ⟨?_, ?_⟩⟩
  · calc (markedKernelHat L β θ).re
        ≤ Cq * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς) + entryJ L ^ (1 - ς)) :=
          hqθ.trans (mul_le_mul_of_nonneg_left (add_le_add hxpow hjpow') hCq.le)
      _ ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς) + entryJ L ^ (1 - ς)) :=
          mul_le_mul_of_nonneg_right hCq1 (by positivity)
  · exact hφ.trans (mul_le_mul_of_nonneg_right hCf' (by positivity))
  · have hfl := Auxiliary2573.floor_le hj0 hj1 hw0 hwide.le hς.le hς'10 hl
    calc (markedKernelHat L β θ).re
        ≤ Cq * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς) +
            (1 + wide) ^ 4 * (1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς)) :=
          hqθ.trans (mul_le_mul_of_nonneg_left (add_le_add hxpow hfl) hCq.le)
      _ = Cq * (1 + (1 + wide) ^ 4) * (1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς) := by ring
      _ ≤ C * (1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ς) :=
          mul_le_mul_of_nonneg_right hCq' (by positivity)
  · exact (hφw hl).trans (mul_le_mul_of_nonneg_right hCf' (by positivity))

end Z6

end
