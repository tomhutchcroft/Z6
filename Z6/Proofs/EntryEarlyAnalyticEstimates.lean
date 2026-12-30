module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import all Z6.Proofs.EntryEarlyAnalyticEstimatesAux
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

/-! # Early analytic estimates -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

private theorem early_spatial_history {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : (β : ℝ) ≤ 3/2) {δ s : ℝ}
    (hδ : 0 ≤ δ) (hd : δ ≤ min (1/10) (s/16)) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hS : s ≤ flowS L β / entryQJ L) (hE : Real.exp (4*δ*flowTime L β) ≤ 4/3)
    (hg : ∀ b : ℝ≥0, b ≤ β → 1 - flowG L b ≤ δ) :
    (∀ b : ℝ≥0, b ≤ β → flowS L b / entryQJ L ≤ 2) ∧
    ∀ b : ℝ≥0, b ≤ β → 1/2 ≤ b → entryQJ L ≤ (256 / s ^ 2) * flowS L b ∧ Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z) ∧
      twoPointMoment L b 4 ≤ (200000*16^2) * (entryQJ L * chiReal L b)^2 := by
  let f (b : ℝ) := flowS L b / entryQJ L; let w (b : ℝ) := Real.exp (-(4*δ) * flowTime L b)
  obtain ⟨hβ1, hanti⟩ := Auxiliary598.early_scales hL hβ hδ ((le_min_iff.mp hd).1) hg
  have hW : 3/4 ≤ w β := by
    dsimp only [w]; rw [neg_mul, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact hE.trans_eq (by norm_num)
  have hsub (b : ℝ≥0) (hb : b ≤ β) := (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have hf₀ (b : ℝ) : 0 ≤ f b := div_nonneg (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (Auxiliary519.qpos hL).le
  have upper (b : ℝ≥0) (hb : b ≤ β) : f b ≤ 2 := by
    have hw := hW.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Auxiliary269.time_mono hb (susceptibility_lt_top hβ).ne) (neg_nonpos.mpr (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hδ))))
    have h := hanti ⟨le_rfl, β.coe_nonneg⟩ ⟨b.coe_nonneg, hb⟩ b.coe_nonneg; change w b * f b - b ≤ w 0 * f 0 - 0 at h; simp [f, Auxiliary519.S_zero] at h
    nlinarith only [h, (NNReal.coe_le_coe.mpr hb).trans hi, mul_le_mul_of_nonneg_right hw (hf₀ b)]
  refine ⟨upper, fun b hb hb0 => ?_⟩
  have hχ := chiReal_pos (L := L) (β := (b : ℝ)) (by simpa using hsub b hb)
  have hlow : s^2/256 ≤ f b := by
    by_cases hnear : (β : ℝ) - b ≤ s/4
    · have hw : w b ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hδ)) (Real.log_nonneg (one_le_chiReal (by simpa using hsub b hb))))
      have h := hanti ⟨b.coe_nonneg,hb⟩ ⟨β.coe_nonneg,le_rfl⟩ (NNReal.coe_le_coe.mpr hb); change w β * f β - β ≤ w b * f b - b at h
      nlinarith only [h, hnear, mul_le_mul hW hS hs.le (Real.exp_pos _).le, mul_le_of_le_one_left (hf₀ b) hw, sq_nonneg (s-1), mul_le_mul_of_nonneg_left hs₁ hs.le]
    · have hgap : s/8 ≤ 1-(b : ℝ) := by nlinarith only [hβ1, not_le.mp hnear, mul_le_mul_of_nonneg_left hi hδ, (le_min_iff.mp hd).2]
      have hgap0 : 0 < 1-(b:ℝ) := (by positivity : 0 < s/8).trans_le hgap
      have hblt : (b:ℝ) < 1 := by linarith only [hgap0]
      have hch := ENNReal.toReal_mono ENNReal.ofReal_ne_top (entry_walk_path_domination L b (by exact_mod_cast hblt)).2.1
      rw [← chiReal_coe, ENNReal.toReal_ofReal (inv_nonneg.mpr hgap0.le)] at hch; have hd' := Auxiliary519.s_lower hL (hsub b hb) (by exact_mod_cast hb0)
      dsimp only [f]; rw [Auxiliary519.S_eq, div_div, le_div_iff₀ (mul_pos (pow_pos hχ 2) (Auxiliary519.qpos hL))]
      have hχs := (le_div_iff₀ (by positivity : 0 < s/8)).mp (show chiReal L b ≤ 1/(s/8) from by rw [one_div]; exact hch.trans (inv_anti₀ (by positivity) hgap))
      have hsq := pow_le_pow_left₀ (mul_nonneg hs.le hχ.le) (show s * chiReal L b ≤ 8 by linarith only [hχs]) 2
      nlinarith only [hd', mul_le_mul_of_nonneg_right hsq (Auxiliary519.qpos hL).le]
  let piv : Auxiliary1319.Piv L := ⟨fun x hx => (entry_pivotal_pointwise_inequalities hL hx).1,
    fun x hx => (entry_pivotal_pointwise_inequalities hL hx).2.1, fun x hx z => by
      have h := (entry_pivotal_pointwise_inequalities hL hx).2.2.2.2.1 z; exact ⟨h.1, h.2.2.2.2.2.2.1.trans_eq (Auxiliary1319.toK hx z).symm⟩⟩
  have hU (i : Fin 6) (n : ℕ) : Auxiliary1319.U L i n b ≤ (16:ℝ)^n := by
    simpa only [mul_one] using Auxiliary1319.ubound piv hL (hsub b hb) (D := 1) le_rfl rfl i (fun x hx => ⟨by linarith [hg x (hx.trans hb), (le_min_iff.mp hd).1],
        Auxiliary1319.stopped_second hL (hsub x (hx.trans hb)) (upper x (hx.trans hb)) i⟩) n
  refine ⟨?_, (spatial_moment_flow hL (lt_of_lt_of_le (by norm_num : (0:ℝ≥0) < 1/2) hb0) (hsub b hb) 4).1,
    (Auxiliary1319.nfour piv hL (hsub b hb) (A := 16) (by norm_num) hU (by linarith [hg b hb, (le_min_iff.mp hd).1])).1⟩
  rw [mul_comm, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hs)]
  linarith only [((le_div_iff₀ (Auxiliary519.qpos hL)).mp hlow)]

-- The weak norm controls the deletion spectrum on the whole preceding history, including times
-- before the early interval.
private theorem early_fourier {Cb c Cs Cco ς τ wide Csrc : ℝ} (hc : 0 < c) (hCs : 0 < Cs) (hς : 0 < ς) (hτ : 0 < τ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, 1 ≤ L → EntryEarlyG Cb L → EntryWeakThreeHalves Cb Cco L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β ≤ entryS0 L →
      Cb * entryR L ≤ flowTime L β → 1/2 ≤ (β : ℝ) → (β : ℝ) ≤ 3/2 →
      c ≤ flowV L β → entryJ L ^ (-(2:ℝ)) ≤ chiReal L β →
      0 < flowLambda L β → flowLambda L β ≤ Cs * entryJ L →
      F20b.EarlyPositiveSource 1 1 Csrc L β →
      (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1/entryJ L) ≤ flowTime L b →
        |(xiSqReal L b / xiSqReal L β) / (chiReal L b / chiReal L β) - 1| ≤ Cs * entryJ L * Real.log (1/entryJ L)) →
      ∀ θ : UnitAddTorus (Fin 6),
        let j := entryJ L; let w := torusFreqNorm θ * corrLength L β
        (R ≤ w → ‖markRayleigh L β θ‖ ≤ τ) ∧
        (markedKernelHat L β θ).re ≤ C * ((1+w)^(-4+ς) + j^(1-ς)) ∧
        phi L β θ ≤ C * ((1 + min w (j^(-(1/4):ℝ)))^(-2+ς) + j^2) ∧
        (w ≤ wide * j^(-(9/40):ℝ) → (markedKernelHat L β θ).re ≤ C*(1+w)^(-4+ς) ∧ phi L β θ ≤ C*(1+w)^(-2+ς)) := by
  obtain ⟨_, Q, _, hQ, qBound⟩ := entry_parameters.2
  obtain ⟨_, k, Rk, _, hk, _, heat⟩ := entry_walk_heat_kernel
  obtain ⟨Cv, hCv, spectra⟩ := entry_deletion_spectrum_bounds
  let s := min 1 (continuumC4 * c^2 / (Cs*Q)); have hs : 0 < s := lt_min one_pos (by unfold continuumC4; positivity)
  obtain ⟨Cφ,g,hCφ,hg,_,phiBound⟩ := Auxiliary598.early_coarse_phi (D := 256/s^2) (M := 200000*16^2) (by positivity) (by norm_num)
  let e := min τ (min (ς/12) (1/14)); have he : 0 < e := lt_min hτ (lt_min (by positivity) (by norm_num))
  let Uφ := 2 * Cφ * (1 + max (2*Q/k) k⁻¹); let R := 1 + 2*Uφ/e; have hUφ : 0 < Uφ := by unfold Uφ; positivity
  have hR₀ : 0 < R := by unfold R; positivity
  let Cq := 2*((2+2*R)^4+16*(Auxiliary1319.V 10+4/e^2)); let Cm := (3 + 6 * Auxiliary536.weakConstant Cco) * Real.sqrt (max 1 Cs)
  have small (K p u : ℝ) (n : ℕ) (hp : 0 < p) (hu : 0 < u) : ∀ᶠ L in atTop, K * (entryJ L ^ p * entryR L ^ n) ≤ u := by
    have hlim : Tendsto (fun L : ℕ => K * (entryJ L ^ p * entryR L ^ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Auxiliary598.power_log_decay hp n).const_mul K
    exact hlim.eventually (ge_mem_nhds hu)
  have hsmall := (small Cm (1/8) 1 2 (by norm_num) one_pos).and ((small 15 (3/4) (min (1/10) (s/16)) 0 (by norm_num) (lt_min (by norm_num) (by positivity))).and
    ((small 120 (3/4) (min (g/4) (e/2)) 0 (by norm_num) (lt_min (by positivity) (by positivity))).and
    ((small 120 (3/4) (Real.log (4/3)) 2 (by norm_num) (Real.log_pos (by norm_num))).and
    ((small (2*Cs) 1 1 1 one_pos one_pos).and ((small (Cv*45^2) (1/4) 1 0 (by norm_num) one_pos).and
    ((small R (1/4) 1 0 (by norm_num) one_pos).and ((small 11 (1/2) 1 0 (by norm_num) one_pos).and
    (small wide (1/40) 1 0 (by norm_num) one_pos))))))))
  obtain ⟨La, hsmall⟩ := eventually_atTop.1 hsmall
  let C := max Uφ Cq; have hCφ' : Uφ ≤ C := le_max_left _ _; have hCq : Cq ≤ C := le_max_right _ _
  refine ⟨C, R, hUφ.trans_le hCφ', hR₀, La, ?_⟩
  intro L hla hL₁ hG0 hWeak β hβ hhi hmargin hbhalf hβhi hβV hgrow hlampos hlam hsrc hcompare θ j w
  obtain ⟨hMass,hδ,hE,hexp,hcomp,hvar,hcap,hgap,hwide⟩ := hsmall L hla
  simp only [pow_zero, pow_one, mul_one, Real.rpow_one] at hδ hE hcomp hvar hcap hgap hwide; have hv₀ : 1/16 ≤ flowV L β := by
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
  have htH : t-H ≤ t := sub_le_self _ hH; have hjR : j*H ≤ j*entryR L := mul_le_mul_of_nonneg_left (by rw [entryR, ← one_div]; linarith) hj
  have hη (b : ℝ≥0) (hb : b ≤ β) (hV : 1/2 ≤ flowV L b) : eta1 L b + eta2 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (2*j^(5/4:ℝ)) := by
    have hle (θ : UnitAddTorus (Fin 6)) : markVariance L b θ + eta2 L b ≤ ENNReal.ofReal (j^(5/4:ℝ)) := by
      refine ((spectra L hL₁ b (hsub b hb)).2.2.2.2 θ |>.2.2.2.2.2.2 (by linarith [hG' b hb]) hV).trans (ENNReal.ofReal_le_ofReal ?_)
      change Cv * (Auxiliary536.earlyDeletionError L b)^2 ≤ _
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hdel b hb).2 2) hCv.le).trans ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hj, show (3/4:ℝ)*↑(2:ℕ) = 1/4+5/4 by norm_num, Real.rpow_add hj₀, ← mul_assoc, ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hvar
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, two_mul]
    exact add_le_add (by simpa only [(mark_residual_and_kernel_identities hL₁ (hsub b hb) 0).2.2.1] using hle 0)
      (iSup_le fun θ => le_add_right le_rfl |>.trans (hle θ))
  have he₁ : e ≤ 1/14 := (min_le_right τ _).trans (min_le_right _ _)
  have hq := Auxiliary598.marked_capped hL₁ hβ θ hR₀ he he₁ hsrc (by
      intro b hb htime; have hb0 := hint b hb htime; have hV : 1/2 ≤ flowV L b := by
        have hbG := (le_div_iff₀ (by linarith [hG' b hb] : 0 < flowG L b)).mp (beta_le_flowB hL₁ (hsub b hb))
        have hroot : (81:ℝ)/100 ≤ Real.sqrt (flowV L b) := by
          have hh := mul_le_mul hb0 (hG' b hb) (by norm_num) b.coe_nonneg
          linarith only [hh, hbG]
        nlinarith only [Real.sq_sqrt (flowG_flowV_bounds hL₁ (hsub b hb)).2.2.1.le, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 81/100) hroot 2]
      refine ⟨by linarith, hV, ?_, hη b hb hV, fun hr => (Complex.re_le_norm _).trans (hcontract b hb htime hr)⟩
      have h := hcompare b hb htime
      rw [Real.exp_neg, Real.exp_sub, exp_flowTime (β := (β:ℝ)) (by simpa using hβ), exp_flowTime (β := (b:ℝ)) (by simpa using hsub b hb), inv_div, ← div_div]
      exact h.trans (by nlinarith only [hcomp, mul_le_mul_of_nonneg_left hjR hCs.le]))
  have hpow : 12*e ≤ ς := by linarith only [(min_le_right τ (min (ς/12) (1/14))).trans (min_le_left _ _)]
  have hn : 0 ≤ w := by dsimp only [w, torusFreqNorm, corrLength]; positivity
  have hY : 1 ≤ 1 + min w U := le_add_of_nonneg_right (le_min hn (by positivity))
  have hp : phi L β θ ≤ Uφ * (1 + min w U) ^ (-2+ς) := by
    refine ((le_div_iff₀ (by positivity : 0 < (1 + min w U)^2)).2 (hcapφ β le_rfl htH)).trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg (by positivity)]
    gcongr; linarith
  have hU' (hl : w ≤ wide*j^(-(9/40):ℝ)) : w ≤ U := hl.trans (by
    change _ ≤ j ^ (-(1/4):ℝ); rw [show -(1/4:ℝ)= -(1/40) + -(9/40) by norm_num, Real.rpow_add hj₀]
    exact mul_le_mul_of_nonneg_right (by rw [Real.rpow_neg hj, ← one_div, le_div_iff₀ (by positivity)]; exact hwide) (by positivity))
  have hC : 0 ≤ C := hUφ.le.trans hCφ'; have hw₁ : 1 ≤ 1+w := le_add_of_nonneg_right hn
  have hqpoly (hl : w ≤ U) : (markedKernelHat L β θ).re ≤ C * (1+w)^(-4+ς) := by
    refine hq.trans ?_
    change Cq * (1+min w U)^(-4+12*e) ≤ _; rw [min_eq_left hl]
    exact mul_le_mul hCq (Real.rpow_le_rpow_of_exponent_le hw₁ (by linarith only [hpow])) (by positivity) hC
  have hφ := hp.trans (mul_le_mul_of_nonneg_right hCφ' (Real.rpow_nonneg (zero_le_one.trans hY) _))
  refine ⟨fun hr => (hcontract β le_rfl htH hr).trans (min_le_left _ _), ?_, hφ.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg j)) hC),
    fun hl => ⟨hqpoly (hU' hl), by simpa only [min_eq_left (hU' hl)] using hφ⟩⟩
  rcases le_total w U with h | h
  · exact (hqpoly h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hj _)) hC)
  refine hq.trans ?_
  change Cq * (1+min w U)^(-4+12*e) ≤ _; rw [min_eq_right h]; have hfloor : (1+U)^(-4+12*e) ≤ j^(1-ς) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < U) (le_add_of_nonneg_left zero_le_one) (by linarith only [he₁] : -4+12*e ≤ 0)
    change _ ≤ U ^ _ at h; rw [show U = j ^ (-(1/4):ℝ) from rfl, ← Real.rpow_mul hj] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_ge hj₀ hj₁ (by linarith only [hpow, he.le]))
  exact (mul_le_mul hCq hfloor (by positivity) hC).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hw₁) _)) hC)

private theorem early_scaled_mul {L : ℕ} {β : ℝ≥0} {c : ℝ} (hc : 0 ≤ c) (f : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β 2 (fun z => c * f z) = ENNReal.ofReal c * scaledNorm L β 2 f := by
  unfold scaledNorm; rw [show (fun z => c * f z) = c • f from rfl, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc, mul_left_comm]

-- Scale the error by the same factor as the majorant, preserving the proportional split.
private theorem early_source_mono {W P c C : ℝ} {L : ℕ} {β : ℝ≥0} (hW : 0 < W) (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : 0 < c) (hle : c ≤ C) (hs : F20b.EarlyPositiveSource W P c L β) :
    F20b.EarlyPositiveSource W P C L β := by
  let d := C / c; have hd : 1 ≤ d := (le_div_iff₀ hc).2 (by simpa)
  have hd₀ : 0 < d := zero_lt_one.trans_le hd; have hdc : d * c = C := div_mul_cancel₀ C hc.ne'; have hj := entryJ_pos hL
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hh : 0 ≤ Real.log (1 / entryJ L) := by
    have h := one_le_entryR hL; rw [entryR, ← one_div] at h
    linarith
  have hnorm {b : ℝ≥0} {f : (Fin 6 → ℤ) → ℝ} {u : ℝ} (hf : scaledNorm L b 2 f ≤ ENNReal.ofReal (c * u)) :
      scaledNorm L b 2 (fun z => d * f z) ≤ ENNReal.ofReal (C * u) := by
    rw [early_scaled_mul hd₀.le]
    refine (mul_le_mul_right hf _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hd₀.le, ← mul_assoc, hdc]
  unfold F20b.EarlyPositiveSource at hs ⊢; intro x v₀ x₀
  obtain ⟨B, hBx, hcB, hB, err, he, hm, hb, hE, hk, ht, ϖ, hϖ, hmass, hfin⟩ := hs
  refine ⟨B, hBx, hcB, hB, fun U u y v => d * err U u y v, ?_, ?_, ?_, hE, ?_, ?_, ϖ, hϖ, hmass.trans (ENNReal.ofReal_le_ofReal (by gcongr)), ?_⟩
  · intro U u y hy
    exact ⟨fun v => mul_nonneg hd₀.le ((he U u y hy).1 v), hnorm (he U u y hy).2⟩
  · intro U u v
    exact (hm U u v).const_mul d
  · intro U u v y hy
    obtain ⟨h1,h2,h3,h4⟩ := hb U u v y hy
    have he' := (he U u y hy).1 v; have hm' : 0 ≤ markedKernel L (B y) (v - u) := by unfold markedKernel; positivity
    exact ⟨h1, h2, h3.trans (add_le_add (by dsimp only; gcongr) (le_mul_of_one_le_left he' hd)),
      h4.trans (add_le_add (add_le_add le_rfl (by dsimp only; gcongr)) (le_mul_of_one_le_left he' hd))⟩
  · intro z hz
    obtain ⟨k, h1, h2, h3⟩ := hk z hz
    have hz₀ : 0 ≤ z := le_trans (by unfold x₀ v₀ x; positivity) hz.1
    refine ⟨k, h1, h2.trans (ENNReal.ofReal_le_ofReal (by gcongr)), ?_⟩
    intro l hl U u v
    have heq (q e : ℝ) : C * q / (C * q + d * e) = c * q / (c * q + e) := by rw [← hdc, mul_assoc, ← mul_add, mul_div_mul_left _ _ hd₀.ne']
    simp only [mul_assoc C, heq]
    simpa only [mul_assoc c] using h3 l hl U u v
  · intro U u
    obtain ⟨h1, h2⟩ := ht U u
    constructor
    · intro v
      simp only [mul_left_comm _ d]; exact (h1 v).const_mul d
    · simp only [mul_left_comm _ d, intervalIntegral.integral_const_mul]
      exact hnorm h2
  · intro z
    obtain ⟨h1,h2⟩ := hfin z
    refine ⟨h1, h2.trans (add_le_add le_rfl ?_)⟩
    simp only [mul_left_comm _ d, intervalIntegral.integral_const_mul]
    apply le_mul_of_one_le_left _ hd
    apply mul_nonneg (inv_nonneg.mpr hx.le)
    apply intervalIntegral.integral_nonneg
    · have hj₁ : entryJ L ≤ 1 := by
        have hr : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL
        exact inv_le_one_of_one_le₀ hr
      exact mul_le_of_le_one_left hx.le (Real.rpow_le_one hj.le hj₁ hW.le)
    · intro y hy
      exact mul_nonneg (Real.exp_pos _).le ((he ∅ 0 y hy).1 z)

private theorem early_history {L : ℕ} {β b : ℝ≥0} {W : ℝ} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : entryJ L ^ W * chiReal L β ≤ chiReal L b) :
    flowTime L β - W * Real.log (1 / entryJ L) ≤ flowTime L b := by
  have hj := entryJ_pos hL; have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hj W) hx) hb; rw [Real.log_mul (by positivity) hx.ne', Real.log_rpow hj] at h
  rw [flowTime, flowTime, one_div, Real.log_inv]
  linarith

private theorem raise_bound {d c C a : ℝ} {x : ℝ≥0∞} (hd : 0 ≤ d) (hc : c ≤ C) (hx : x ≤ ENNReal.ofReal (c * d ^ a)) : x ≤ ENNReal.ofReal (C * d ^ a) :=
  hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hd _)))

/-- Use H3 for the spatial history, cut, positive source and marked contact bounds. The L¹⁰⁰ boundary,
mixed-return, triple and weighted pair bounds are in the same j units. The finite initial cycle
and deficit sums are in actual cycle units and their exponents are fixed before L. -/
theorem entry_early_analytic_estimates_of_inputs
    (h_entry_coarse_inputs_for_early_analytic_estimates :
    ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧ ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A → ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧ EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L → |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧ c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧ |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧ c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧ |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧ (∀ k : ℕ, 1 ≤ k → k ≤ order →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧ Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧ volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧ j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧ (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧ |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_early_pivotal_and_small_seed_estimates : ∀ (C₀ Klook : ℝ) (hKlook : 0 ≤ Klook),
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R → let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}, ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧ (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R → let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧ p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧ m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧ p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧ ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u, (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) * (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2) ∧ (
    (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      (βx : ℝ≥0∞) < criticalIntensity L → βy < βx → entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) → volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
        ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) * volumeBiased L βy f ^ (1 - 1 / q₀)) ∧ ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ), (βx : ℝ≥0∞) < criticalIntensity L → βy < βx → entryS0 L / 32 ≤ flowTime L βx → flowTime L βx ≤ entryS0 L →
      flowTime L βx - Klook * Real.log (1 / entryJ L) ≤ flowTime L βy → 0 ≤ R → ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U → ∀ next : List (Bond × Bool) → Option Bond,
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let cap := ⌊R⌋₊ + 1
      let N := rangeCount L * cap
      (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧ (∀ x ∈ e.1, x ∉ U) ∧
          ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
      (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) → (∀ ω, next (run ω N) = none) →
      (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) → (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
      let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
      let ratio := fun T : List (Bond × Bool) =>
        (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ((clusterOff U ω u).encard : ℝ≥0∞) * ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤ ENNReal.ofReal C * offMoment L βy U 1 u))
    (h_entry_early_pivotal_cut_and_positive_source : ∀ (W P : ℝ) (_hW : 0 < W) (_hP : 0 < P), ∃ c C₁ C₂ cut Ccut Csrc : ℝ,
    0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cut ∧ 0 < Ccut ∧ 0 < Csrc ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (ω : Bond → Bool) := (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      F20b.EarlyPositiveSource W P Csrc L β ∧
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (susceptibility L β)⁻¹ * (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
            ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧ C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / j ∧
        (∑' v : Fin 6 → ℤ, ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) * ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H < pv U u v ω},
            ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal / zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Ccut * j ^ P))
    (h_entry_early_rows_boundary_and_mixed_return : ∀ (W cSrc ς τ wide C₀ : ℝ)
    (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hτ : 0 < τ)
    (hwide : 0 < wide) (hC₀ : 0 < C₀), ∃ Cb C radius a : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      let row (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (fun A => ENNReal.ofReal
          (((A.encard : ℝ≥0∞).toReal / zetaReal L β) * ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ}, ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
      let ball := {θ | w θ ≤ j ^ (-(1 / 8) : ℝ)}
      let low (z : Fin 6 → ℤ) := min (markedKernel L β z)
        ‖∫ θ in ball, markedKernelHat L β θ * star (mFourier z θ)‖
      (∫⁻ θ, row θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C * j ^ (-(1 / 1000) : ℝ) * flowG L β ^ (-(3 / 2) : ℝ)) ∧
      tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧ tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
      (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧
        0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧ scaledNorm L β 3 low ≤ ENNReal.ofReal (C * j ^ (-ς / 8)) ∧ scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
        ENNReal.ofReal (C * j ^ (7 / 100 : ℝ)) ∧ volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧ (entryS0 L / 2 ≤ flowTime L β →
        ∀ θ : UnitAddTorus (Fin 6), (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / j) / 2 ≤ flowTime L b →
            radius ≤ torusFreqNorm θ * corrLength L b → a * j ^ 2 ≤ phi L b θ → ‖markRayleigh L b θ‖ ≤ τ) ∧
          (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) ∧ phi L β θ ≤ C * ((1 + min (w θ) (j ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + j ^ 2) ∧
          (w θ ≤ wide * j ^ (-(9 / 40) : ℝ) → (markedKernelHat L β θ).re ≤ C * (1 + w θ) ^ (-4 + ς) ∧ phi L β θ ≤ C * (1 + w θ) ^ (-2 + ς))) ∧ (
      let χ := chiReal L β
      let d := entryJ L
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤ d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let x₀ := d ^ W * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧ Cb * entryR L ≤ flowTime L (atχ s)) → let H := Real.log (1 / d)
      let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) := (twoPointOff L (atχ s) A x y).toReal
      let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) := if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
          (s * sigmaOff L (atχ s) A x y / τ s A x y)
      let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) := sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
      let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) := Real.exp (∫ r in s..χ, coeff r A x y / r)
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
      (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ, IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
          {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)}) ∧ let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
      ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ, (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧ source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) → ∀ z ∈ Set.Icc x₀ χ, let u := z/χ
        let block := Set.Icc (max x₀ (z/2)) z
        let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) := factor s A x y * source s A x y / χ
        let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s * good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        let major (i : Fin 2) (x : Fin 6 → ℤ) := ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
        let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) := ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
            (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y = ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧ (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
          ENNReal.ofReal (2 * τ z A x y / χ)) ∧ (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧ (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * u)) ∧
        scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧ scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
          ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)) ∧ let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let j₀ := entryJ L
      let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ := rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A}, (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let ell (m : ℕ) (A D : Finset Site) := ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ D) m x)
      let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
        ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
      (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 → ∀ f : Set Site → ℝ≥0∞, (∀ (x : Site) A, f ((· + x) '' A) = f A) → (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ → E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))))
    (h_entry_early_triple_weighted_and_positive_pair_contacts :
    ∃ Cabs > (0 : ℝ), ∀ (order : ℕ) (C₀ : ℝ), 0 ≤ C₀ → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let v := eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ)
      v ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2 * entryR L ^ 2) ∧ (∀ θ, markVariance L β θ ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2)) ∧ let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let j₀ := entryJ L
      let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ := rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A}, (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let ell (m : ℕ) (A D : Finset Site) := ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ D) m x)
      let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
        ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let D (m : ℕ) := finLift (attachRate L β m)
      let Dstar := fun A => 1 + D 1 A + D 2 A
      let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) * mergeRate L A D * f D ∂percolationMeasure L β) / ENNReal.ofReal (G * χ * A.card)
      let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
      let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
      let κ : ℝ := (1 / 250 : ℝ) / 8
      let ca := κ / 4
      E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧ (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧ (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧ (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧ (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤ ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧ (∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) → (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ → ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
          (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧ (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧ (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
      (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) → E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧ E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤ ENNReal.ofReal (C * j₀ ^ (1 + ca))))
    (h_entry_early_finite_marked_profiles :
    ∃ Cb > (0 : ℝ), ∀ Klook ≥ (0 : ℝ), ∃ K ≥ max 1 Klook, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L → let j := entryJ L
      let Ω := j ^ (-(1 / 1000000 : ℝ))
      let ψ := F22.psiAtFrequency L β
      Cb * entryR L ≤ flowTime L β - K * Real.log (1 / j) ∧ (∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
        let Φ := volumeBiased L β (fun A =>
          ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
        let u := normalizedMark L β θ
        let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
        let err := F22.operatorProfileError L β θ
        0 < phi L β θ ∧ Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
        (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
          (rootedLaw L β)) ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| +
          |F22.scalarAttachmentRatio L β θ - 1| + |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
          |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C * j ^ (2 / 100000 : ℝ) ∧
        ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ) ∧ markVariance L β θ ≤ ENNReal.ofReal (C * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 → (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
        let F (A : Set (Fin 6 → ℤ)) := (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
        Integrable (fun q => F q.1) (rootedLaw L β) ∧ ‖volumeBiasedComplex L β (fun _ => F) - (∏ i, ψ (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ)) ∧
      let square := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ), twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)
      let Δ := flowV L β ^ 2 * square.toReal / chiReal L β
      square < ⊤ ∧ 0 < flowLambda L β ∧ |Δ / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ))
    (h_entry_analytic_initial_polynomial_bounds_and_time_margins :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧ ∀ (rankMax : ℕ) (Klook f₁ f₂ : ℝ), 0 ≤ Klook → 0 ≤ f₁ → f₁ < f₂ → f₂ ≤ 1 → ∃ A > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - Cb * entryR L
      let fractionGap := f₂ * entryS0 L - f₁ * entryS0 L
      entryS0 L / 64 ≤ gap ∧ gap ≤ entryS0 L / 32 ∧ Klook * H ≤ gap ∧ Klook * H ≤ fractionGap ∧
      (∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = entryS0 L / 32) ∧ ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L / 32 →
      let bound := entryJ L ^ (-A)
      c ≤ flowG L β ∧ c ≤ flowV L β ∧ (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
        (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧ ContDiffAt ℝ 2 (phasedCycleSum L β q i) 0 ∧
          |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
        ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card → cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
      (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n, ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
        |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
          |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)) :
    ∃ Cabs > (0 : ℝ),
    ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook →
      0 ≤ C₀ → 1 ≤ h → 1 ≤ r →
    ∃ Cb C radius a cut A : ℝ,
      0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧
      EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
      let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let j₀ := entryJ L
      let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let ell (m : ℕ) (A D : Finset Site) :=
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ D) m x)
      let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
        ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
      (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
        ∀ f : Set Site → ℝ≥0∞,
          (∀ (x : Site) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
          E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) ∧
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let D (m : ℕ) := finLift (attachRate L β m)
      let Dstar := fun A => 1 + D 1 A + D 2 A
      let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) *
            mergeRate L A D * f D ∂percolationMeasure L β) /
          ENNReal.ofReal (G * χ * A.card)
      let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
      let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
      let κ : ℝ := (1 / 250 : ℝ) / 8
      let ca := κ / 4
      E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧
      (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
      (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
      (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧
      (∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
        ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
          (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
          (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
      (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
        E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧
        E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
      (flowTime L β = entryS0 L / 32 →
        let bound := entryJ L ^ (-A)
        (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
          (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
            |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
          ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
            cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
            |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
        (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
          |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
            |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)) := by
  obtain ⟨Cabs, habs, T⟩ := h_entry_early_triple_weighted_and_positive_pair_contacts
  refine ⟨Cabs, habs, ?_⟩
  intro ε ς τ W P wide Klook C₀ h r N order rankMax hε hς hτ hW hP hw hK hC₀ hh hr
  obtain ⟨Cb, _, hb, _, I⟩ := h_entry_analytic_initial_polynomial_bounds_and_time_margins
  obtain ⟨A, hA, Li, hi, init⟩ := I rankMax (max W Klook) 0 1 (hW.le.trans (le_max_left _ _)) le_rfl zero_lt_one le_rfl
  obtain ⟨Ct, ht, Lt, _, triple⟩ := T (max order (2*h)) C₀ hC₀
  obtain ⟨_, Cr, radius, a, _, hCr, hrad, ha, Lr, _, rows⟩ := h_entry_early_rows_boundary_and_mixed_return W 1 ς τ wide (C₀ + 1)
      hW zero_lt_one hς hτ hw (by positivity)
  obtain ⟨_, _, _, cut, Ccut, Csrc, _, _, _, hcut, _, hCsrc, Lp, _, piv⟩ := h_entry_early_pivotal_cut_and_positive_source W P hW hP

  obtain ⟨Cb', c, Cco, _, hc, hco, coarse⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  let m := ⌈ε⁻¹⌉₊
  have hm : 1 ≤ ε * m := (mul_inv_cancel₀ hε.ne').symm.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le)
  obtain ⟨Cmom, Cs, _, hCs, _, Lc, _, data⟩ := coarse (max W 1) 2 (max (2*N) (r * (2*(m+1))) + 1) (zero_le_one.trans (le_max_right _ _)) (by norm_num)
  obtain ⟨_, _, _, _, _, Csrc', _, _, _, _, _, _, Ls, _, source⟩ := h_entry_early_pivotal_cut_and_positive_source 1 1 zero_lt_one zero_lt_one
  obtain ⟨_, _, profiles⟩ := h_entry_early_finite_marked_profiles
  obtain ⟨_, _, _, _, Lf, _, finiteProfile⟩ := profiles 0 le_rfl
  obtain ⟨Cf, R, _, _, La, fourier⟩ := early_fourier (Cb := Cb') (Cco := Cco) (wide := wide) (Csrc := Csrc') hc hCs hς hτ
  obtain ⟨_,hpiv,hshort,_⟩ := h_entry_early_pivotal_and_small_seed_estimates C₀ W hW.le
  choose! Cp hpm using hpiv
  choose! M hM using Auxiliary598.early_contacts hc hco ht hε h N m hm Cmom Cp
  obtain ⟨Mm, hmm⟩ := ((Set.finite_Icc 1 r).image M).bddAbove
  let C := max (max Cr Ct) (max Ccut (max Csrc (max Cf Mm))); have hR : Cr ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hT : Ct ≤ C := (le_max_right _ _).trans (le_max_left _ _); have hP' : Ccut ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hS : Csrc ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsizes : max Cf Mm ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hFourier, hMm⟩ := max_le_iff.mp hsizes
  refine ⟨Cb, C, max radius R, max a 1, cut, A, hb, hCr.trans_le hR, hrad.trans_le (le_max_left _ _), ha.trans_le (le_max_left _ _), hcut, hA,
    max Li (max (max Lt Lr) (max (max Lp Lc) (max Ls (max Lf La)))), hi.trans (le_max_left _ _), ?_⟩
  intro L hL; simp only [max_le_iff] at hL
  obtain ⟨hli, ⟨hlt, hlr⟩, ⟨hlp, hlc⟩, hls, hlf, hla⟩ := hL
  have hL₁ := hi.trans hli
  have hj := (entryJ_pos hL₁).le
  have hi' := init L hli
  specialize rows L hlr
  specialize piv L hlp
  specialize triple L hlt
  obtain ⟨hEarlyG, _, hWeak, _, hCompare, hd⟩ := data L hlc
  refine ⟨le_sub_comm.mp hi'.2.2.1, ?_, ?_⟩
  · intro β hβ hlo hhi j G x w row tail ball low
    obtain ⟨hrow, ht₁, ht₂, hlo', hs₁, hs₂, _, _, _⟩ := rows β hβ hlo hhi
    obtain ⟨hsrc,hpv⟩ := piv β hβ hlo hhi
    obtain ⟨hmarginEarly, hGc, hV, _, _, _, _, hbhalf, hβhi, _, _, _, _, _, _, _,
      hLoss, hLossBound, hMoments, hgrow, _, _, hIntensity⟩ := hd β hβ hlo hhi
    have hG : 0 < G := hc.trans_le hGc
    have hj' : 0 ≤ j := hj
    refine ⟨hrow.trans (ENNReal.ofReal_le_ofReal (by gcongr)), raise_bound hj hR ht₁, raise_bound hj hR ht₂, hlo', raise_bound hj hR hs₁, raise_bound hj hR hs₂,
      ?_, ?_, ?_, early_source_mono hW hL₁ hβ hCsrc hS hsrc, ?_⟩
    · intro θ
      have hH : 0 ≤ Real.log (1/j) := Real.log_nonneg ((one_le_div (entryJ_pos hL₁)).2 (Auxiliary521.entryJ_lt_one hL₁).le)
      have hmW := mul_le_mul_of_nonneg_right (le_max_right W (1:ℝ)) hH
      have hmargin : Cb' * entryR L ≤ flowTime L β := by linarith only [hmarginEarly, hmW, hH]
      have hhist (b : ℝ≥0) (hb : b ≤ β) (htime : flowTime L β - Real.log (1/j) ≤ flowTime L b) :=
        hCompare β hβ hmargin hhi b ((ENNReal.coe_le_coe.mpr hb).trans_lt hβ)
          (by linarith only [hmarginEarly, hmW, htime]) ((Auxiliary269.time_mono hb (susceptibility_lt_top hβ).ne).trans hhi)
          (by rw [abs_of_nonneg (sub_nonneg.mpr (Auxiliary269.time_mono hb (susceptibility_lt_top hβ).ne))]
              linarith only [htime, hmW])
      obtain ⟨hcon, hq, hφ, hw'⟩ := fourier L hla hL₁ hEarlyG hWeak β hβ hhi hmargin
        hbhalf hβhi hV hgrow (finiteProfile L hlf β hβ hlo hhi).2.2.2.2.1
        (hhist β le_rfl (sub_le_self _ hH)).2.2.2.2.2.1 (source L hls β hβ hlo hhi).1
        (fun b hb htime => (hhist b hb htime).2.2.2.2.2.2.1) θ
      have hw0 : 0 ≤ w θ := by dsimp only [w, torusFreqNorm, corrLength]; positivity
      have hmin : 0 ≤ min (w θ) (j^(-(1/4):ℝ)) := le_min hw0 (Real.rpow_nonneg hj' _)
      exact ⟨fun hr _ => hcon ((le_max_right _ _).trans hr),
        hq.trans (mul_le_mul_of_nonneg_right hFourier (by positivity)),
        hφ.trans (mul_le_mul_of_nonneg_right hFourier (by positivity)),
        fun hw => ⟨(hw' hw).1.trans (mul_le_mul_of_nonneg_right hFourier (by positivity)),
          (hw' hw).2.trans (mul_le_mul_of_nonneg_right hFourier (by positivity))⟩⟩
    · intro b hb' hχ v
      have hH := Real.log_nonneg ((one_le_div (entryJ_pos hL₁)).2 (Auxiliary521.entryJ_lt_one hL₁).le)
      obtain ⟨_,h₁,h₂,_⟩ := hIntensity b hb' ((sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left W (1:ℝ)) hH) _).trans
          (early_history (W := W) hL₁ hβ hχ))
      constructor
      · refine le_trans (le_of_eq ?_) h₁
        change (1 - v) / (2 * G * v * x) = (1 - v) / (G * v * x) / 2; rw [div_div]; congr 1; ring
      · refine h₂.trans_eq ?_
        exact (mul_div_assoc _ _ _).symm
    · intro U u
      exact raise_bound hj hP' (hpv U u).2.2
    · intro i hi' l hl
      have ht' := (triple β hβ hlo hhi).2.2.2.1
      refine hM l hl.1 C ((hmm (Set.mem_image_of_mem M hl)).trans hMm) L hL₁ β hβ hbhalf hGc hLoss hLossBound ?_
        (fun k hk => hpm k hk L hL₁ β hβ hlo hhi) (hshort L hL₁ β hβ hlo hhi)
        (fun q hq hq' => ht' q hq (hq'.trans (le_max_right _ _))) i hi'
      intro k hk; have hkl : k ≤ max (2*N) (r * (2*(m+1))) := by
        rcases hk with rfl | rfl
        · exact le_max_left _ _
        exact (Nat.mul_le_mul_right _ hl.2).trans (le_max_right _ _)
      exact (hMoments (k+1) (by omega) (Nat.succ_le_succ hkl)).2.1
  · intro β hβ hlo hhi
    have hG := hc.trans_le (hd β hβ hlo hhi).2.1; have hr' := (rows β hβ hlo hhi).2.2.2.2.2.2
    refine ⟨raise_bound hj hR hr'.1, ?_, ?_⟩
    · intro i l hil m hm f htrans hbound hsq
      exact raise_bound hj hR (hr'.2.2.2 i l hil m hm f htrans (fun B => (hbound B).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))) hsq)
    · obtain ⟨_,_,h1,h2,h3,h4,h5,h6,h7,h8⟩ := triple β hβ hlo hhi
      refine ⟨h1, fun q hq hq' => raise_bound hj hT (h2 q hq (hq'.trans (le_max_left _ _))), raise_bound hj hT h3, raise_bound hj hT h4, raise_bound hj hT h5,
        raise_bound hj hT h6, ?_, ?_, ?_⟩
      · intro f htr hbd hsq i j hij m hm n hn
        obtain ⟨ha₁,ha₂,ha₃,ha₄,ha₅⟩ := h7 f htr hbd hsq i j hij m hm n hn
        exact ⟨raise_bound hj hT ha₁, raise_bound hj hT ha₂, raise_bound hj hT ha₃, raise_bound hj hT ha₄, raise_bound hj hT ha₅⟩
      · intro i j hij s p hs hp
        obtain ⟨h₁,h₂⟩ := h8 i j hij s p hs hp
        exact ⟨raise_bound hj hT h₁, raise_bound hj hT h₂⟩
      · intro heq bound
        obtain ⟨_,_,hcyc,hdef⟩ := hi'.2.2.2.2.2 β hβ heq
        refine ⟨?_, fun n _ hn i => (hdef n hn i).2⟩
        intro q _ hq hq'
        obtain ⟨hp,hm⟩ := hcyc q hq hq'
        exact ⟨fun i => ⟨(hp i).1, (hp i).2.2⟩, hm⟩

end Z6
