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
import all Z6.Proofs.EntryEarlyAnalyticEstimatesAux
import all Z6.Proofs.MarkedFourierEnvelopeOfContraction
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
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Assembly.ChiBijection

/-!
# Early-window q-hat envelope (conditional on its inputs)

The contraction threshold outside a fixed scaled ball comes from the deletion spectrum and the
weak three-halves norm.
-/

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

-- Contraction threshold on the capped history, from the deletion spectrum and the weak norm.

set_option linter.unusedVariables false in
private theorem q_contraction {Cb c Cs Cco τ : ℝ} (hc : 0 < c) (hCs : 0 < Cs) (hτ : 0 < τ) :
    ∃ R : ℝ, 0 < R ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, 1 ≤ L → EntryEarlyG Cb L → EntryWeakThreeHalves Cb Cco L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β ≤ entryS0 L →
      Cb * entryR L ≤ flowTime L β → 1/2 ≤ (β : ℝ) → (β : ℝ) ≤ 3/2 →
      c ≤ flowV L β → entryJ L ^ (-(2:ℝ)) ≤ chiReal L β →
      0 < flowLambda L β → flowLambda L β ≤ Cs * entryJ L →
      (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1/entryJ L) ≤ flowTime L b →
        |(xiSqReal L b / xiSqReal L β) / (chiReal L b / chiReal L β) - 1| ≤ Cs * entryJ L * Real.log (1/entryJ L)) →
      ∀ θ : UnitAddTorus (Fin 6),
        let j := entryJ L; let w := torusFreqNorm θ * corrLength L β
        R ≤ w → ‖markRayleigh L β θ‖ ≤ τ := by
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
    ((small (Cv*45^2) (1/4) 1 0 (by norm_num) one_pos).and
    ((small R (1/4) 1 0 (by norm_num) one_pos).and (small 11 (1/2) 1 0 (by norm_num) one_pos))))))
  obtain ⟨La, hsmall⟩ := eventually_atTop.1 hsmall
  refine ⟨R, hR₀, La, ?_⟩
  intro L hla hL₁ hG0 hWeak β hβ hhi hmargin hbhalf hβhi hβV hgrow hlampos hlam hcompare θ j w
  obtain ⟨hMass,hδ,hE,hexp,hvar,hcap,hgap⟩ := hsmall L hla
  simp only [pow_zero, mul_one] at hδ hE hvar hcap hgap; have hv₀ : 1/16 ≤ flowV L β := by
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
  intro hr
  exact (hcontract β le_rfl (sub_le_self _ hH) hr).trans (min_le_left _ _)

-- The intermediate value theorem supplies an earlier point at a prescribed time.
private theorem marked_capped' {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {R e : ℝ} (hR : 0 < R) (he : 0 < e) (he₁ : e ≤ 1/14)
    (hT : Real.log (1 / entryJ L) ≤ flowTime L β)
    (hlocal : ∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / entryJ L) ≤ flowTime L b → 0 < (b : ℝ) ∧ 1/2 ≤ flowV L b ∧
      |xiSqReal L b / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L b))) - 1| ≤ 1/2 ∧
      eta1 L b + eta2 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (2 * entryJ L ^ (5/4 : ℝ)) ∧
      (R ≤ torusFreqNorm θ * corrLength L b → (markRayleigh L b θ).re ≤ e)) :
    let w := torusFreqNorm θ * corrLength L β
    (markedKernelHat L β θ).re ≤ 2 * ((2+2*R)^4 + 16*(Auxiliary1319.V 10 + 4/e^2)) * (1 + min w (entryJ L ^ (-(1/4) : ℝ))) ^ (-4+12*e) := by
  intro w; let A := 1+2*R; let j := entryJ L; let U := j ^ (-(1/4) : ℝ); let m := max 1 (min w U / A); let F := (Auxiliary1319.V 10 + 4/e^2) * j
  let q (b : ℝ) := flowV L b * (markedKernelHat L b.toNNReal θ).re; have hj := entryJ_pos hL; have hj₁ := (Auxiliary521.entryJ_lt_one hL).le
  have hU := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj₁ (by norm_num : (-(1/4) : ℝ) ≤ 0)
  have hA : 1 ≤ A := by unfold A; linarith
  have hm : 1 ≤ m := le_max_left _ _; have hm₀ := zero_lt_one.trans_le hm
  have hmU : m ≤ U := max_le hU ((div_le_iff₀ (by linarith)).mpr ((min_le_right _ _).trans (le_mul_of_one_le_right (by positivity) hA)))
  have htime : 2*Real.log m ≤ Real.log (1/j) := by
    have h := Real.log_le_log hm₀ hmU; rw [Real.log_rpow hj] at h; rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos hj.le hj₁]
  have hq (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) : q b ≤ 1 := by
    have h := Auxiliary1002.q_le_one hb θ (mark_residual_and_kernel_identities hL hb θ).2.2.2.2.1
    simpa only [q, Real.toNNReal_coe] using (mul_le_of_le_one_right (flowG_flowV_bounds hL hb).2.2.1.le h).trans (flowG_flowV_bounds hL hb).2.2.2
  have hB : 0 ≤ Auxiliary1319.V 10 := by simp [Auxiliary1319.V]
  have hF : 0 ≤ F := by unfold F; positivity
  have hqβ : q β ≤ Real.exp (-(2-6*e)*(2*Real.log m)) + F := by
    rcases hm.eq_or_lt with heq | hlt
    · simp only [← heq, Real.log_one, mul_zero, Real.exp_zero]; exact (hq β hβ).trans (le_add_of_nonneg_right hF)
    have hx := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    obtain ⟨y, hy, hty⟩ := Auxiliary774.exists_time hL (le_refl (0 : ℝ)) β.coe_nonneg (by simpa using hβ)
      (t := flowTime L β - 2*Real.log m) (by rw [Auxiliary774.flowTime_zero]; linarith) (by linarith [Real.log_nonneg hm])
    let b : ℝ≥0 := y.toNNReal
    have hb : b ≤ β := Real.toNNReal_le_iff_le_coe.mpr hy.2
    have htb : flowTime L b = flowTime L β - 2*Real.log m := by
      have hbc : (b : ℝ) = y := Real.coe_toNNReal y hy.1
      rw [hbc]; exact hty
    have hl (x : ℝ≥0) (hx : b ≤ x) (hx' : x ≤ β) := hlocal x hx' ((by linarith : flowTime L β - Real.log (1/j) ≤ flowTime L b).trans
        (Auxiliary269.time_mono hx (susceptibility_lt_top ((ENNReal.coe_le_coe.mpr hx').trans_lt hβ)).ne))
    rw [← show flowTime L β - flowTime L b = 2*Real.log m by linarith]
    refine Auxiliary1002.compare hL (hl b le_rfl hb).1 hb hβ hF (by linarith) (hq b ((ENNReal.coe_le_coe.mpr hb).trans_lt hβ)) ?_
    intro x hx hx'; have hsub := (ENNReal.coe_le_coe.mpr hx').trans_lt hβ
    obtain ⟨hx0, hV, hξ, hv, hr⟩ := hl x hx hx'
    have hw := Auxiliary1002.exterior (k := torusFreqNorm θ) hm₀ (by unfold torusFreqNorm; positivity) hR
      (by have hm' : m = min w U / A := max_eq_right (by by_contra! h; exact hlt.not_ge (max_le le_rfl h.le))
          have hA' : 0 < A := by linarith
          have h' := (le_div_iff₀ hA').mp hm'.le; change 2 * R * m ≤ w
          nlinarith only [h', min_le_left w U, hm])
      (by linarith [Auxiliary269.time_mono hx (susceptibility_lt_top hsub).ne]) hξ
    obtain ⟨hd, hd'⟩ := Auxiliary598.marked_damping hL hsub hx0 θ hU hB he (Auxiliary1319.vb hsub hV 10) hv (hr hw)
    refine ⟨hd, fun h => hd' (lt_of_le_of_lt ?_ h)⟩
    have hU8 : U ^ 8 = (j ^ 2)⁻¹ := by
      rw [show U = j ^ (-(1/4):ℝ) from rfl, ← Real.rpow_mul_natCast hj.le,
        show -(1/4:ℝ) * ↑(8:ℕ) = -(2:ℝ) by norm_num, Real.rpow_neg hj.le, Real.rpow_two]
    have hdj : U * j ^ (5/4:ℝ) = j := by
      rw [show U = j ^ (-(1/4):ℝ) from rfl, ← Real.rpow_add hj, show -(1/4:ℝ)+5/4 = 1 by norm_num, Real.rpow_one]
    rw [hU8, div_inv_eq_mul, mul_assoc 4, hdj, max_le_iff]; have hj2 : j^2 ≤ j := by nlinarith [mul_nonneg hj.le (sub_nonneg.mpr hj₁)]
    exact ⟨(mul_le_mul_of_nonneg_left hj2 hB).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hj.le),
      by unfold F; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hj.le⟩
  -- The exponential and the forcing floor are both bounded at the capped scale.
  have hY : 1 + min w U ≤ (1+A)*m := by linarith [(div_le_iff₀ (by linarith : 0 < A)).mp (le_max_right (1:ℝ) (min w U/A))]
  have hY₀ : 1 ≤ 1 + min w U := le_add_of_nonneg_right
    (le_min (mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg L β)) (zero_le_one.trans hU))
  have hscale : q β ≤ ((1+A)^4 + 16*(Auxiliary1319.V 10 + 4/e^2)) * (1 + min w U)^(-4+12*e) := by
    have hpow : Real.exp (-(2-6*e)*(2*Real.log m)) = m^(-4+12*e) := by rw [Real.rpow_def_of_pos hm₀]; congr 1; ring
    rw [hpow] at hqβ; have hneg : -4+12*e ≤ 0 := by linarith
    have hfloor : j ≤ 16*(1 + min w U)^(-4+12*e) := by
      have h := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1+min w U)
        (show 1+min w U ≤ 2*U by linarith [min_le_right w U]) (by norm_num : (-4:ℝ) ≤ 0)
      have hU' : (2*U)^(-4:ℝ) = j/16 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), show U = j ^ (-(1/4):ℝ) from rfl, ← Real.rpow_mul hj.le]
        norm_num [Real.rpow_neg, Real.rpow_natCast]; ring
      rw [hU'] at h
      nlinarith only [h, Real.rpow_le_rpow_of_exponent_le hY₀ (by linarith : (-4:ℝ) ≤ -4+12*e)]
    rw [add_mul]
    refine hqβ.trans (add_le_add ?_ ?_)
    · have ht := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1+min w U) hY hneg
      have hA' : 0 < 1+A := by linarith
      rw [Real.mul_rpow hA'.le hm₀.le, show -4+12*e = -(4-12*e) by ring,
        Real.rpow_neg hA'.le, ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hA' _)] at ht
      have ht' : m ^ (-4+12*e) ≤ (1+min w U)^(-4+12*e) * (1+A)^(4-12*e) := by
        simpa only [show -(4-12*e) = -4+12*e by ring] using ht
      have hcoef : (1+A)^(4-12*e) ≤ (1+A)^4 := by
        rw [← Real.rpow_natCast (1+A) 4]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hA]) (by norm_num; linarith only [he])
      exact ht'.trans ((mul_le_mul_of_nonneg_left hcoef (Real.rpow_nonneg (by linarith only [hY₀]) _)).trans_eq (mul_comm _ _))
    · unfold F; nlinarith only [mul_le_mul_of_nonneg_left hfloor (show 0 ≤ Auxiliary1319.V 10 + 4/e^2 by positivity)]
  have hV := (hlocal β le_rfl (sub_le_self _ (Real.log_nonneg (one_le_div hj |>.2 hj₁)))).2.1; have hqnon : 0 ≤ (markedKernelHat L β θ).re := by
    rw [(mark_residual_and_kernel_identities hL hβ θ).2.2.2.2.1, Complex.ofReal_re]
    rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun A => mul_nonneg (Auxiliary214.normalizedVolume_nonneg hβ A) (sq_nonneg _))]
    exact ENNReal.toReal_nonneg
  simp only [q, Real.toNNReal_coe] at hscale
  nlinarith only [hscale, mul_le_mul_of_nonneg_right hV hqnon]

private theorem base_ineq {K Cb Cb2 D T t : ℝ} (hK : 0 ≤ K) (hCb : 0 < Cb) (hCb2 : 0 < Cb2)
    (hD : 32 * (K + Cb + Cb2 + 6) ≤ D) (hlo : (1 + D) ^ 2 / 32 - K * D ≤ T) (hl : T - 2 * D ≤ t) :
    Cb * (1 + D) ≤ t ∧ Cb2 * (1 + D) ≤ t ∧ 1 ≤ t ∧ 2 * D ≤ t := by
  have hD1 : (0:ℝ) ≤ 1 + D := by nlinarith only [hD, hK, hCb, hCb2]
  have hM32 : (K + Cb + Cb2 + 6) * (1 + D) ≤ (1 + D) ^ 2 / 32 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 32 * (K + Cb + Cb2 + 6) ≤ 1 + D by linarith only [hD]) hD1]
  have h4 : (Cb + Cb2 + 4) * (1 + D) ≤ t := by nlinarith only [hM32, hlo, hl, hK]
  have p1 : 0 ≤ (Cb2 + 4) * (1 + D) := mul_nonneg (by linarith only [hCb2]) hD1
  have p2 : 0 ≤ (Cb + 4) * (1 + D) := mul_nonneg (by linarith only [hCb]) hD1
  have p3 : 0 ≤ (Cb + Cb2 + 3) * (1 + D) := mul_nonneg (by linarith only [hCb, hCb2]) hD1
  have hD0 : 0 ≤ D := by nlinarith only [hD, hK, hCb, hCb2]
  have p5 : 0 ≤ (Cb + Cb2) * (1 + D) := mul_nonneg (by linarith only [hCb, hCb2]) hD1
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [h4, p1]
  · nlinarith only [h4, p2]
  · nlinarith only [h4, p3, hD0, hD, hK, hCb, hCb2]
  · nlinarith only [h4, p5, hD0]

private theorem half_of_chi {L : ℕ} {x : ℝ≥0} (h2 : 2 ≤ chiReal L x) : (1/2 : ℝ) ≤ x := by
  by_contra! h
  have hx1 : (x : ℝ) < 1 := by linarith only [h]
  have hden : 0 < 1 - (x : ℝ) := by linarith only [hx1]
  have hχ' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (entry_walk_path_domination L x (by exact_mod_cast hx1)).2.1
  rw [← chiReal_coe, ENNReal.toReal_ofReal (inv_nonneg.mpr hden.le)] at hχ'
  have hu : (1 - (x : ℝ))⁻¹ < 2 := by rw [← one_div, div_lt_iff₀ hden]; linarith only [h]
  linarith only [hχ', hu, h2]

private theorem var_bound {L : ℕ} {C2 : ℝ} (hC2 : 0 < C2) (hL1 : 1 ≤ L)
    (hsm : 2 * C2 * (entryJ L ^ (3/4 : ℝ) * entryR L ^ 2) ≤ 1) {b : ℝ≥0}
    (h11 : eta1 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (C2 * entryJ L ^ 2))
    (h12 : eta2 L b ≤ ENNReal.ofReal (C2 * entryJ L ^ 2 * entryR L ^ 2)) :
    eta1 L b + eta2 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (2 * entryJ L ^ (5/4 : ℝ)) := by
  have hj0 : 0 < entryJ L := entryJ_pos hL1
  have hR1 : 1 ≤ entryR L := one_le_entryR hL1
  have hj2 : entryJ L ^ 2 = entryJ L ^ (5/4 : ℝ) * entryJ L ^ (3/4 : ℝ) := by
    rw [← Real.rpow_add hj0, show (5/4 : ℝ) + 3/4 = 2 by norm_num, Real.rpow_two]
  have ha : 0 < entryJ L ^ (5/4 : ℝ) := Real.rpow_pos_of_pos hj0 _
  have hb : 0 ≤ entryJ L ^ (3/4 : ℝ) := (Real.rpow_pos_of_pos hj0 _).le
  have hR2 : 1 ≤ entryR L ^ 2 := one_le_pow₀ hR1
  calc eta1 L b + eta2 L b + (⨆ θ, markVariance L b θ)
      = (eta1 L b + (⨆ θ, markVariance L b θ)) + eta2 L b := add_right_comm _ _ _
    _ ≤ ENNReal.ofReal (C2 * entryJ L ^ 2) + ENNReal.ofReal (C2 * entryJ L ^ 2 * entryR L ^ 2) :=
        add_le_add h11 h12
    _ = ENNReal.ofReal (C2 * entryJ L ^ 2 + C2 * entryJ L ^ 2 * entryR L ^ 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (2 * entryJ L ^ (5/4 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hj2]
        have h1 := mul_le_mul_of_nonneg_left hsm ha.le
        have h2 : C2 * (entryJ L ^ (5/4 : ℝ) * entryJ L ^ (3/4 : ℝ)) ≤
            C2 * (entryJ L ^ (5/4 : ℝ) * entryJ L ^ (3/4 : ℝ)) * entryR L ^ 2 :=
          le_mul_of_one_le_right (by positivity) hR2
        nlinarith only [h1, h2, ha]

private theorem ratio_half {L : ℕ} {β b : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : b ≤ β) {Cs : ℝ} (hCs : 0 < Cs) (hL1 : 1 ≤ L)
    (hsm : Cs * (entryJ L ^ (1 : ℝ) * entryR L ^ 1) ≤ 1/2)
    (hD : Real.log (1 / entryJ L) ≤ entryR L)
    (h : |(xiSqReal L b / xiSqReal L β) / (chiReal L b / chiReal L β) - 1| ≤
      Cs * entryJ L * Real.log (1 / entryJ L)) :
    |xiSqReal L b / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L b))) - 1| ≤ 1/2 := by
  have hbc : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have hex : Real.exp (-(flowTime L β - flowTime L b)) = chiReal L b / chiReal L β := by
    rw [neg_sub, Real.exp_sub, exp_flowTime (β := (b : ℝ)) (by simpa using hbc),
      exp_flowTime (β := (β : ℝ)) (by simpa using hβ)]
  rw [hex]
  rw [div_div] at h
  have hj0 : 0 < entryJ L := entryJ_pos hL1
  have h2 : Cs * entryJ L * Real.log (1 / entryJ L) ≤ 1/2 := by
    simp only [Real.rpow_one, pow_one] at hsm
    nlinarith only [hsm, mul_le_mul_of_nonneg_left hD (mul_nonneg hCs.le hj0.le)]
  exact h.trans h2

private theorem final_bound {L : ℕ} {w q C0 ς e : ℝ} (hL1 : 1 ≤ L) (he : 0 < e) (he1 : e ≤ 1/14)
    (hpow : 12 * e ≤ ς) (hC0 : 0 < C0) (hw : 0 ≤ w)
    (hq : q ≤ C0 * (1 + min w (entryJ L ^ (-(1/4) : ℝ))) ^ (-4 + 12 * e)) :
    q ≤ C0 * ((1 + w) ^ (-4 + ς) + entryJ L ^ (1 - ς)) := by
  have hj0 : 0 < entryJ L := entryJ_pos hL1
  have hj1 : entryJ L ≤ 1 := (Auxiliary521.entryJ_lt_one hL1).le
  have hw1 : 1 ≤ 1 + w := le_add_of_nonneg_right hw
  rcases le_total w (entryJ L ^ (-(1/4) : ℝ)) with h | h
  · rw [min_eq_left h] at hq
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_le hw1 (by linarith only [hpow])) (Real.rpow_nonneg hj0.le _)
  · rw [min_eq_right h] at hq
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have hU : 0 < entryJ L ^ (-(1/4) : ℝ) := Real.rpow_pos_of_pos hj0 _
    have h1 := Real.rpow_le_rpow_of_nonpos hU (le_add_of_nonneg_left zero_le_one : _ ≤ 1 + entryJ L ^ (-(1/4) : ℝ))
      (by linarith only [he1] : -4 + 12 * e ≤ 0)
    rw [← Real.rpow_mul hj0.le] at h1
    refine le_add_of_nonneg_of_le (Real.rpow_nonneg (by linarith only [hw1]) _) (h1.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_ge hj0 hj1 (by nlinarith only [hpow, he])

private theorem small_ev (K p u : ℝ) (n : ℕ) (hp : 0 < p) (hu : 0 < u) :
    ∀ᶠ L : ℕ in atTop, K * (entryJ L ^ p * entryR L ^ n) ≤ u := by
  have hlim : Tendsto (fun L : ℕ => K * (entryJ L ^ p * entryR L ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Auxiliary598.power_log_decay hp n).const_mul K
  exact hlim.eventually (ge_mem_nhds hu)

set_option linter.unusedVariables false in
theorem entry_early_window_q_envelope_of_inputs
    (h_entry_coarse_inputs_for_early_analytic_estimates :
        ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
        ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
        ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
          EntrySigmaFourthMoment Cσ L ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let H := Real.log (1 / entryJ L)
            ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
              |flowTime L β - flowTime L γ| ≤ Klook * H →
              let r := chiReal L γ / chiReal L β
              0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
              c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
              |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
              |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let j := entryJ L
          let H := Real.log (1 / j)
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          Cb * entryR L ≤ flowTime L β - Klook * H ∧
          c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
          |gRate L β| + |vRate L β| + |uRate L β| +
            |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
          lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ order →
            volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
            volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
              ENNReal.ofReal (Cmom k)) ∧
          j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
          (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
          ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
            let r := chiReal L γ / χ
            let scale := (1 - r) / (G * r * χ)
            0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
            |((β : ℝ) - γ) - scale| ≤ C * j * H * scale
    )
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
              twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q)))
    )
    (ς Klook : ℝ) (hς : 0 < ς) (hKlook : 0 ≤ Klook) :
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      ∀ θ : UnitAddTorus (Fin 6),
        (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) := by
  obtain ⟨Cb, c, Cabs, hCb, hc, hCabs, coarse⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cs, Cσ, hCs, hCσ, Lc, hLc, data⟩ := coarse 1 1 0 zero_le_one one_pos
  obtain ⟨Cb2, C2, c2, hCb2, hC2, hc2, Lv, hLv, hmain, heps, -, -, -⟩ := h_entry_coarse_early_regime_v2
  obtain ⟨Le, hLe, hε⟩ := heps (1/2) (by norm_num)
  let e := min (ς/12) (1/14)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ 1/14 := min_le_right _ _
  have hpow : 12*e ≤ ς := by have := min_le_left (ς/12) (1/14); linarith
  obtain ⟨Rc, hRc, Lq, hq⟩ := q_contraction (Cb := Cb) (c := 1/2) (Cs := Cs) (Cco := Cabs) (τ := e)
    (by norm_num) hCs he
  let C0 := 2*((2+2*Rc)^4+16*(Auxiliary1319.V 10+4/e^2))
  have hV10 : 0 ≤ Auxiliary1319.V 10 := by simp [Auxiliary1319.V]
  have hC0 : 0 < C0 := by unfold C0; positivity
  let M := Klook + Cb + Cb2 + 6
  have hM : 6 ≤ M := by unfold M; linarith
  have hevent := (small_ev Cs 1 (1/2) 1 one_pos (by norm_num)).and
    ((small_ev (2*C2) (3/4) 1 2 (by norm_num) one_pos).and
      (tendsto_log_rangeCount.eventually_ge_atTop (32*M)))
  obtain ⟨La, hLa⟩ := eventually_atTop.1 hevent
  refine ⟨C0, hC0, max (max 1 La) (max (max Lc Lv) (max Le Lq)),
    (le_max_left 1 La).trans (le_max_left _ _), ?_⟩
  intro L hL β hβ hlo hhi j w θ
  simp only [max_le_iff] at hL
  obtain ⟨⟨hL1, hLa'⟩, ⟨hLc', hLv'⟩, hLe', hLq'⟩ := hL
  obtain ⟨hsm1, hsm2, hDlarge⟩ := hLa L hLa'
  obtain ⟨hEG, -, hWeak, -, hpair, hlate⟩ := data L hLc'
  obtain ⟨-, -, -, hv2⟩ := hmain L hLv'
  have hε' := hε L hLe'
  have hDdef : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [one_div]; unfold entryJ; rw [inv_inv]
  set D := Real.log (rangeCount L) with hD
  rw [hDdef] at hlo
  have hR : entryR L = 1 + D := entryR_eq L
  have hS0 : entryS0 L = (1 + D) ^ 2 := entryS0_eq L
  have hj0 : 0 < entryJ L := entryJ_pos hL1
  have hj1 : entryJ L ≤ 1 := (Auxiliary521.entryJ_lt_one hL1).le
  have hD1 : 6 * 32 ≤ D := by linarith
  have hDpos : 0 ≤ D := by linarith
  rw [hS0] at hlo
  have hD32 : 32 * (Klook + Cb + Cb2 + 6) ≤ D := by
    have := hDlarge; simp only [M] at this; linarith only [this]
  have hD1 : 1 ≤ D := by nlinarith only [hD32, hKlook, hCb, hCb2]
  have hbase : ∀ x : ℝ≥0, x ≤ β → flowTime L β - 2 * D ≤ flowTime L x →
      Cb * entryR L ≤ flowTime L x ∧ Cb2 * entryR L ≤ flowTime L x ∧ 1 ≤ flowTime L x ∧
        2 * D ≤ flowTime L x := by
    intro x hx hl
    rw [hR]
    exact base_ineq hKlook hCb hCb2 hD32 hlo hl
  have hsub : ∀ x : ℝ≥0, x ≤ β → (x : ℝ≥0∞) < criticalIntensity L :=
    fun x hx => (ENNReal.coe_le_coe.mpr hx).trans_lt hβ
  have hxT : ∀ x : ℝ≥0, x ≤ β → flowTime L x ≤ flowTime L β :=
    fun x hx => Auxiliary269.time_mono hx (susceptibility_lt_top hβ).ne
  have hchi : ∀ x : ℝ≥0, x ≤ β → Real.exp (flowTime L x) = chiReal L x :=
    fun x hx => exp_flowTime (β := (x : ℝ)) (by simpa using hsub x hx)
  have hs0 : 0 ≤ entryS0 L := by rw [hS0]; positivity
  have hβ32 : (β : ℝ) ≤ 3/2 := by
    by_cases hs : entryS0 L / 32 ≤ flowTime L β
    · obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hlate β hβ hs hhi
      exact h
    · replace hs := not_le.mp hs
      obtain ⟨-, -, himg⟩ := chi_bijection hL1
      have hmem : entryS0 L / 32 ∈ flowTime L ''
          {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
        rw [himg]; exact Set.mem_Ici.mpr (by linarith only [hs0])
      obtain ⟨y, ⟨hy0, hyc⟩, hty⟩ := hmem
      have hyN : ((y.toNNReal : ℝ≥0) : ℝ) = y := Real.coe_toNNReal y hy0
      have hycrit : ((y.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := hyc
      have htyN : flowTime L ((y.toNNReal : ℝ≥0) : ℝ) = entryS0 L / 32 := by rw [hyN]; exact hty
      have hβy : β ≤ y.toNNReal := by
        by_contra hlt
        replace hlt := not_le.mp hlt
        have := Auxiliary269.time_mono hlt.le (susceptibility_lt_top hβ).ne
        linarith only [this, htyN, hs]
      obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hlate y.toNNReal hycrit htyN.ge
        (by linarith only [htyN, hs0])
      exact (NNReal.coe_le_coe.mpr hβy).trans h
  have hlam : ∀ x : ℝ≥0, x ≤ β → flowTime L β - 2 * D ≤ flowTime L x →
      0 < flowLambda L x ∧ flowLambda L x ≤ Cs * entryJ L := by
    intro x hx hl
    obtain ⟨h1, -, -, -⟩ := hbase x hx hl
    have hxs : flowTime L x ≤ entryS0 L := (hxT x hx).trans hhi
    have := hpair x (hsub x hx) h1 hxs x (hsub x hx) h1 hxs
      (by rw [sub_self, abs_zero, one_mul, hDdef]; exact hDpos)
    exact ⟨lt_of_lt_of_le (mul_pos hc hj0) this.2.2.2.2.1, this.2.2.2.2.2.1⟩
  have hrat : ∀ x y : ℝ≥0, y ≤ x → x ≤ β → flowTime L β - 2 * D ≤ flowTime L y →
      flowTime L x - Real.log (1 / entryJ L) ≤ flowTime L y →
      |(xiSqReal L y / xiSqReal L x) / (chiReal L y / chiReal L x) - 1| ≤
        Cs * entryJ L * Real.log (1 / entryJ L) := by
    intro x y hyx hx hly hlook
    have hy : y ≤ β := hyx.trans hx
    have hmono : flowTime L y ≤ flowTime L x :=
      Auxiliary269.time_mono hyx (susceptibility_lt_top (hsub x hx)).ne
    have hlx : flowTime L β - 2 * D ≤ flowTime L x := hly.trans hmono
    obtain ⟨hx1, -, -, -⟩ := hbase x hx hlx
    obtain ⟨hy1, -, -, -⟩ := hbase y hy hly
    have := hpair x (hsub x hx) hx1 ((hxT x hx).trans hhi) y (hsub y hy) hy1 ((hxT y hy).trans hhi)
      (by rw [abs_of_nonneg (sub_nonneg.mpr hmono), one_mul]; linarith only [hlook])
    exact this.2.2.2.2.2.2.1
  have hlogj : Real.log (entryJ L) = -D := by
    rw [hD]; unfold entryJ; rw [Real.log_inv]
  have hlocal : ∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / entryJ L) ≤ flowTime L b →
      0 < (b : ℝ) ∧ 1/2 ≤ flowV L b ∧
      |xiSqReal L b / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L b))) - 1| ≤ 1/2 ∧
      eta1 L b + eta2 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (2 * entryJ L ^ (5/4 : ℝ)) ∧
      (Rc ≤ torusFreqNorm θ * corrLength L b → (markRayleigh L b θ).re ≤ e) := by
    intro b hb hl0
    have hl : flowTime L β - D ≤ flowTime L b := by rw [← hDdef]; exact hl0
    have hl2 : flowTime L β - 2 * D ≤ flowTime L b := by linarith only [hl, hDpos]
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hbase b hb hl2
    have hbs : flowTime L b ≤ entryS0 L := (hxT b hb).trans hhi
    have hchib : 2 ≤ chiReal L b := by
      rw [← hchi b hb]
      have := Real.add_one_le_exp (flowTime L b)
      linarith only [this, hb3, hD1]
    have hhalf : (1/2 : ℝ) ≤ b := half_of_chi hchib
    have hV : 1/2 ≤ flowV L b := by
      have h := hε' b (hsub b hb) hb2 hbs
      have h1 := abs_nonneg (flowG L b - 1)
      have h2 := abs_nonneg (flowS L b / entryQJ L - 1)
      have h3 : |flowV L b - 1| ≤ 1/2 := by linarith only [h, h1, h2]
      linarith only [(abs_le.mp h3).1]
    have hlb := hlam b hb hl2
    refine ⟨by linarith only [hhalf], hV, ?_, ?_, ?_⟩
    · refine ratio_half hβ hb hCs hL1 hsm1 (by rw [hDdef, hR]; linarith only [hDpos]) ?_
      exact hrat β b hb le_rfl hl2 hl0
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, -, -⟩ := hv2 b (hsub b hb) hb2 hbs
      exact var_bound hC2 hL1 hsm2 h11 h12
    · intro hRw
      have hcmp : ∀ b' : ℝ≥0, b' ≤ b → flowTime L b - Real.log (1 / entryJ L) ≤ flowTime L b' →
          |(xiSqReal L b' / xiSqReal L b) / (chiReal L b' / chiReal L b) - 1| ≤
            Cs * entryJ L * Real.log (1 / entryJ L) := by
        intro b' hb' hlook
        refine hrat b b' hb' hb ?_ hlook
        linarith only [hl, hlook, hDdef]
      have hchij : entryJ L ^ (-(2 : ℝ)) ≤ chiReal L b := by
        rw [← hchi b hb, Real.rpow_def_of_pos hj0, hlogj]
        exact Real.exp_le_exp.mpr (by linarith only [hb4])
      have := hq L hLq' hL1 hEG hWeak b (hsub b hb) hbs hb1 hhalf
        ((NNReal.coe_le_coe.mpr hb).trans hβ32) hV hchij hlb.1 hlb.2 hcmp θ hRw
      exact (Complex.re_le_norm _).trans this
  have hT : Real.log (1 / entryJ L) ≤ flowTime L β := by
    obtain ⟨-, -, -, h4⟩ := hbase β le_rfl (by linarith only [hDpos])
    rw [hDdef]; linarith only [h4, hD1]
  have hmc := marked_capped' hL1 hβ θ hRc he he₁ hT hlocal
  exact final_bound hL1 he he₁ hpow hC0
    (mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg L β)) hmc

end Z6
