module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.ChiBijection
import Z6.Evolution.DeficitPositivity
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.EntryCalibratedScalarForcingsAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.PathDeficitsLeClosingCycle
import Z6.Proofs.RankOnePathDeficitLossIdentities

/-!
# Calibration of the scalar forcings on the entry interval

The rank-one loss identities give the volume and spatial calibration in the cycle unit; the
centered remainders use the early-time bounds.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped RealInnerProductSpace

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Wave := EuclideanSpace ℝ (Fin 6)

private theorem fourier_curvature {f : Site → ℝ} {F : Wave → ℂ} (hf : ∀ z, 0 ≤ f z)
    (hm : Summable f) (hs : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * f z))
    (hF : ∀ k, F k = ∑' z, (f z : ℂ) * F16.latticePhase k z) :
    ContDiffAt ℝ 2 F 0 ∧
      -(Laplacian.laplacian F 0).re = ∑' z, ‖latticeEuclid z‖ ^ 2 * f z := by
  let μ : Measure Wave := Measure.sum fun z => ENNReal.ofReal (f z) • Measure.dirac (latticeEuclid z)
  have hmass : μ univ < ⊤ := by
    simp only [μ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hm]
    exact ENNReal.ofReal_lt_top
  have hmoment : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∑' z, ‖latticeEuclid z‖ ^ 2 * f z) := by
    simp only [μ, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
    simp_rw [mul_comm (ENNReal.ofReal (f _)), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (sq_nonneg _) (hf z)) hs).symm
  have hchar : F = charFun μ := by
    let : IsFiniteMeasure μ := ⟨hmass⟩
    funext k
    rw [hF, charFun_apply]
    unfold μ
    rw [integral_sum_measure]
    · refine tsum_congr fun z => ?_
      rw [integral_smul_measure, integral_dirac, Complex.real_smul, real_inner_comm,
        ENNReal.toReal_ofReal (hf z), F16.latticePhase, mul_comm Complex.I]
    · refine (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      simp
  obtain ⟨hC, hΔ⟩ := Auxiliary574.curvature hmass (hmoment ▸ ENNReal.ofReal_lt_top)
  rw [hchar, hΔ, hmoment, ENNReal.toReal_ofReal (tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hf z))]
  exact ⟨hC, rfl⟩

private theorem displacement_curvature {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hP : lossP L β < ⊤)
    (hR₂ : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z))
    (hC : ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0)
    (hH : ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0) :
    (∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
        (cycleUnitU L β 2 * xiSqReal L β) =
      spatialCycleCoeff L β 2 1 + 2 * spatialPathDeficitCoeff L β 1 := by
  have hR₀ (z : Site) : 0 ≤ lossRDisp L β z :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) (Auxiliary47.lossQDisp_nonneg L β z))
  have hPsum := ENNReal.summable_toReal ((Auxiliary47.lossPDisp_mass hβ) ▸ hP.ne)
  have hQ := (Auxiliary47.lossQDisp_summable_and_mass hL hβ).1
  have hR : Summable (lossRDisp L β) := hPsum.add (hQ.mul_left 2)
  let H := phasedPathDeficit L β 1
  let C := phasedCycleSum L β 2 1
  have hFourier (k : Wave) : (C + (2 : ℂ) • H) k =
      ∑' z, (lossRDisp L β z : ℂ) * F16.latticePhase k z :=
    (rank_one_path_deficit_loss_identities L β hβ k).2.2.2.2.2.2.2.2.symm
  have hMoment := (fourier_curvature hR₀ hR hR₂ hFourier).2
  have h2H : ContDiffAt ℝ 2 ((2 : ℂ) • H) 0 := by
    change ContDiffAt ℝ 2 (fun k => (2 : ℂ) • H k) 0
    exact hH.const_smul (2 : ℂ)
  rw [hC.laplacian_add h2H, InnerProductSpace.laplacian_smul (2 : ℂ) hH] at hMoment
  rw [← hMoment]
  have hre (w : ℂ) : ((2 : ℂ) • w).re = 2 * w.re := by
    norm_num [smul_eq_mul, Complex.mul_re]
  simp only [spatialCycleCoeff, spatialPathDeficitCoeff, Complex.add_re, hre]
  ring

private theorem second_bias_variance_nonneg {L : ℕ} {β : ℝ≥0}
    (f : Finset Site → ℝ) : 0 ≤ secondBiasedVar L β f := by
  unfold secondBiasedVar secondBiasedMean clusterAverageReal
  refine div_nonneg (integral_nonneg fun ω =>
    div_nonneg (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _) ?_) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  unfold finLift
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private theorem forcing_error {f e a k lam E A : ℝ}
    (hf : f = e - lam * a) (hLam : 0 ≤ lam) (he : |e| ≤ E * lam) (ha : |a - k| ≤ A) :
    |f + k * lam| ≤ (E + A) * lam := by
  rw [hf, show e - lam * a + k * lam = e - lam * (a - k) by ring]
  calc
    _ ≤ |e| + |lam * (a - k)| := abs_sub _ _
    _ ≤ E * lam + lam * A := by
      rw [abs_mul, abs_of_nonneg hLam]
      exact add_le_add he (mul_le_mul_of_nonneg_left ha hLam)
    _ = _ := by ring

private theorem entry_coupling_lower :
    ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      c * entryJ L ≤ flowLambda L β := by
  obtain ⟨D, hD, hwalk⟩ := Auxiliary1343.walk_data
  let W := max D (6 * (6 * (16 * (D + 1))) ^ 2 * 24)
  have hW : 0 < W := zero_lt_one.trans_le (hD.trans (le_max_left _ _))
  obtain ⟨C, ell, hC, hell, hsquare⟩ := Auxiliary1343.square_from_profile hW
  let A := 2 * C + W + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hAC : 2 * C < A := by dsimp only [A]; linarith
  have hAW : W ≤ A := by dsimp only [A]; linarith
  obtain ⟨K, hAK, hdata⟩ := Auxiliary1343.scale_data hA
  have hK : 0 < K := hA.trans_le hAK
  let E := (4 * (1 + K) * K + K) / (9 / 10)
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨_, cq, Cq, hcq, hCq, hq⟩ := entry_parameters
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hwalk.and (Auxiliary1343.small_parameters hK hE hell))
  refine ⟨continuumC4 / (512 * Cq), by unfold continuumC4; positivity, L₀, ?_⟩
  intro L hL β hb htβ htEnd
  obtain ⟨⟨hL₁, walk⟩, hJs, hEs, hEl, hEt⟩ := hL₀ L hL
  have hj := entryJ_pos hL₁
  have hLreal : (1 : ℝ) ≤ L := by exact_mod_cast hL₁
  have hq₀ : 0 < entryQJ L := (by positivity : 0 < cq * (L : ℝ) ^ 2).trans_le (hq L hL₁).1
  let e := Auxiliary1343.walkEnd L
  have hec := (walk.bounds e le_rfl).1
  have he₀ : 0 < e := (by norm_num : (0 : ℝ≥0) < 1 / 2).trans_le walk.half
  have heEnd := walk.time_end.trans_le (show entryS0 L / 8 ≤ entryS0 L by
    unfold entryS0; nlinarith [sq_nonneg (entryR L)])
  have hmonoχ := (chi_bijection hL₁).1
  have hχle (x y : ℝ≥0) (hx : (x : ℝ≥0∞) < criticalIntensity L)
      (hy : (y : ℝ≥0∞) < criticalIntensity L) :
      chiReal L x ≤ chiReal L y ↔ x ≤ y := by
    rw [← NNReal.coe_le_coe]
    exact hmonoχ.le_iff_le ⟨x.coe_nonneg, Auxiliary1343.crit hx⟩ ⟨y.coe_nonneg, Auxiliary1343.crit hy⟩
  have htle (x y : ℝ≥0) (hx : (x : ℝ≥0∞) < criticalIntensity L)
      (hy : (y : ℝ≥0∞) < criticalIntensity L) :
      flowTime L x ≤ flowTime L y ↔ x ≤ y := by
    unfold flowTime
    rw [Real.log_le_log_iff (chiReal_pos (Auxiliary1343.crit hx)) (chiReal_pos (Auxiliary1343.crit hy))]
    exact hχle x y hx hy
  have improve (b : ℝ≥0) (hbc : (b : ℝ≥0∞) < criticalIntensity L) (heb : e ≤ b)
      (hbTime : flowTime L b ≤ entryS0 L) (hgood : ∀ x, e < x → x ≤ b → Auxiliary1343.good L A x) :
      9 / 10 < flowG L b ∧ |flowS L b / entryQJ L - b| < 1 / 4 ∧
        Auxiliary1343.squareHeight L b < ENNReal.ofReal (A * entryJ L * chiReal L b) := by
    have hxcrit (x : ℝ≥0) (hx : x ≤ b) := (ENNReal.coe_le_coe.mpr hx).trans_lt hbc
    have hxTime (x : ℝ≥0) (hx : x ≤ b) := ((htle x b (hxcrit x hx) hbc).2 hx).trans hbTime
    have walkMom (x : ℝ≥0) (hx : x ≤ e) :
        9 / 10 ≤ flowG L x ∧ Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x z) ∧
        twoPointMoment L x 4 ≤ D * (entryQJ L * chiReal L x) ^ 2 :=
      ⟨(walk.bounds x hx).2.1, (walk.bounds x hx).2.2.1, (walk.bounds x hx).2.2.2.1⟩
    have past (x : ℝ≥0) (hx : x ≤ b) :
        9 / 10 ≤ flowG L x ∧ Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x z) ∧
        twoPointMoment L x 4 ≤ W * (entryQJ L * chiReal L x) ^ 2 ∧
        Auxiliary1343.squareHeight L x ≤ ENNReal.ofReal (A * entryJ L * chiReal L x) := by
      rcases le_or_gt x e with hw | he
      · obtain ⟨_, hG, hs, hm, hK4⟩ := walk.bounds x hw
        have hDA : D ≤ A := (le_max_left _ _).trans hAW
        exact ⟨hG, hs, hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
          hK4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hDA hj.le) (chiReal_pos (Auxiliary1343.crit (hxcrit x hx))).le))⟩
      · obtain ⟨hG, _, hK4⟩ := hgood x he hx
        obtain ⟨hs, hm⟩ := Auxiliary1343.stopped_moments hL₁ (hxcrit x hx) hD walkMom
          (fun y hy hyx => hgood y hy (hyx.trans hx))
        exact ⟨hG, hs, hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)), hK4⟩
    have data (x : ℝ≥0) (hx : x ≤ b) : Auxiliary1343.ScaleData L x K :=
      hdata L hL₁ x (hxcrit x hx) (fun y hy => by
        obtain ⟨hg, hs, hm, h4⟩ := past y (hy.trans hx)
        exact ⟨hg, hs, hm.trans (by gcongr), h4⟩)
    have hS (x : ℝ≥0) (hx : x ≤ b) : |flowS L x / entryQJ L - x| < 1 / 4 := by
      apply Auxiliary1343.spatial_stop hL₁ (hxcrit x hx) hK _ (fun y hy => ?_)
      · have ht : 0 ≤ 1 + flowTime L x := by linarith [flowTime_nonneg (Auxiliary1343.crit (hxcrit x hx))]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (by linarith [hxTime x hx]) 2)
          (show 0 ≤ E * entryJ L by positivity)).trans_lt hEs
      · have hy' := hy.trans hx
        obtain ⟨hg, hs, hm, _⟩ := past y hy'
        exact ⟨data y hy', hg, hs, hm.trans (by gcongr; exact hAW.trans hAK)⟩
    have hKsmall (x : ℝ≥0) (hx : x ≤ b) : K * entryJ L * (1 + flowTime L x) < 1 / 10 :=
      (mul_le_mul_of_nonneg_left (by linarith [hxTime x hx]) (mul_nonneg hK.le hj.le)).trans_lt hJs
    have hΦ (x : ℝ≥0) (hx : x ≤ b) (θ : UnitAddTorus (Fin 6)) :
        0 < phi L x θ ∧ (markRayleigh L x θ).re - 1 ≤
          -1 + phi L x θ + 8 * K * entryJ L * (1 + entryS0 L) := by
      have h4 := (past x hx).2.2.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAK hj.le) (chiReal_pos (Auxiliary1343.crit (hxcrit x hx))).le))
      obtain ⟨hp, hr⟩ := Auxiliary1343.rayleigh_stop hL₁ (hxcrit x hx) hK (data x hx) h4
        ((hKsmall x hx).le.trans (by norm_num)) θ
      exact ⟨hp, hr.trans (by gcongr; exact hxTime x hx)⟩
    have hG : 9 / 10 < flowG L b := by
      have hd := data b le_rfl
      have ht : 0 ≤ K * entryJ L * (1 + flowTime L b) := by
        have := flowTime_nonneg (Auxiliary1343.crit hbc)
        positivity
      have h := ENNReal.toReal_le_of_le_ofReal ht ((le_iSup _ (0 : Fin 6 → ℤ)).trans hd.triangle)
      linarith only [hd.G_defect, h, hKsmall b le_rfl]
    have hχb := chiReal_pos (Auxiliary1343.crit hbc)
    have hbRχ := walk.chi_end.trans ((hχle e b hec hbc).2 heb)
    have hErr : 0 ≤ 8 * K * entryJ L * (1 + entryS0 L) :=
      mul_nonneg (by positivity) (add_nonneg zero_le_one (sq_nonneg (entryR L)))
    have hs := hsquare L hL₁ b hbc (walk.half.trans heb) walk.chi_half hbRχ
      (8 * K * entryJ L * (1 + entryS0 L)) hErr hEl ((mul_le_mul_of_nonneg_left hbTime hErr).trans hEt)
      (fun x hx => ?_) (fun x hx θ => hΦ x hx.2 θ)
    · refine ⟨hG, hS b le_rfl, hs.trans_lt ?_⟩
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (by nlinarith only [mul_lt_mul_of_pos_right hAC (mul_pos hj hχb)])
    · have h := (abs_lt.mp (hS x hx.2)).1
      have hhalf : (1 / 2 : ℝ) ≤ x := by exact_mod_cast hx.1
      have hs' : 1 / 4 ≤ flowS L x / entryQJ L := by linarith
      have hc := chiReal_pos (Auxiliary1343.crit (hxcrit x hx.2))
      have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hq₀).1 hs') hc.le
      rw [flowS, div_mul_cancel₀ _ hc.ne'] at hh
      exact ⟨by linarith, (past x hx.2).2.2.1⟩
  have hetβ := walk.time_end.le.trans htβ
  have heβ := (htle e β hec hb).1 hetβ
  exact Auxiliary1343.from_scales hL₁ hb (by exact_mod_cast walk.half.trans heβ)
    (Auxiliary1343.close_stops hL₁ hec he₀ heEnd improve β hb hetβ htEnd) hCq (hq L hL₁).2.2.2

private theorem window_thresholds {Cb C c δ : ℝ} (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop,
      Cb * entryR L ≤ entryS0 L / 8 ∧
      C * entryJ L ^ 2 ≤ δ * (c * entryJ L) ∧
      C * entryJ L ^ 2 * entryR L ≤ δ * (c * entryJ L) ∧
      C * entryJ L ^ (4 / 3 : ℝ) ≤ δ * (c * entryJ L) := by
  have hp : Tendsto (fun L : ℕ => C * entryJ L ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto
      |>.comp Auxiliary603.tendsto_entryJ
    have hzero : (0 : ℝ) ^ (1 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simpa only [Function.comp_apply, hzero, mul_zero] using h.const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_atTop.1 Auxiliary603.tendsto_entryR) (8 * Cb),
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four C).eventually (gt_mem_nhds (mul_pos hδ hc)),
    hp.eventually (gt_mem_nhds (mul_pos hδ hc))] with L hL hR hsmall hpow
  have hj := entryJ_pos hL
  have hR₁ := one_le_entryR hL
  have hR₄ : entryR L ≤ entryR L ^ 4 := by
    simpa using (pow_le_pow_right₀ hR₁ (show 1 ≤ 4 by decide))
  have hprod : C * (entryJ L * entryR L) ≤ δ * c :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR₄ hj.le) hC.le).trans hsmall.le
  have hprod' : C * entryJ L ≤ δ * c :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hj.le hR₁) hC.le).trans hprod
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [entryS0, le_div_iff₀ (by norm_num)]
    calc
      Cb * entryR L * 8 = (8 * Cb) * entryR L := by ring
      _ ≤ entryR L ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hR (by positivity)
  · convert mul_le_mul_of_nonneg_right hprod' hj.le using 1 <;> ring
  · convert mul_le_mul_of_nonneg_right hprod hj.le using 1 <;> ring
  · calc
      C * entryJ L ^ (4 / 3 : ℝ) = (C * entryJ L ^ (1 / 3 : ℝ)) * entryJ L := by
        rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hj, Real.rpow_one, mul_assoc]
      _ ≤ δ * (c * entryJ L) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow.le hj.le

set_option linter.unusedVariables false in
/-- The forcings have the exact derivative normalizations of base:forcings, and their errors are
measured against the actual λ. -/
theorem entry_calibrated_scalar_forcings_of_inputs_v2
    (h_entry_apply_coarse_history_calibration :
    ∃ Cboundary > (0 : ℝ),
    ∀ (n₀ rankMax : ℕ) (ε ν : ℝ), 1 ≤ n₀ → 0 < ε → 0 < ν →
    ∃ N : ℕ, max 2701 (n₀ + 1) ≤ N ∧ Odd N ∧ Cboundary / N ≤ ε / 3 ∧
    ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ order : ℕ, 1 ≤ order →
    ∃ K₁ K C : ℝ, 0 < K₁ ∧ K₁ ≤ K ∧ 0 < C ∧
    ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryS0 L / 16
      let aStar := a + K₁ * H
      let finalStart := a + K * H
      let ranks := max rankMax (N + 3)
      0 < j ∧ j < j₀ ∧ 1 + entryS0 L ≤ j⁻¹ ∧ finalStart ≤ entryS0 L / 8 ∧
      EntryFixedRank Cboundary ranks ν γ c order C L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        aStar ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        F20b.EarlyTopRank ranks γ c C L β ∧ F20b.EarlyCycleSystem ranks ν c order C L β ∧
        F20b.EarlyLossSystem Cboundary ranks ν c order C L β ∧
        ∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
          let Θ := C * j ^ c + C * Real.exp (-(flowTime L β - aStar) / 2) * j ^ (-C)
          |normalizedPathDeficit L β n - cycleConst (n + 1)| +
          |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
          |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
          |spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤
            Cboundary / N + Θ) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      finalStart ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ n₀ + 2 →
        (∀ i : Fin q, i ≠ 0 →
          cycleSum L β q (markVector [0, i]) < ⊤ ∧
          |normalizedCycleSum L β q (markVector [0, i]) - cycleConst q| ≤ ε ∧
          |spatialCycleCoeff L β q i - spatialCycleConst q i.val| ≤ ε) ∧
        (∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
          let target := if Function.Injective m then threeMarkConstDistinct q else threeMarkConstDoubled q
          cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L β q (markVector (List.ofFn m)) - target| ≤ ε) ∧
        (2700 ≤ q → Even q →
          cycleSum L β q (markVector [0, 0]) < ⊤ ∧
          |normalizedCycleSum L β q (markVector [0, 0]) - (cycleConst (q - 1) + 2 * cycleConst q)| ≤ ε ∧
          ∀ i : Fin q, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
            let f (p : EuclideanSpace ℝ (Fin 6)) := profilePsi p ^ (q - i.val + 1) *
              profilePsi (p + w) ^ (i.val + 1)
            Integrable f omegaMeasure ∧
            ‖phasedCycleSum L β q i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β q : ℂ) -
              (profilePsi w ^ 2 * ∫ p, f p ∂omegaMeasure : ℝ)‖ ≤ ε)) ∧
      (∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
        |normalizedPathDeficit L β n - cycleConst (n + 1)| +
        |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
        |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
        |spatialPathDeficitCoeff L β n -
          (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤ ε) ∧
      let U := cycleUnitU L β 2
      let ζ := zetaReal L β
      0 < U ∧ 0 < ζ ∧ lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧ ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
      |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
        |(lossP2 L β).toReal / (U * ζ) - 3 / 2| +
        |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
        |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| ≤ ε ∧
      |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| ≤ ε)
    (h_entry_centered_forcing_is_negligible :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let D₁ := finLift (attachRate L β 1)
      let D₂ := finLift (attachRate L β 2)
      let Z := normalizedVolume L β
      let var := secondBiasedVar L β (attachRate L β 1)
      let cov := vbCov L β (attachRate L β 1) (attachRate L β 2)
      let G := flowG L β
      let χ := chiReal L β
      let ξ2 := xiSqReal L β
      let gammaTerm := finLift fun A =>
        ((attachMoment L β A 1).toReal - G * χ * A.card) *
          ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2
      let Γ := 4 * clusterAverageReal L β gammaTerm
      let j := entryJ L
      eta1 L β < ⊤ ∧ eta2 L β < ⊤ ∧
      volumeMoment L β 2 < ⊤ ∧ 0 < zetaReal L β ∧
      Integrable (fun p => Z p.1 * (D₁ p.1 - 1) ^ 2) (rootedLaw L β) ∧
      Integrable (fun p => (D₁ p.1 - volumeBiasedReal L β D₁) *
        (D₂ p.1 - volumeBiasedReal L β D₂)) (rootedLaw L β) ∧
      0 < G ∧ 0 < χ ∧ spatialSecondMoment L β < ⊤ ∧ 0 < ξ2 ∧
      Integrable (fun ω => gammaTerm (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      var + |cov| ≤ C * j ^ 2 * entryR L ∧
      |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * j ^ (4 / 3 : ℝ) ∧
      2 * (eta1 L β).toReal ≤ C * j ^ 2)
    (h_exact_forcing_identities :
    ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
      lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      gRate L β = 2 * (eta1 L β).toReal -
        ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
          boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2 =
        6 * secondBiasedVar L β (attachRate L β 1) +
          6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
          (3 * (lossP2 L β).toReal +
              6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      Integrable (fun ω => finLift (fun A =>
          ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
              ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
      derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
        (4 * clusterAverageReal L β (finLift fun A =>
              ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                  ((attachSecondMoment L β A).toReal -
                    flowG L β * chiReal L β * clusterInertia A) -
                ‖attachFirstMoment L β A‖ ^ 2) -
            ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
          (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β))) :
    ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let χ := chiReal L β
      let G := flowG L β
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
      let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
        (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
      volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
      0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      let lam := flowLambda L β
      0 < lam ∧
      |gRate L β + 3 * lam| + |FV + 15 * lam| + |FS + 13 / 2 * lam| ≤ ε * lam := by
  intro ε hε
  obtain ⟨Cb, C, hCb, hC, Lc, _, hcenter⟩ := h_entry_centered_forcing_is_negligible
  obtain ⟨Cboundary, _, hcal⟩ := h_entry_apply_coarse_history_calibration
  obtain ⟨N, _, _, _, γ₀, hγ₀, hcalγ⟩ :=
    hcal 1 2 (ε / 64) 1 (by decide) (by positivity) one_pos
  obtain ⟨c, _, hcal⟩ := hcalγ γ₀ hγ₀ le_rfl
  obtain ⟨K₁, K, Ccal, _, _, _, j₀, _, Lcal, _, hcal⟩ := hcal 1 (by decide)
  let δ := ε / 64
  have hδ : 0 < δ := by positivity
  obtain ⟨cLam, hcLam, LLam, hlower⟩ := entry_coupling_lower
  obtain ⟨Lt, ht⟩ := eventually_atTop.1 (window_thresholds (Cb := Cb) hC hcLam hδ)
  refine ⟨max 1 (max Lc (max Lcal (max LLam Lt))), le_max_left _ _, ?_⟩
  intro L hL β hβ hstart hend
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLc : Lc ≤ L := le_trans (by omega) hL
  have hLcal : Lcal ≤ L := le_trans (by omega) hL
  have hLLam : LLam ≤ L := le_trans (by omega) hL
  have hLt : Lt ≤ L := le_trans (by omega) hL
  obtain ⟨htime, hη, hV, hS⟩ := ht L hLt
  have hβ0 : 0 < β := by
    by_contra! h
    have hz : β = 0 := nonpos_iff_eq_zero.mp h
    have hs : 0 < entryS0 L / 8 := by
      unfold entryS0
      have := one_le_entryR hL₁
      positivity
    simp only [hz, NNReal.coe_zero, Auxiliary745.flowTime_zero] at hstart
    exact (not_le_of_gt hs) hstart
  obtain ⟨_, _, _, hζ, _, _, hG, hχ, hsfin, hξ, _, hvar, hgamma, heta⟩ :=
    hcenter L hLc β hβ (htime.trans hstart) hend
  obtain ⟨_, _, _, hfinal, _, _, hcal⟩ := hcal L hLcal
  obtain ⟨_, _, hU, _, hPfin, _, hCd, hHd, hscalar, hspatial⟩ :=
    hcal β hβ (hfinal.trans hstart) hend
  obtain ⟨⟨_, _, _, _, hg⟩, ⟨hmDiff, hmDeriv, _, _, hfV⟩, hsDiff, hsDeriv, _, hsum, hfS⟩ :=
    h_exact_forcing_identities L hL₁ β hβ0 hβ
  obtain ⟨_, _, _, _, _, _, hmarked, _, _⟩ := rank_one_path_deficit_loss_identities L β hβ 0
  have hcurv := displacement_curvature hL₁ hβ hPfin hsum hCd hHd
  have hbeta : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hmfin := volumeSecondMoment_lt_top hβ
  have hmpos : 0 < (volumeSecondMoment L β).toReal := by
    have hp := mul_pos hζ hχ
    simpa [zetaReal, div_mul_cancel₀ _ hχ.ne'] using hp
  have hspos : 0 < (spatialSecondMoment L β).toReal :=
    ENNReal.toReal_pos (spatialSecondMoment_pos hL₁ hβ0).ne' hsfin.ne
  have hlam := flowLambda_pos hL₁ (by exact_mod_cast hβ0) hbeta
  refine ⟨hmfin, hsfin, hG, hχ, ?_, ?_, hmDiff, hsDiff, hmDeriv, hsDeriv, hlam, ?_⟩
  · simpa only [Real.toNNReal_coe] using hmpos
  · simpa only [Real.toNNReal_coe] using hspos
  let U := cycleUnitU L β 2
  let D := flowG L β ^ 2 * chiReal L β ^ 3
  let lam := flowLambda L β
  let z := zetaReal L β
  let xi := xiSqReal L β
  let v := secondBiasedVar L β (attachRate L β 1)
  let cov := vbCov L β (attachRate L β 1) (attachRate L β 2)
  let gamma := 4 * clusterAverageReal L β (finLift fun A =>
    ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
      ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
        ‖attachFirstMoment L β A‖ ^ 2)
  let p := (lossP L β).toReal / U
  let q := lossQ L β / U
  let p₂ := (lossP2 L β).toReal / (U * z)
  let a := normalizedMarkedPathDeficit L β 1 0
  let k := normalizedSecondMomentPathDeficit L β 1
  let sC := spatialCycleCoeff L β 2 1
  let sH := spatialPathDeficitCoeff L β 1
  have hUeq : U = D * lam := by unfold U D lam cycleUnitU; ring
  have hD : 0 < D := by dsimp [D]; positivity
  have hrecompose (x : ℝ) : lam * (x / U) = x / D := by
    rw [hUeq]
    field_simp [hD.ne', hlam.ne']
    exact mul_div_cancel_left₀ _ hlam.ne'
  have hrecompose' (x w : ℝ) (hw : 0 < w) :
      lam * (x / (U * w)) = x / (D * w) := by
    rw [hUeq]
    field_simp [hD.ne', hlam.ne', hw.ne']
    exact mul_div_cancel_left₀ _ hlam.ne'
  have hcal₁ : |p - 1| + |q - 1| + |p₂ - 3 / 2| + |a - 1 / 4| + |k - 3 / 2| ≤ δ :=
    hscalar
  have hcal₂ : |sC - 11 / 5| + |sH - 43 / 20| ≤ δ := hspatial
  have hgLoss : |(p + 2 * q) - 3| ≤ 2 * δ := by
    rw [show p + 2 * q - 3 = (p - 1) + 2 * (q - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hcal₁, abs_nonneg (p - 1), abs_nonneg (p₂ - 3 / 2),
      abs_nonneg (a - 1 / 4), abs_nonneg (k - 3 / 2)]
  have hVLoss : |(3 * p₂ + 6 * (a + k)) - 15| ≤ 6 * δ := by
    rw [show 3 * p₂ + 6 * (a + k) - 15 = 3 * (p₂ - 3 / 2) +
      6 * ((a - 1 / 4) + (k - 3 / 2)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    linarith only [hcal₁, abs_add_le (a - 1 / 4) (k - 3 / 2),
      abs_nonneg (p - 1), abs_nonneg (q - 1), abs_nonneg (p₂ - 3 / 2)]
  have hSLoss : |(sC + 2 * sH) - 13 / 2| ≤ 2 * δ := by
    rw [show sC + 2 * sH - 13 / 2 = (sC - 11 / 5) + 2 * (sH - 43 / 20) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hcal₂, abs_nonneg (sC - 11 / 5)]
  have hsmall : δ * (cLam * entryJ L) ≤ δ * lam :=
    mul_le_mul_of_nonneg_left (hlower L hLLam β hβ hstart hend) hδ.le
  have hgCenter : |2 * (eta1 L β).toReal| ≤ δ * lam := by
    rw [abs_of_nonneg (by positivity)]
    exact heta.trans (hη.trans hsmall)
  have hvCenter : |6 * v + 6 * cov| ≤ (6 * δ) * lam := by
    rw [← mul_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    have h := (abs_add_le v cov).trans
      ((show |v| + |cov| ≤ _ by
        rw [abs_of_nonneg (second_bias_variance_nonneg _)]; exact hvar).trans (hV.trans hsmall))
    linarith only [h]
  have hsCenter : |gamma / (D * xi)| ≤ δ * lam := by
    rw [abs_div, abs_of_pos (mul_pos hD hξ)]
    exact hgamma.trans (hS.trans hsmall)
  have hgEq : gRate L β = 2 * (eta1 L β).toReal - lam * (p + 2 * q) := by
    rw [hg]
    congr 1
    dsimp only [p, q]
    rw [mul_add, show lam * (2 * (lossQ L β / U)) = 2 * (lam * (lossQ L β / U)) by ring,
      hrecompose, hrecompose, add_div]
    ring
  have hVequiv : lam * (3 * p₂ + 6 * (a + k)) =
      (3 * (lossP2 L β).toReal + 6 * clusterAverageReal L β (finLift fun A =>
        (A.card : ℝ) * boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) / (D * z) := by
    rw [hmarked]
    dsimp only [p₂, a, k, normalizedMarkedPathDeficit, normalizedSecondMomentPathDeficit]
    change lam * (3 * ((lossP2 L β).toReal / (U * z)) +
      6 * (markedPathDeficit L β 1 0 / (U * z) + secondMomentPathDeficit L β 1 / (U * z))) = _
    rw [← add_div, show lam * (3 * ((lossP2 L β).toReal / (U * z)) +
      6 * ((markedPathDeficit L β 1 0 + secondMomentPathDeficit L β 1) / (U * z))) =
      3 * (lam * ((lossP2 L β).toReal / (U * z))) +
      6 * (lam * ((markedPathDeficit L β 1 0 + secondMomentPathDeficit L β 1) / (U * z))) by ring,
      hrecompose' _ _ hζ, hrecompose' _ _ hζ]
    ring
  have hSequiv : lam * (sC + 2 * sH) =
      (∑' b, ‖latticeEuclid b‖ ^ 2 * lossRDisp L β b) / (D * xi) := by
    change lam * (spatialCycleCoeff L β 2 1 + 2 * spatialPathDeficitCoeff L β 1) = _
    rw [← hcurv]
    exact hrecompose' _ _ hξ
  have hgErr := forcing_error hgEq hlam.le hgCenter hgLoss
  have hvErr := forcing_error (hfV.trans (by rw [hVequiv])) hlam.le hvCenter hVLoss
  have hsErr := forcing_error (hfS.trans (by rw [hSequiv]; exact sub_div _ _ _)) hlam.le hsCenter hSLoss
  dsimp only
  change _ + _ + _ ≤ ε * lam
  linarith only [hgErr, hvErr, hsErr, show δ * lam = ε * lam / 64 by dsimp [δ]; ring,
    mul_nonneg hε.le hlam.le]

end Z6

end
