module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.ChiBijection
import Z6.Assembly.CurvatureIdentity
import Z6.Assembly.ExactForcingIdentities
import Z6.Assembly.LambdaFlow
import Z6.Assembly.PhiBounds
import Z6.Analysis.Interpolation
import Z6.Assembly.UFlow
import Z6.Assembly.VFlow
import all Z6.Proofs.EntryCenteredSecondBiasVarianceAndCovariance
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates
import Z6.Proofs.EntryCalibratedScalarSlopes
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import all Z6.Proofs.EntryCoarseSpatialCurvature
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.PathDeficitsLeClosingCycle
import Z6.Assembly.AttachmentNormalization
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.RankOnePathDeficitLossIdentities

/-! Entry history and strict provisional bounds at the continuation start. -/

public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace

namespace Z6
namespace Auxiliary1840

theorem entry_decay (A : ℝ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, Real.exp (-(entryS0 L) / 4) ≤ entryJ L ^ A := by
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1,
    tendsto_entryS0_div_log.eventually_ge_atTop (4 * A)] with L hL hslow
  have hD : (1 : ℝ) < rangeCount L := by
    exact_mod_cast (show 1 < rangeCount L from
      lt_of_lt_of_le (by omega : 1 < 2 * L) (two_mul_le_rangeCount L))
  have hlog := Real.log_pos hD
  rw [le_div_iff₀ hlog] at hslow
  rw [Real.rpow_def_of_pos (entryJ_pos hL), entryJ, Real.log_inv]
  exact Real.exp_le_exp.mpr (by linarith only [hslow])

theorem entry_realized {L : ℕ} (hL : 1 ≤ L) :
    ∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L := by
  have htime : entryS0 L ∈ Set.Ici (0 : ℝ) := by
    exact sq_nonneg _
  obtain ⟨b, hb, ht⟩ := (chi_bijection hL).2.2.symm ▸ htime
  exact ⟨b.toNNReal, hb.2, by rwa [Real.coe_toNNReal b hb.1]⟩

theorem time_order {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0}
    (ha : (a : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ht : flowTime L a ≤ flowTime L b) : a ≤ b := by
  have hreal (x : ℝ≥0) (hx : (x : ℝ≥0∞) < criticalIntensity L) :
      0 ≤ (x : ℝ) ∧ ENNReal.ofReal (x : ℝ) < criticalIntensity L := ⟨x.coe_nonneg, by simpa⟩
  by_contra! hab
  have hc := (chi_bijection hL).1 (hreal b hb) (hreal a ha) (NNReal.coe_lt_coe.mpr hab)
  exact (Real.log_lt_log (chiReal_pos (hreal b hb).2) hc).not_ge ht

theorem walk_end_lower_bound :
    ∀ᶠ L : ℕ in atTop,
      let e := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      (e : ℝ≥0∞) < criticalIntensity L ∧ 1 / 2 ≤ (e : ℝ) := by
  obtain ⟨C, -, hw⟩ := entry_walk_initial_bounds
  filter_upwards [eventually_ge_atTop 1, Auxiliary521.tendsto_entryJ_rpow.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hL hj
  refine ⟨(hw L hL _ le_rfl).1, ?_⟩
  rw [Real.coe_toNNReal _ (by linarith)]
  linarith

theorem early_window {B K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ L : ℕ in atTop, B * entryR L + K * Real.log (1 / entryJ L) ≤ entryS0 L / 32 := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_rangeCount.eventually_ge_atTop (32 * (B + K))] with L hL hlog
  have hR := one_le_entryR hL
  have hlarge : 32 * (B + K) ≤ entryR L := by rw [entryR_eq]; linarith
  have hlog' : Real.log (1 / entryJ L) = entryR L - 1 := by rw [one_div, entryR]; ring
  rw [hlog', entryS0]
  nlinarith only [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ entryR L by linarith), hK]

theorem lower_coupling {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 0 < C) :
    let k := min c₀ (min c C⁻¹)
    0 < k ∧ k ≤ c₀ ∧ k ≤ c ∧ C ≤ k⁻¹ := by
  dsimp only
  have hk := lt_min hc₀ (lt_min hc (inv_pos.mpr hC))
  exact ⟨hk, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (le_inv_comm₀ hC hk).mpr ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem fourier_denominator_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    0 < 1 + chiReal L β * (1 - (∑' z, (interaction L z : ℂ) * mFourier z θ).re) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hd := sub_nonneg.mpr (Auxiliary616.re_Jhat_le_one hL θ)
  linarith only [mul_nonneg hχ.le hd]

open Auxiliary103

private abbrev Site := Fin 6 → ℤ

private theorem profile_sixth {C₀ : ℝ} (hC₀ : 0 < C₀) {L : ℕ} (hL₁ : 1 ≤ L) {βt : ℝ≥0}
    (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L βt)
    (hGlo : 1 / 2 ≤ flowG L βt)
    (hμ6 : twoPointMoment L βt 6 ≤ C₀ * corrLength L βt ^ 6)
    (hσ6 : sigmaMoment L βt 6 ≤ C₀ * corrLength L βt ^ 6) :
    ContDiff ℝ 6 (markProfileF L βt) ∧
    ∀ w, |iteratedDeriv 6 (markProfileF L βt) w| ≤ 8256 * (1 + C₀) ^ 2 := by
  let m : ℕ := 6
  let B := 1 + C₀
  have hmean := (attachment_normalization hL₁ hβ).2.2.2.1
  have hG : 0 < flowG L βt := by linarith
  let ξ := corrLength L βt
  let G := flowG L βt
  let fφ : ℝ → ℝ := fun w => phi L βt (axisFrequency L βt w)
  let fω : ℝ → ℝ := fun w => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re
  let fK : ℝ → ℝ := fun w => (volumeBiased L βt fun A =>
    (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) A‖₊ : ℝ≥0∞)^2).toReal
  have hF : markProfileF L βt = fun w => fφ w * fK w - fω w ^ 2 := by
    funext w
    exact Auxiliary511.profile_formula hL₁ hβ (axisFrequency L βt w)
  have hμ (j : ℕ) := twoPoint_weighted hL₁ hβ j
  have hσ (j : ℕ) := sigma_radial_lt_top hL₁ hβ hG hmean j
  have hμMoment (j : ℕ) : (∑' z, radial j z * ENNReal.ofReal (normalizedTwoPoint L βt z)).toReal =
      twoPointMoment L βt j := Auxiliary511.moment_real _ (normalizedTwoPoint_nonneg L βt) j
  have hσMoment (j : ℕ) : (∑' z, radial j z * ENNReal.ofReal (sigmaLaw L βt z)).toReal =
      sigmaMoment L βt j := Auxiliary511.moment_real _ (sigma_nonneg hL₁ hβ hG hmean) j
  simp only [radial] at hμMoment hσMoment
  have hμmass : (∑' z, ENNReal.ofReal (normalizedTwoPoint L βt z)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L βt)
      (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have hσmass := sigma_mass hL₁ hβ hG hmean
  have hσ_nn (j : ℕ) : 0 ≤ sigmaMoment L βt j := by
    rw [← hσMoment]
    exact ENNReal.toReal_nonneg
  have hBoth (j : ℕ) (hj : j ≤ m) :
      twoPointMoment L βt j / ξ^j ≤ B ∧ sigmaMoment L βt j / ξ^j ≤ B := by
    have hμj := Auxiliary511.moments_at_most hξ hμmass hj (hμ m)
    have hσj := Auxiliary511.moments_at_most hξ hσmass hj (hσ m)
    rw [hμMoment, hμMoment] at hμj
    rw [hσMoment, hσMoment] at hσj
    exact ⟨hμj.trans (add_le_add_right ((div_le_iff₀ (pow_pos hξ _)).2 hμ6) 1),
      hσj.trans (add_le_add_right ((div_le_iff₀ (pow_pos hξ _)).2 hσ6) 1)⟩
  have hφRaw := Auxiliary511.axial_fourier_bounds hξ (id : Site → Site)
    (fun z => ENNReal.ofReal (normalizedTwoPoint L βt z)) (fun j => hμ j)
  have hωRaw := Auxiliary511.axial_fourier_bounds hξ (id : Site → Site)
    (fun z => ENNReal.ofReal (sigmaLaw L βt z)) (fun j => hσ j)
  have hφ' : fφ = fun w => (∑' z, (ENNReal.ofReal (normalizedTwoPoint L βt z)).toReal •
      mFourier (id z) (axisFrequency L βt w)).re := by
    funext w
    simp only [fφ, phi, phiHat, ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L βt _),
      Complex.real_smul, smul_eq_mul, id_eq]
  have hω' : fω = fun w => (∑' z, (ENNReal.ofReal (sigmaLaw L βt z)).toReal •
      mFourier (id z) (axisFrequency L βt w)).re := by
    funext w
    simp only [fω, ENNReal.toReal_ofReal (sigma_nonneg hL₁ hβ hG hmean _),
      Complex.real_smul, smul_eq_mul, id_eq]
  dsimp only at hφRaw hωRaw
  rw [← hφ'] at hφRaw
  rw [← hω'] at hωRaw
  have hKBound j := square_radial_le hL₁ hβ hG hmean j
  have hKFin (j : ℕ) :
      (∑' p, radial j (p.2.1-p.2.2) * squareWeight L βt p) < ⊤ :=
    (hKBound j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hσ j))
  have hKRaw := Auxiliary511.axial_fourier_bounds hξ (fun p : Finset Site × (Site × Site) =>
    p.2.1-p.2.2) (squareWeight L βt) hKFin
  have hK' : fK = fun w => (∑' p, (squareWeight L βt p).toReal •
      mFourier (p.2.1-p.2.2) (axisFrequency L βt w)).re := by
    funext w
    exact square_series hL₁ hβ hG hmean (axisFrequency L βt w)
  dsimp only at hKRaw
  rw [← hK'] at hKRaw
  have hφD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fφ w| ≤ twoPointMoment L βt j / ξ^j := by
    rw [← hμMoment]
    exact hφRaw.2 j w
  have hωD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fω w| ≤ sigmaMoment L βt j / ξ^j := by
    rw [← hσMoment]
    exact hωRaw.2 j w
  have hKD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fK w| ≤ (2 : ℝ)^j * sigmaMoment L βt j / (G * ξ^j) := by
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hσ j).ne) (hKBound j)
    simp only [radial] at hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (by positivity) hG.le), hσMoment] at hb
    calc
      _ ≤ _ := (hKRaw.2 j w).trans (div_le_div_of_nonneg_right hb (pow_nonneg hξ.le _))
      _ = _ := by dsimp only [G, ξ]; ring
  have hφC : ContDiff ℝ (m : WithTop ℕ∞) fφ := hφRaw.1.of_le (by simp)
  have hωC : ContDiff ℝ (m : WithTop ℕ∞) fω := hωRaw.1.of_le (by simp)
  have hKC : ContDiff ℝ (m : WithTop ℕ∞) fK := hKRaw.1.of_le (by simp)
  have hFC : ContDiff ℝ (m : WithTop ℕ∞) (markProfileF L βt) := by
    rw [hF]
    exact (hφC.mul hKC).sub (hωC.pow 2)

  refine ⟨hFC, ?_⟩
  intro w
  let j := m
  have hjm : j ≤ m := le_rfl
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hφU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fφ w| ≤ B :=
    (hφD i w).trans (hBoth i hi).1
  have hωU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fω w| ≤ B :=
    (hωD i w).trans (hBoth i hi).2
  have hKU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fK w| ≤ (2 : ℝ)^m * B / G := by
    calc
      _ ≤ (2 : ℝ)^i * sigmaMoment L βt i / (G * ξ^i) := hKD i w
      _ = ((2 : ℝ)^i * (sigmaMoment L βt i / ξ^i)) / G := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) hi) (hBoth i hi).2
        (div_nonneg (hσ_nn i) (pow_nonneg hξ.le _)) (by positivity)) hG.le
  have hprod := Auxiliary511.derivative_mul_bound hφC hKC hjm hφU hKU
  have hsq : |iteratedDeriv j (fun x => fω x ^ 2) w| ≤ (2 : ℝ)^j * (B*B) := by
    simpa only [pow_two] using Auxiliary511.derivative_mul_bound hωC hωC hjm hωU hωU
  rw [hF, iteratedDeriv_fun_sub ((hφC.mul hKC).of_le (by exact_mod_cast hjm)).contDiffAt
    ((hωC.pow 2).of_le (by exact_mod_cast hjm)).contDiffAt]
  calc
    _ ≤ (2 : ℝ)^j * (B * ((2 : ℝ)^m * B / G)) + (2 : ℝ)^j * (B*B) :=
      (abs_sub _ _).trans (add_le_add hprod hsq)
    _ ≤ (2 : ℝ)^j * (B * ((2 : ℝ)^m * B / (1/2))) + (2 : ℝ)^j * (B*B) := by
      have hlo : 1 / 2 ≤ G := hGlo
      gcongr
    _ = 8256 * (1 + C₀)^2 := by dsimp only [B, j, m]; ring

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

private theorem interp_sixth {B K : ℝ} (hB : 0 < B) (hK : 0 < K) :
    ∃ D > (0 : ℝ), ∀ j : ℝ, 0 < j → j ≤ 1 → ∀ F : ℝ → ℝ,
      ContDiff ℝ 6 F → (∀ w, |iteratedDeriv 6 F w| ≤ K) →
      (∀ w, |F w| ≤ B * j ^ 2) → |iteratedDeriv 2 F 0| ≤ D * j ^ (4 / 3 : ℝ) := by
  obtain ⟨CI, interp⟩ := interpolation_bound.{0} (m := 3) (by decide)
  refine ⟨(|CI| + 1) * (B + B ^ (2 / 3 : ℝ) * K ^ (1 / 3 : ℝ)), by positivity, ?_⟩
  intro j hj hj₁ F hcont hsix hF
  have hfun := interp ℝ F (B * j ^ 2) K (by simpa using hcont.contDiffOn)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hF t) (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        hcont.contDiffAt ht, Real.norm_eq_abs]
      exact hsix t)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (hcont.of_le (by norm_num)).contDiffAt (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num),
    Real.norm_eq_abs] at hfun
  norm_num at hfun
  have hpow : (B * j ^ 2) ^ (2 / 3 : ℝ) =
      B ^ (2 / 3 : ℝ) * j ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_natCast_mul hj.le]
    norm_num
  have hbase : j ^ (2 : ℕ) ≤ j ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num)
  calc
    _ ≤ CI * (B * j ^ 2 + (B * j ^ 2) ^ (2 / 3 : ℝ) * K ^ (1 / 3 : ℝ)) := hfun
    _ ≤ (|CI| + 1) * (B * j ^ 2 + (B * j ^ 2) ^ (2 / 3 : ℝ) * K ^ (1 / 3 : ℝ)) := by
      gcongr
      linarith only [le_abs_self CI]
    _ ≤ _ := by
      rw [hpow]
      calc
        _ ≤ (|CI| + 1) * (B * j ^ (4 / 3 : ℝ) + B ^ (2 / 3 : ℝ) * j ^ (4 / 3 : ℝ) * K ^ (1 / 3 : ℝ)) := by
          gcongr
        _ = _ := by ring

private theorem volume_center {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {C : ℝ} (hC : 0 < C)
    (hG : 1 / 2 ≤ flowG L β) (hV : 1 / 2 ≤ flowV L β)
    (hη : eta1 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2))
    (hη₂ : eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2)) :
    secondBiasedVar L β (attachRate L β 1) + |vbCov L β (attachRate L β 1) (attachRate L β 2)| ≤
      (C + 48) ^ 3 * entryJ L ^ 2 * entryR L := by
  obtain ⟨_, _, hvar⟩ := entry_coarse_volume_variance_terms (1 / 2) (by norm_num)
  obtain ⟨hfin, -, -, -, -, -, hv, -, -, -, hcov⟩ := hvar L hL β hβ hV (Auxiliary600.rate_bound hL hβ hG)
  have hjR := (Auxiliary521.entryJ_lt_one hL).le.trans (one_le_entryR hL)
  exact (Auxiliary600.collect_bounds hC le_rfl (entryJ_pos hL) hjR hη hη₂ hv
    (Auxiliary600.weighted_bound hL hβ hG hV hfin) hcov).2.2.2

private theorem spatial_center {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β →
    (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ flowG L β →
    twoPointMoment L β 6 ≤ D * corrLength L β ^ 6 →
    sigmaMoment L β 6 ≤ D * corrLength L β ^ 6 →
    (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (B * entryJ L ^ 2) →
    eta1 L β ≤ ENNReal.ofReal (B * entryJ L ^ 2) →
    let G := flowG L β
    let χ := chiReal L β
    let gamma := 4 * clusterAverageReal L β (finLift fun A =>
      ((attachMoment L β A 1).toReal - G * χ * A.card) *
        ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
          ‖attachFirstMoment L β A‖ ^ 2)
    |gamma / (G ^ 2 * χ ^ 3 * xiSqReal L β)| ≤ C * entryJ L ^ (4 / 3 : ℝ) := by
  obtain ⟨I, hI, hi⟩ := interp_sixth hB (show 0 < 8256 * (1 + D) ^ 2 by positivity)
  refine ⟨12 * I + 2 * B, by positivity, fun L hL β hβ₀ hβ hG hμ hσ hvar hη => ?_⟩
  intro G χ gamma
  let F := markProfileF L β
  have hξ := Auxiliary92.corrLength_pos hL (NNReal.coe_pos.mpr hβ₀) hβ
  obtain ⟨hcont, hdiff⟩ := profile_sixth hD hL hβ hξ hG hμ hσ
  have hF (w : ℝ) : |F w| ≤ B * entryJ L ^ 2 := by
    obtain ⟨hp, hp₁, _, _⟩ := phi_bounds hL hβ (axisFrequency L β w)
    have hle := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ B * entryJ L ^ 2)
      ((le_iSup (markVariance L β) (axisFrequency L β w)).trans hvar)
    rw [show F = markProfileF L β from rfl, markProfileF,
      abs_of_nonneg (mul_nonneg hp ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hp₁).trans hle
  have hderiv := hi (entryJ L) (entryJ_pos hL) (Auxiliary521.entryJ_lt_one hL).le F hcont hdiff hF
  have heta := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ B * entryJ L ^ 2) hη
  have hjpow : entryJ L ^ (2 : ℕ) ≤ entryJ L ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (entryJ_pos hL) (Auxiliary521.entryJ_lt_one hL).le (by norm_num)
  let den := G ^ 2 * χ ^ 3 * xiSqReal L β
  have heq : gamma / den = -12 * iteratedDeriv 2 F 0 - 2 * (eta1 L β).toReal := by
    have hcurv := curvature_identity hL hβ₀ hβ
    change -6 * iteratedDeriv 2 F 0 = (eta1 L β).toReal +
      gamma / (2 * G ^ 2 * χ ^ 3 * xiSqReal L β) at hcurv
    rw [show 2 * G ^ 2 * χ ^ 3 * xiSqReal L β = den * 2 by dsimp [den]; ring,
      ← div_div] at hcurv
    linarith only [hcurv]
  change |gamma / den| ≤ _
  rw [heq]
  calc
    _ ≤ |-12 * iteratedDeriv 2 F 0| + |2 * (eta1 L β).toReal| := abs_sub _ _
    _ ≤ (12 * I + 2 * B) * entryJ L ^ (4 / 3 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      norm_num
      linarith only [hderiv, heta, mul_le_mul_of_nonneg_left hjpow hB.le]

-- Uses the calibrated loss coefficients and the exact forcing equations.
theorem calibrated_forcings_at {L : ℕ} (hL₁ : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {ε : ℝ} (hε : 0 < ε) :
    let δ := ε / 64
    let U := cycleUnitU L β 2
    let ζ := zetaReal L β
    let G := flowG L β
    let χ := chiReal L β
    let lam := flowLambda L β
    let gamma := 4 * clusterAverageReal L β (finLift fun A =>
      ((attachMoment L β A 1).toReal - G * χ * A.card) *
        ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
          ‖attachFirstMoment L β A‖ ^ 2)
    2 * (eta1 L β).toReal ≤ δ * lam →
    secondBiasedVar L β (attachRate L β 1) + |vbCov L β (attachRate L β 1) (attachRate L β 2)| ≤ δ * lam →
    |gamma / (G ^ 2 * χ ^ 3 * xiSqReal L β)| ≤ δ * lam →
    0 < U ∧ 0 < ζ ∧ lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧ ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
      |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
        |(lossP2 L β).toReal / (U * ζ) - 3 / 2| + |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
        |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| ≤ δ ∧
      |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| ≤ δ →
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
  dsimp only
  intro hη hvar hgamma hcal
  obtain ⟨_, hζ, hPfin, _, hCd, hHd, hscalar, hspatial⟩ := hcal
  let δ := ε / 64
  obtain ⟨⟨_, _, _, _, hg⟩, ⟨hmDiff, hmDeriv, _, _, hfV⟩, hsDiff, hsDeriv, _, hsum, hfS⟩ :=
    exact_forcing_identities hL₁ hβ0 hβ
  obtain ⟨_, _, _, _, _, _, hmarked, _, _⟩ := rank_one_path_deficit_loss_identities L β hβ 0
  have hcurv := displacement_curvature hL₁ hβ hPfin hsum hCd hHd
  have hbeta : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hbeta
  have hsfin := spatialSecondMoment_lt_top hβ
  have hξ : 0 < xiSqReal L β := by
    rw [← corrLength_sq]
    exact sq_pos_of_pos (Auxiliary92.corrLength_pos hL₁ (NNReal.coe_pos.mpr hβ0) hβ)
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
  have hcal₁ : |p - 1| + |q - 1| + |p₂ - 3 / 2| + |a - 1 / 4| + |k - 3 / 2| ≤ δ := hscalar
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
  have hgCenter : |2 * (eta1 L β).toReal| ≤ δ * lam := by
    rw [abs_of_nonneg (by positivity)]
    exact hη
  have hvCenter : |6 * v + 6 * cov| ≤ (6 * δ) * lam := by
    rw [← mul_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    have h := (abs_add_le v cov).trans
      (show |v| + |cov| ≤ δ * lam by
        rw [abs_of_nonneg (second_bias_variance_nonneg _)]; exact hvar)
    linarith only [h]
  have hsCenter : |gamma / (D * xi)| ≤ δ * lam := by
    exact hgamma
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
  change _ + _ + _ ≤ ε * lam
  linarith only [hgErr, hvErr, hsErr, show δ * lam = ε * lam / 64 by dsimp [δ]; ring,
    mul_nonneg hε.le hlam.le]

theorem scale_errors {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ∀ L : ℕ, ∀ β : ℝ≥0, 0 < entryQJ L →
      |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ρ →
      |flowB L β - 1| ≤ η ∧ |flowLambda L β / (continuumC4 / entryQJ L ^ 3) - 1| ≤ η := by
  let x₀ : ℝ × ℝ × ℝ := (1, 1, 1)
  let f (x : ℝ × ℝ × ℝ) : ℝ × ℝ := (Real.sqrt x.2.1 / x.1, x.2.1 ^ 2 / x.2.2 ^ 3)
  have h1 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.1) := continuous_fst.comp continuous_snd
  have h2 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.2) := continuous_snd.comp continuous_snd
  have hf : ContinuousAt f x₀ := by
    apply ContinuousAt.prodMk
    · exact (Real.continuous_sqrt.comp h1).continuousAt.div continuous_fst.continuousAt one_ne_zero
    · exact (h1.pow 2).continuousAt.div (h2.pow 3).continuousAt (by norm_num [x₀])
  have hf₀ : f x₀ = (1, 1) := by norm_num [f, x₀]
  obtain ⟨d, hd, hdist⟩ := Metric.continuousAt_iff.mp hf η hη
  refine ⟨d / 2, by positivity, fun L β hq hclose => ?_⟩
  let x : ℝ × ℝ × ℝ := (flowG L β, flowV L β, flowS L β / entryQJ L)
  have hx : dist x x₀ < d := by
    simp only [x, x₀, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨by linarith [abs_nonneg (flowV L β - 1), abs_nonneg (flowS L β / entryQJ L - 1)],
      by linarith [abs_nonneg (flowG L β - 1), abs_nonneg (flowS L β / entryQJ L - 1)],
      by linarith [abs_nonneg (flowG L β - 1), abs_nonneg (flowV L β - 1)]⟩
  have hC : continuumC4 ≠ 0 := by unfold continuumC4; positivity
  have hratio : flowLambda L β / (continuumC4 / entryQJ L ^ 3) =
      flowV L β ^ 2 / (flowS L β / entryQJ L) ^ 3 := by
    rw [flowLambda, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
    calc
      _ = continuumC4 * ((entryQJ L ^ 3 * flowV L β ^ 2) / flowS L β ^ 3) / continuumC4 := by ring
      _ = _ := by rw [mul_div_cancel_left₀ _ hC, mul_comm (entryQJ L ^ 3)]
  have h := hdist hx
  simp only [hf₀, f, x, Prod.dist_eq, Real.dist_eq, max_lt_iff, ← hratio] at h
  exact ⟨h.1.le, h.2.le⟩

theorem strict_variance {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, ∀ β : ℝ≥0,
    eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) →
    eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) →
    c * entryJ L ≤ flowLambda L β →
    eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal (flowLambda L β) := by
  filter_upwards [eventually_ge_atTop 1,
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four (2 * C)).eventually (gt_mem_nhds hc)]
    with L hL hsmall β hη hη₂ hlam
  have hj := entryJ_pos hL
  have hR := one_le_entryR hL
  have hR₂ : 1 ≤ entryR L ^ 2 := one_le_pow₀ hR
  have hR₄ : entryR L ^ 2 ≤ entryR L ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hstep : C * entryJ L ^ 2 + C * entryJ L ^ 2 * entryR L ^ 2 <
      c * entryJ L := by
    calc
      _ ≤ 2 * C * (entryJ L * entryR L ^ 4) * entryJ L := by
        nlinarith only [mul_le_mul_of_nonneg_left (hR₂.trans hR₄)
          (show 0 ≤ C * entryJ L ^ 2 by positivity),
          mul_le_mul_of_nonneg_left hR₄ (show 0 ≤ C * entryJ L ^ 2 by positivity)]
      _ < _ := mul_lt_mul_of_pos_right hsmall hj
  rw [show eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) =
    eta1 L β + (⨆ θ, markVariance L β θ) + eta2 L β by ac_rfl]
  apply (add_le_add hη hη₂).trans_lt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff ((mul_pos hc hj).trans_le hlam)).mpr (hstep.trans_le hlam)

theorem finite_constants {n : ℕ} {P : ℕ → ℝ → ℕ → Prop}
    (hmono : ∀ k L, Monotone (fun C => P k C L))
    (hb : ∀ k : ℕ, 1 ≤ k → ∃ C > (0 : ℝ), ∀ᶠ L in atTop, P k C L) :
    ∃ C > (0 : ℝ), ∀ᶠ L in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ n → P k C L := by
  choose C hC hP using hb
  let S := Finset.Icc 1 n
  let D := fun k => if hk : 1 ≤ k then C k hk else 0
  let Ctot := 1 + ∑ k ∈ S, D k
  have hD k : 0 ≤ D k := by
    dsimp only [D]
    split_ifs with hk
    · exact (hC k hk).le
    · exact le_rfl
  have hsum : 0 ≤ ∑ k ∈ S, D k := Finset.sum_nonneg fun k _ => hD k
  refine ⟨Ctot, by dsimp [Ctot]; linarith, ?_⟩
  have hE : ∀ᶠ L in atTop, ∀ k ∈ S, P k (D k) L := S.eventually_all.mpr (fun k hk => by
    have hk₁ := (Finset.mem_Icc.mp hk).1
    simpa only [D, dite_eq_left hk₁] using hP k hk₁)
  filter_upwards [hE] with L hL k hk₁ hkn
  have hkS : k ∈ S := Finset.mem_Icc.mpr ⟨hk₁, hkn⟩
  exact hmono k L ((Finset.single_le_sum (fun k _ => hD k) hkS).trans (by dsimp [Ctot]; linarith)) (hL k hkS)

theorem calibrated_forcings_on_window {C c D : ℝ} (hC : 0 < C) (hc : 0 < c) (hD : 0 < D)
    (hcoarse : ∀ᶠ L : ℕ in atTop, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      1 / 2 ≤ flowG L β ∧ 1 / 2 ≤ flowV L β ∧ c * entryJ L ≤ flowLambda L β ∧
      eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
      eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2))
    (hmom : ∀ᶠ L : ℕ in atTop, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      twoPointMoment L β 6 + sigmaMoment L β 6 ≤ D * corrLength L β ^ 6)
    (hcalib : ∀ ε > (0 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let U := cycleUnitU L β 2
      let ζ := zetaReal L β
      0 < U ∧ 0 < ζ ∧ lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧ ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
      |(lossP L β).toReal / U - 1| + |lossQ L β / U - 1| +
        |(lossP2 L β).toReal / (U * ζ) - 3 / 2| + |normalizedMarkedPathDeficit L β 1 0 - 1 / 4| +
        |normalizedSecondMomentPathDeficit L β 1 - 3 / 2| ≤ ε ∧
      |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| ≤ ε) :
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
      0 < lam ∧ |gRate L β + 3 * lam| + |FV + 15 * lam| + |FS + 13 / 2 * lam| ≤ ε * lam := by
  intro ε hε
  let d := ε / 64
  have hd : 0 < d := by positivity
  obtain ⟨S, _, hspatial⟩ := spatial_center hC hD
  let A := max (2 * C) (max ((C + 48) ^ 3) S)
  have hA : 0 < A := (show 0 < 2 * C by positivity).trans_le (le_max_left _ _)
  have hs := window_thresholds (Cb := 0) hA hc hd
  have hE := (eventually_ge_atTop (1 : ℕ)).and (hcoarse.and (hmom.and ((hcalib d hd).and hs)))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hE
  refine ⟨max 1 L₀, le_max_left _ _, fun L hL β hβ ht hT => ?_⟩
  obtain ⟨hL₁, hcoarseL, hmomL, hcalibL, _, hηs, hVs, hSs⟩ := hL₀ L ((le_max_right _ _).trans hL)
  obtain ⟨hG, hV, hlam, hη, hη₂⟩ := hcoarseL β hβ ht hT
  have hG₀ : 0 < flowG L β := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hG
  have hβ₀ := Auxiliary593.pos_of_entry hL₁
    ((show entryS0 L / 32 ≤ entryS0 L / 8 by unfold entryS0; nlinarith [sq_nonneg (entryR L)]).trans ht)
  have hη₁ := (le_add_right le_rfl : eta1 L β ≤ eta1 L β + _).trans hη
  have hvar := (le_add_left le_rfl : (⨆ θ, markVariance L β θ) ≤ _).trans hη
  have hnorm := (attachment_normalization hL₁ hβ).2.2.2.1
  have hAσ := hmomL β hβ ht hT
  have hmμ : 0 ≤ twoPointMoment L β 6 := tsum_nonneg fun z => by
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L β z)
  have hmσ : 0 ≤ sigmaMoment L β 6 := tsum_nonneg fun z => by
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (sigma_nonneg hL₁ hβ hG₀ hnorm z)
  have hv := volume_center hL₁ hβ hC hG hV hη₁ hη₂
  have hsp := hspatial L hL₁ β hβ₀ hβ hG (by linarith only [hAσ, hmσ])
    (by linarith only [hAσ, hmμ]) hvar hη₁
  have hMarginLambda := mul_le_mul_of_nonneg_left hlam hd.le
  refine calibrated_forcings_at hL₁ hβ₀ hβ hG₀ hε ?_ ?_ ?_ (hcalibL β hβ ht hT)
  · have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ C * entryJ L ^ 2) hη₁
    have hA' : 2 * C ≤ A := le_max_left _ _
    exact (show 2 * (eta1 L β).toReal ≤ A * entryJ L ^ 2 by
      nlinarith only [hreal, mul_le_mul_of_nonneg_right hA' (sq_nonneg (entryJ L))]).trans
      (hηs.trans hMarginLambda)
  · refine hv.trans ?_
    have hAvol : (C + 48) ^ 3 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have hR : 0 ≤ entryR L := zero_le_one.trans (one_le_entryR hL₁)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAvol (sq_nonneg _)) hR).trans
      (hVs.trans hMarginLambda)
  · exact hsp.trans ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (entryJ_pos hL₁).le _)).trans (hSs.trans hMarginLambda))

theorem slope_margin {g v u d lam δ δe : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hmargin : 2 * (δe / 4) < δ / 20)
    (h : |g / lam + 3| + |v / lam + 6| + |u / lam + 1 / 2| + |d / lam ^ 2 + 21 / 2| ≤ δe / 4) :
    |g / lam + 3| < δ ∧ |v / lam + 6| < δ ∧ |d / lam ^ 2 + 21 / 2| < δ ∧
      |v + 6 * lam| + |u + lam / 2| ≤ (δe / 4) * lam := by
  have hg := abs_nonneg (g / lam + 3)
  have hv := abs_nonneg (v / lam + 6)
  have hu := abs_nonneg (u / lam + 1 / 2)
  have hd := abs_nonneg (d / lam ^ 2 + 21 / 2)
  have hvu : |v / lam + 6| + |u / lam + 1 / 2| ≤ δe / 4 := by linarith only [h, hg, hd]
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hv' : v + 6 * lam = (v / lam + 6) * lam := by field_simp
  have hu' : u + lam / 2 = (u / lam + 1 / 2) * lam := by field_simp
  rw [hv', hu', abs_mul, abs_mul, abs_of_pos hlam, ← add_mul]
  exact mul_le_mul_of_nonneg_right hvu hlam.le

end Auxiliary1840
end Z6
end
