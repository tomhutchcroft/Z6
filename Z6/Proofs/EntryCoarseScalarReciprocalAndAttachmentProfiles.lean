module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Assembly.PhiBounds
import Z6.Evolution.ContactoperatorSelfAdjoint
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.SmallFrequency
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.EntryStoppedForcingBeforeVarianceTransientAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.MomentGenerator
import Z6.Proofs.ScalarProfileOnInitialHistoryAux
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux4
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Proofs.SpatialMomentFlow
import Z6.Spatial.MarkProfileDerivativeBoundsAux

/-! # Scalar Fourier comparison on the coarse entry window -/

public section

open Classical
open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary447 Auxiliary383

private abbrev coarse_spatial_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :=
  spatial_moment_flow_of_inputs box_truncation
    (fun _ hl _ hb => subcritical_uniform_integrability hl hb) hL hβ0 hβ p

private theorem coarse_char_zero (z : Fin 6 → ℤ) :
    mFourier z (0 : UnitAddTorus (Fin 6)) = 1 := by
  simp [mFourier]

private theorem coarse_fourier_bound (f : (Fin 6 → ℤ) → ℝ)
    (hf : Summable f) (hpos : ∀ z, 0 ≤ f z) (θ : UnitAddTorus (Fin 6)) :
    |(∑' z, (f z : ℂ) • mFourier z θ).re| ≤ ∑' z, f z := by
  have hp (z : Fin 6 → ℤ) : ‖(f z : ℂ) • mFourier z θ‖ ≤ f z := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos z)]
    exact mul_le_of_le_one_right (hpos z) (Auxiliary23.norm_mFourier_apply_le θ z)
  have hs := Summable.of_nonneg_of_le (fun z => norm_nonneg _) hp hf
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum hp hf))

private theorem coarse_fourier_zero (f : (Fin 6 → ℤ) → ℝ) (hf : Summable f) :
    (∑' z, (f z : ℂ) • mFourier z 0).re = ∑' z, f z := by
  simp only [coarse_char_zero, smul_eq_mul, mul_one]
  exact congrArg Complex.re (Complex.ofRealCLM.hasSum hf.hasSum).tsum_eq

private theorem coarse_sigma_mass {L : ℕ} (hL : 1 ≤ L) {x : ℝ≥0}
    (hx : (x : ℝ≥0∞) < criticalIntensity L) : ∑' z, sigmaLaw L x z = 1 := by
  have hm := (attachment_normalization hL hx).2.2.2.1
  have hG := Auxiliary818.flowG_pos_of_normalization hx (attachment_normalization hL hx).2.2.2.1
  have he := congrArg ENNReal.toReal (Auxiliary103.sigma_mass hL hx hG hm)
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at he
  simpa only [ENNReal.toReal_ofReal (Auxiliary103.sigma_nonneg hL hx hG hm _),
    ENNReal.toReal_one] using he

private theorem coarse_rayleigh {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ) =
      markRayleigh L b θ * (phi L b θ : ℂ) := by
  have hh := sigma_transform_eq_rayleigh_of_inputs.{0}
    (fun l hl x hx k f g hf hg hf2 hg2 =>
      contactOperator_self_adjoint_of_inputs
        (fun _ h _ hc => moment_generator_of_inputs.{0}
          (fun _ _ _ J hJ F _ hF => merger_generator_deriv J hJ F hF)
          (fun _ hs _ hd => attachment_normalization hs hd) box_truncation
          (fun _ hs _ hd => subcritical_uniform_integrability hs hd) h hc)
        (fun l' b' A y _ hE => cluster_conditioning_indep l' b' A y hE)
        hl hx k f g hf hg hf2 hg2)
    (fun _ _ hc k => fourier_mark_norm hc k)
    (fun _ _ _ J hJ F _ hF => merger_generator_deriv J hJ F hF)
    box_truncation subcritical_uniform_integrability hb θ
  exact hh.2.1.trans hh.2.2

private theorem coarse_clock_window {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {lo H : ℝ}
    (hlo : 0 < lo) (hH : 0 ≤ H) (hw : lo ≤ flowTime L b - H) :
    ∃ s : ℝ≥0, s ≤ b ∧ flowTime L b - flowTime L s = H ∧
      ∀ x ∈ Icc s b, 0 < x ∧ lo ≤ flowTime L x ∧ flowTime L x ≤ flowTime L b := by
  obtain ⟨hm, hc⟩ := Auxiliary745.flowTime_strictMonoOn hL
  have hcarrier : Icc (0 : ℝ) (b : ℝ) ⊆ Ico 0 (criticalIntensity L).toReal :=
    fun x hx => ⟨hx.1, hx.2.trans_lt (Auxiliary745.coe_mem hL hb).2⟩
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc b.coe_nonneg (hc.mono hcarrier)
    (show flowTime L b - H ∈ Icc (flowTime L 0) (flowTime L b) by
      rw [Auxiliary745.flowTime_zero]
      exact ⟨hlo.le.trans hw, sub_le_self _ hH⟩)
  have hscoe := Real.coe_toNNReal s hs.1
  refine ⟨s.toNNReal, NNReal.coe_le_coe.mp (hscoe.symm ▸ hs.2), ?_, ?_⟩
  · rw [hscoe, hst]
    ring
  · intro x hx
    have hxcoe : (x : ℝ) ∈ Icc (0 : ℝ) (b : ℝ) :=
      ⟨x.coe_nonneg, NNReal.coe_le_coe.mpr hx.2⟩
    have hxs : s ≤ (x : ℝ) := hscoe ▸ NNReal.coe_le_coe.mpr hx.1
    have hxlo : lo ≤ flowTime L x := hw.trans (hst ▸ hm.monotoneOn
      (hcarrier hs) (hcarrier hxcoe) hxs)
    refine ⟨?_, hxlo, hm.monotoneOn (hcarrier hxcoe)
      (hcarrier (right_mem_Icc.mpr b.coe_nonneg)) hxcoe.2⟩
    by_contra! hn
    have he : x = 0 := le_antisymm hn bot_le
    simp [he, Auxiliary745.flowTime_zero, hlo.not_ge] at hxlo

private theorem coarse_taylor {L : ℕ} (hL : 1 ≤ L) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) {M : ℝ}
    (hM : twoPointMoment L s 4 + sigmaMoment L s 4 ≤ M * corrLength L s ^ 4) :
    let z := (torusFreqNorm θ * corrLength L s) ^ 2 / 12
    let w := (∑' x, (sigmaLaw L s x : ℂ) • mFourier x θ).re
    |phi L s θ - 1 + z| ≤ 432 * (|M| + 1) * z ^ 2 ∧
    |w - 1 + (2 + uRate L s) * z| ≤ 432 * (|M| + 1) * z ^ 2 := by
  intro z w
  have f0 := coarse_spatial_flow hL hs0 hs 0
  have f2 := coarse_spatial_flow hL hs0 hs 2
  have f4 := coarse_spatial_flow hL hs0 hs 4
  have hsum := sigmaMoment_zero hs0 hs f0.2.2.2.1
  have tp := phi_taylor hs θ f2.1 f4.1
  have tw := omega_taylor hs θ f0.2.1 hsum f2.2.1 f4.2.1
  have hz : z = torusFreqNorm θ ^ 2 * xiSqReal L s / 12 := by
    unfold z
    rw [mul_pow, corrLength_sq]
  have hbound (m : ℝ) (hm : m ≤ M * corrLength L s ^ 4) :
      3 * torusFreqNorm θ ^ 4 * m ≤ 432 * (|M| + 1) * z ^ 2 := by
    have h := hm.trans (mul_le_mul_of_nonneg_right
      (show M ≤ |M| + 1 by linarith [le_abs_self M]) (by positivity))
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * torusFreqNorm θ ^ 4 by positivity)).trans_eq
      (by unfold z; ring)
  rw [f2.2.2.2.2.1, ← hz] at tp
  rw [f2.2.2.2.2.2.1, show torusFreqNorm θ ^ 2 * ((2 + uRate L s) * xiSqReal L s) / 12 =
    (2 + uRate L s) * z by rw [hz]; ring] at tw
  have hsign : 0 ≤ phi L s θ - 1 + z := by
    rw [hz]
    linarith only [one_sub_phi_le hL hs θ]
  rw [abs_of_nonneg hsign] at tp ⊢
  exact ⟨tp.trans (hbound _ (by linarith only [hM, sigmaMoment_nonneg' hs 4])),
    tw.trans (hbound _ (by linarith only [hM, twoPointMoment_nonneg' L s 4]))⟩

private theorem coarse_derivative_bound {L : ℕ} (hL : 1 ≤ L) {x : ℝ≥0} (hx0 : 0 < x)
    (hx : (x : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) {j H R : ℝ}
    (hj : 0 < j) (hH : 0 < H) (hR : 1 ≤ R) (hg : |gRate L x| ≤ H * j)
    (hV : eta1 L x + (⨆ k, markVariance L x k) ≤ ENNReal.ofReal (H * j))
    (hloss : ∀ z, 0 ≤ lossRDisp L x z)
    (hsum : Summable (fun z => (lossRDisp L x z : ℂ) • mFourier z 0))
    (ha0 :
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z 0).re
      timeDeriv L (fun b => ω b / phi L b.toNNReal 0 ^ 2) x =
        (2 * (markVariance L x 0).toReal -
          (∑' z, (lossRDisp L x z : ℂ) • mFourier z 0).re /
            (flowG L x ^ 2 * chiReal L x ^ 3) - gRate L x * ω x) / phi L x 0 ^ 2)
    (hp : 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < phi L x θ) :
    let ω := (∑' z, (sigmaLaw L x z : ℂ) • mFourier z θ).re
    let loss := (∑' z, (lossRDisp L x z : ℂ) • mFourier z θ).re /
      (flowG L x ^ 2 * chiReal L x ^ 3)
    |(2 * (markVariance L x θ).toReal - loss - gRate L x * ω) / phi L x θ ^ 2|
      ≤ 216 * H * R ^ 4 * j := by
  intro ω loss
  have hφ {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) : phi L b 0 = 1 := by
    unfold phi phiHat
    rw [coarse_fourier_zero _ (summable_normalizedTwoPoint hb), tsum_normalizedTwoPoint hb]
  have hω {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      (∑' z, (sigmaLaw L b z : ℂ) • mFourier z 0).re = 1 := by
    rw [coarse_fourier_zero _ (Auxiliary829.sigma_summable hL hb), coarse_sigma_mass hL hb]
  -- The ratio at zero frequency is locally constant, so its evolution gives the loss mass.
  have hopen : IsOpen {b : ℝ | ENNReal.ofReal b < criticalIntensity L} :=
    isOpen_lt ENNReal.continuous_ofReal continuous_const
  have hev : (fun b : ℝ => (∑' z, (sigmaLaw L b z : ℂ) • mFourier z 0).re /
      phi L b.toNNReal 0 ^ 2) =ᶠ[𝓝 (x : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (NNReal.coe_pos.mpr hx0),
      hopen.mem_nhds (by simpa using hx : (x : ℝ) ∈ _)] with b hb0 hb
    have he := Real.coe_toNNReal b hb0.le
    have hb' : (b.toNNReal : ℝ≥0∞) < criticalIntensity L := hb
    rw [hφ hb', ← he, hω hb', one_pow, div_one]
  have ha : timeDeriv L (fun b : ℝ => (∑' z, (sigmaLaw L b z : ℂ) • mFourier z 0).re /
      phi L b.toNNReal 0 ^ 2) x = 0 := by
    unfold timeDeriv
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds (NNReal.coe_pos.mpr hx0)), hev.deriv_eq]
    simp
  dsimp only at ha0
  rw [ha, hφ hx, hω hx, one_pow, div_one, mul_one] at ha0
  have hs : Summable (lossRDisp L x) := by
    simpa only [coarse_char_zero, smul_eq_mul, mul_one, Complex.reCLM_apply, Complex.ofReal_re] using
      (Complex.reCLM.summable hsum)
  rw [coarse_fourier_zero _ hs] at ha0
  have hχ : 0 < chiReal L x := chiReal_pos (by simpa using hx)
  have hG := Auxiliary818.flowG_pos_of_normalization hx (attachment_normalization hL hx).2.2.2.1
  have hbound : |loss| ≤ 2 * (markVariance L x 0).toReal - gRate L x := by
    rw [show 2 * (markVariance L x 0).toReal - gRate L x =
      (∑' z, lossRDisp L x z) / (flowG L x ^ 2 * chiReal L x ^ 3) by linarith only [ha0]]
    dsimp only [loss]
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ flowG L x ^ 2 * chiReal L x ^ 3)]
    exact div_le_div_of_nonneg_right (coarse_fourier_bound _ hs hloss θ) (by positivity)
  have hw : |ω| ≤ 1 := (coarse_fourier_bound _ (Auxiliary829.sigma_summable hL hx)
    (sigmaLaw_nonneg' L x hG.le) θ).trans_eq (coarse_sigma_mass hL hx)
  have hV' (k : UnitAddTorus (Fin 6)) : (markVariance L x k).toReal ≤ H * j := by
    have he := (le_iSup (fun k => markVariance L x k) k).trans ((le_add_left le_rfl).trans hV)
    simpa only [ENNReal.toReal_ofReal (mul_pos hH hj).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  exact derivative_bound hj hH hR hp (hV' θ) ENNReal.toReal_nonneg (hV' 0) hg hbound hw

private theorem coarse_endpoint {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {j H C R r : ℝ} (hj : 0 < j) (hH : 1 ≤ H)
    (hC : 216 * H ≤ C) (hR : 1 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R ^ 2 / 12)
    (hsm : C * R ^ 4 * Real.sqrt j < 1 / 4)
    (hq : |(phi L b θ)⁻¹ - 1 - r| ≤ C * R ^ 4 * Real.sqrt j)
    (ha : |F22.scalarAttachmentRatio L b θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) :
    1 / (1 + r) / C ≤ phi L b θ ∧ phi L b θ ≤ C * (1 / (1 + r)) ∧
      ‖markRayleigh L b θ‖ ≤ C * (1 / (1 + r)) := by
  let p := phi L b θ
  let a := F22.scalarAttachmentRatio L b θ
  let ω := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
  have hp : 0 < p := inv_pos.mp (by linarith only [hr, hsm, (abs_le.mp hq).1])
  have hnorm : ‖markRayleigh L b θ‖ * p = |ω| := by
    have he := congrArg norm ((coarse_rayleigh hb θ).symm.trans (Complex.conj_eq_iff_re.mp (Auxiliary829.conj_sigma_transform L b θ)).symm)
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < phi L b θ from hp)] using he
  have henergy : ‖markRayleigh L b θ‖ ^ 2 * p ≤ a ^ 2 * p ^ 3 := by
    have he : ‖markRayleigh L b θ‖ = |a| * p := by
      change ‖markRayleigh L b θ‖ = |ω / p ^ 2| * p
      rw [abs_div, abs_of_nonneg (sq_nonneg p)]
      rw [← hnorm]
      field_simp
    rw [he, mul_pow, sq_abs]
    exact le_of_eq (by ring)
  exact profile_bounds hj hH hC hR hr hrR hsm hq ha
    (show (0 : ℝ) ≤ H * j by positivity) (zero_add _).symm henergy

set_option linter.unusedVariables false in
/-- The first-crossing window extends back to t-H, with H=log(1/j). Its right half uses Taylor
estimates at an extra H/2 lookback. The σ fourth moment is used on this coarse window. -/
theorem entry_coarse_scalar_reciprocal_and_attachment_profiles_of_inputs
    (h_fourier_attachment_reciprocal_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹ - 1
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z θ) ∧ markVariance L β θ < ⊤ ∧
    DifferentiableWithinAt ℝ a (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
    timeDeriv L a β =
      (2 * (markVariance L β θ).toReal - R θ - gRate L β * ω β) / phi L β θ ^ 2 ∧
    timeDeriv L reciprocal β = reciprocal β + (1 - a β))
    (h_entry_coarse_early_regime :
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
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_positive_tree_contractions : ∀ (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀),
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let K2 := J ⋆ᵣ₊ τ2
      let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let χ := chiReal L β
      let G := flowG L β
      let ξ2 := xiSqReal L β
      let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2
      let q₂ := clusterAverageReal L β D₂
      let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
      let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
      let wR := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
      lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      interactionSquareDiagram L β < ⊤ ∧ ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0 < ⊤ ∧
      scalarLoss ≤ (3 * susceptibility L β ^ 2 * interactionSquareDiagram L β).toReal ∧
      volumeLoss ≤ (9 * susceptibility L β ^ 4 * interactionSquareDiagram L β +
        24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal ∧
      (let upper := τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)
      ∀ z, upper z < ⊤ ∧ lossPDisp L β z < ⊤ ∧
        0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ (upper z).toReal) ∧
      (
      c₀ ≤ G → c₀ ≤ flowV L β →
      c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
      (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      0 < ξ2 ∧ Summable wR ∧
      scalarLoss / (G ^ 2 * χ ^ 3) +
        volumeLoss / (G ^ 2 * χ ^ 3 * zetaReal L β) +
        (∑' z, wR z) / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L))
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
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
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
    |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
    ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      Cb * entryR L ≤ flowTime L β - Real.log (1 / j) →
      ∀ θ : UnitAddTorus (Fin 6),
        let w := torusFreqNorm θ * corrLength L β
        let R := max 1 w
        R ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
        let ψ := F22.psiAtFrequency L β θ
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        0 < phi L β θ ∧ ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧
        ‖markRayleigh L β θ‖ ≤ C * ψ ∧
        |(phi L β θ)⁻¹ - 1 - w ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
        |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j) := by
  -- The argument is that of the scalar comparison on the provisional history.
  obtain ⟨Cb, K, c, hCb, hK, _, L₀, hL₀, hregime, hclose, _, hmoment⟩ :=
    h_entry_coarse_early_regime
  obtain ⟨Le, hLe, hnear⟩ := hclose (1 / 2) (by norm_num)
  obtain ⟨M, hM, Lm, _, hm⟩ := hmoment 2
  obtain ⟨S, hS, hsig⟩ := Auxiliary612.transient_moment_bounds (4 * M) (by positivity)
  obtain ⟨_, _, htrees⟩ := h_entry_positive_tree_contractions 1 1 zero_lt_one zero_lt_one
  let H := max 1 K
  let k := 432 * (|M + 4 * S| + 1)
  let A := (12 * k + 8) * H
  let D := 216 * H
  let C := 2 * (3 * A + 3 * D)
  have hH : 1 ≤ H := le_max_left _ _
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hKH : K ≤ H := le_max_right _ _
  have hk : 1 ≤ k := by dsimp [k]; linarith [abs_nonneg (M + 4 * S)]
  have hA : 0 < A := mul_pos (by linarith) hHpos
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hDC : D ≤ C := by dsimp only [C]; linarith
  obtain ⟨ε, hε, hsmall⟩ := Auxiliary447.small C hC
  have hlim := Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds
  obtain ⟨Nj, hNj⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε.1))
  refine ⟨Cb, C, hCb, hC, max (max Le Lm) Nj, by omega, ?_⟩
  intro L hL b hb _ hbt j hlook θ w R hfreq ψ
  have hL₁ : 1 ≤ L := by omega
  have hj : 0 < j := entryJ_pos hL₁
  have hjε : j < ε := hNj L (by omega)
  have hj1 : j ≤ 1 := (hjε.trans hε.2).le
  obtain ⟨hlog, hsm, hfreqSmall⟩ := hsmall j ⟨hj, hjε⟩
  have hR : 1 ≤ R := le_max_left _ _
  have hsmR := hfreqSmall R hR hfreq
  have hHsmall : H * j * Real.log (1 / j) ≤ 1 := by
    rw [mul_assoc]
    have hh := mul_le_mul_of_nonneg_left (Auxiliary383.mul_log_le hj) hHpos.le
    have hle := mul_le_mul_of_nonneg_right (show 2 * H ≤ C by
      dsimp only [D] at hDC
      linarith) (Real.sqrt_nonneg j)
    linarith only [hh, hle, hsm]
  obtain ⟨s, hsb, hst, hswindow⟩ := coarse_clock_window hL₁ hb
    (mul_pos hCb (zero_lt_one.trans_le (one_le_entryR hL₁))) (by linarith) hlook
  have hsub (x : ℝ≥0) (hx : x ∈ Icc s b) : (x : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hx.2).trans_lt hb
  have hf (x : ℝ≥0) (hx : x ∈ Icc s b) :
      0 < x ∧ 0 < flowG L x ∧ 0 < xiSqReal L x ∧ |gRate L x| ≤ H * j ∧
      |uRate L x| ≤ H * j ∧
      eta1 L x + (⨆ θ, markVariance L x θ) ≤ ENNReal.ofReal (H * j) ∧
      twoPointMoment L x 4 + sigmaMoment L x 4 ≤ (M + 4 * S) * corrLength L x ^ 4 := by
    obtain ⟨hx0, hxlo, hxhi⟩ := hswindow x hx
    have hxt := hxhi.trans hbt
    have hxs := hsub x hx
    obtain ⟨hEarly, _, _, hreg⟩ := hregime L (by omega)
    obtain ⟨hG, _, hSpos, _, _, _, _, _, _, hrate, hv, _, _, _⟩ :=
      hreg x hxs hxlo hxt
    have hχ : 0 < chiReal L x := chiReal_pos (by simpa using hxs)
    have hξpos : 0 < xiSqReal L x := by
      unfold flowS at hSpos
      simpa only [zero_mul] using (lt_div_iff₀ hχ).mp hSpos
    have hrate' := hrate.trans (mul_le_mul_of_nonneg_right hKH hj.le)
    refine ⟨hx0, hG, hξpos, ?_, ?_, ?_, ?_⟩
    · linarith only [hrate', abs_nonneg (vRate L x), abs_nonneg (uRate L x)]
    · linarith only [hrate', abs_nonneg (vRate L x), abs_nonneg (gRate L x)]
    · apply hv.trans (ENNReal.ofReal_le_ofReal _)
      calc
        K * j ^ 2 ≤ K * j := mul_le_mul_of_nonneg_left
          (by nlinarith only [mul_nonneg hj.le (sub_nonneg.mpr hj1)]) hK.le
        _ ≤ H * j := by gcongr
    have hq := Auxiliary519.qpos hL₁
    have hclose' := hnear L (by omega) x hxs hxlo hxt
    have hscale := abs_le.mp (show |flowS L x / entryQJ L - 1| ≤ 1 / 2 by
      linarith only [hclose', abs_nonneg (flowG L x - 1), abs_nonneg (flowV L x - 1)])
    have hSlo : entryQJ L / 2 ≤ flowS L x := (le_div_iff₀ hq).mp
      (show 1 / 2 ≤ flowS L x / entryQJ L by linarith [hscale.1]) |>.trans_eq' (by ring)
    have hShi : flowS L x ≤ 2 * entryQJ L := (div_le_iff₀ hq).mp
      (show flowS L x / entryQJ L ≤ 2 by linarith [hscale.2])
    have hSc : flowS L x * chiReal L x = xiSqReal L x := by
      unfold flowS
      exact div_mul_cancel₀ _ hχ.ne'
    have hxil : entryQJ L * chiReal L x ≤ 2 * corrLength L x ^ 2 := by
      rw [corrLength_sq, ← hSc]
      nlinarith only [mul_le_mul_of_nonneg_right hSlo hχ.le]
    have hxiu : corrLength L x ^ 2 ≤ 2 * (entryQJ L * chiReal L x) := by
      rw [corrLength_sq, ← hSc]
      nlinarith only [mul_le_mul_of_nonneg_right hShi hχ.le]
    have hμ : twoPointMoment L x 4 ≤ M * corrLength L x ^ 4 :=
      (hm L (by omega) x hxs hxlo hxt).2
    have hμ' : twoPointMoment L x 4 ≤ (4 * M) * (entryQJ L * chiReal L x) ^ 2 := by
      refine hμ.trans ?_
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hxiu 2) hM.le
      nlinarith only [hh]
    have hσ := (hsig hL₁ hxs (hEarly x hxs hxlo hxt) hμ').2
    have hσ' : sigmaMoment L x 4 ≤ (4 * S) * corrLength L x ^ 4 := by
      refine hσ.trans ?_
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hq.le hχ.le) hxil 2) hS.le
      nlinarith only [hh]
    linarith only [hμ, hσ']
  obtain ⟨⟨m, hmwin, hmt⟩, hscale⟩ := scale_window hsb hb hj hHpos hst hHsmall (by
    intro x hx
    obtain ⟨hx0, hG, hξ, _, hu, _, _⟩ := hf x hx
    obtain ⟨_, _, hd, he, he₂, hσ, _⟩ := coarse_spatial_flow hL₁ hx0 (hsub x hx) 2
    exact ⟨hx0, hG, hξ, hu, hd, by linarith only [he, he₂, hσ], he₂⟩)
  let ω (x : ℝ) := (∑' z, (sigmaLaw L x z : ℂ) • mFourier z θ).re
  let a (x : ℝ) := ω x / phi L x.toNNReal θ ^ 2
  let q (x : ℝ) := (phi L x.toNNReal θ)⁻¹ - 1
  let ρ (x : ℝ≥0) := (torusFreqNorm θ * corrLength L x) ^ 2 / 12
  have hq (x : ℝ≥0) : q x = (phi L x θ)⁻¹ - 1 := by simp only [q, Real.toNNReal_coe]
  have hρ (x : ℝ≥0) : 0 ≤ ρ x := by unfold ρ; positivity
  have hρR : ρ b ≤ R ^ 2 / 12 := by
    have hw0 : 0 ≤ w := mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg L b)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 (le_max_right _ _) 2) (by norm_num)
  have he : Real.exp (flowTime L b - flowTime L m) = (Real.sqrt j)⁻¹ := by
    rw [hmt, sub_sub_cancel, Real.exp_half, Real.exp_log (by positivity), one_div, Real.sqrt_inv]
  have he' : Real.exp (flowTime L m - flowTime L b) = Real.sqrt j := by
    rw [← neg_sub, Real.exp_neg, he, inv_inv]
  have hbwin := right_mem_Icc.mpr hsb
  have hsc := scale_error (k := torusFreqNorm θ) hj hD (hf b hbwin).2.2.1 he'
    (hscale m hmwin)
  obtain ⟨hp, hw⟩ := coarse_taylor hL₁ (hf m hmwin).1 (hsub m hmwin) θ
    (hf m hmwin).2.2.2.2.2.2
  obtain ⟨hq₀, ha₀⟩ := initial_ratio hH hj hD hR hk rfl rfl (hρ b) hρR (hρ m)
    hsc hsmR hp hw (hf m hmwin).2.2.2.2.1
  have ha₀' : |a m - 1| ≤ A * (j * ρ m + ρ m ^ 2) := by
    simpa only [a, Real.toNNReal_coe] using ha₀
  rw [← hq] at hq₀
  have hU : (3 * A + 3 * D) * R ^ 4 * Real.sqrt j < 1 := by
    dsimp only [C] at hsmR
    linarith only [hsmR]
  have hi := initial_bound hA hD hj hj1 hR (hρ b) hρR (hρ m) hsc hq₀ ha₀' hU
  -- The initial expansion at the midpoint starts the comparison on the right half.
  have hcmp : |q b - ρ b| ≤ (3 * A + 3 * D) * R ^ 4 * Real.sqrt j ∧
      |a b - a m| ≤ (flowTime L b - flowTime L m) * (D * R ^ 4 * j) := by
    apply window_comparison hmwin.2 hb hj (hρ b) hρR (by positivity) he hi hU
    · intro x hx
      have hxw : x ∈ Icc s b := ⟨hmwin.1.trans hx.1, hx.2⟩
      obtain ⟨_, _, _, hd, hqd, _, heq⟩ :=
        h_fourier_attachment_reciprocal_evolution L hL₁ x (hsub x hxw) θ
      exact ⟨NNReal.coe_pos.mpr (hf x hxw).1, (hf x hxw).2.1, hd, hqd, heq⟩
    · intro x hx hsafe
      have hxw : x ∈ Icc s b := ⟨hmwin.1.trans hx.1, hx.2⟩
      obtain ⟨hx0, hG, _, hg, _, hV, _⟩ := hf x hxw
      have hxs := hsub x hxw
      obtain ⟨_, _, _, _, _, hae, _⟩ := h_fourier_attachment_reciprocal_evolution L hL₁ x hxs θ
      have hloss (z : Fin 6 → ℤ) : 0 ≤ lossRDisp L x z :=
        (htrees L hL₁ x hxs).2.2.2.2.2.2.2.2.1 z |>.2.2.1
      have hR0 := (h_fourier_attachment_reciprocal_evolution L hL₁ x hxs 0).2.1
      have ha0 := (h_fourier_attachment_reciprocal_evolution L hL₁ x hxs 0).2.2.2.2.2.1
      rw [hae]
      apply coarse_derivative_bound hL₁ hx0 hxs θ hj hHpos hR hg hV hloss hR0 ha0
      simpa only [hq, sub_add_cancel, inv_inv] using hsafe x ⟨hx.1, le_rfl⟩
  obtain ⟨hqb, hab⟩ := hcmp
  rw [hmt, sub_sub_cancel] at hab
  have haend := variation_bound hj hlog hA hD hi hab
  have hqend : |(phi L b θ)⁻¹ - 1 - ρ b| ≤ C * R ^ 4 * Real.sqrt j := by
    rw [← hq]
    exact hqb.trans (by dsimp only [C]; gcongr; linarith)
  have hpp : 0 < phi L b θ := inv_pos.mp (by linarith only [hρ b, hsmR, (abs_le.mp hqend).1])
  have haend' : |F22.scalarAttachmentRatio L b θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j) := by
    simpa only [F22.scalarAttachmentRatio, a, ω, Real.toNNReal_coe] using haend
  have hψ : ψ = 1 / (1 + ρ b) := by
    have hnorm : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) w) : EuclideanSpace ℝ (Fin 6))‖ =
        ‖w‖ := PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 w
    change 1 / (1 + ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) w) : EuclideanSpace ℝ (Fin 6))‖ ^ 2 / 12) = _
    rw [hnorm, Real.norm_eq_abs, sq_abs]
  rw [hψ]
  obtain ⟨hpl, hpu, hmark⟩ := coarse_endpoint hb θ hj hH hDC hR (hρ b) hρR hsmR hqend haend'
  exact ⟨(h_fourier_attachment_reciprocal_evolution L hL₁ b hb θ).1, hpp,
    hpl, hpu, hmark, hqend, haend'⟩

end Z6
