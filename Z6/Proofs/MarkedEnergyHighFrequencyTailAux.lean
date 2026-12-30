module

public import Mathlib
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.PhiBounds
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.RootedTestRefinedTreeNormAux

/-!
# Estimates for the marked-energy cutoff

ana:row-tail
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary431

abbrev Freq := UnitAddTorus (Fin 6)
abbrev Site := Fin 6 → ℤ

theorem freq_cont : Continuous torusFreqNorm := by
  unfold torusFreqNorm
  fun_prop

theorem freq_nonneg (θ : Freq) : 0 ≤ torusFreqNorm θ := by
  unfold torusFreqNorm
  positivity

theorem q_nonneg {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    0 ≤ (markedKernelHat L β θ).re := by
  have h := mark_residual_and_kernel_identities_of_inputs
    @attachment_normalization (fun _ _ => fourier_mark_norm) hL hβ θ
  rw [h.2.2.2.2.1, Complex.ofReal_re]
  have hζ := Auxiliary214.zetaReal_pos' hβ
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ
    (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) (fun _ => mul_nonneg
      (div_nonneg ENNReal.toReal_nonneg hζ.le) (sq_nonneg _))]
  exact ENNReal.toReal_nonneg

theorem q_cont {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (fun θ => (markedKernelHat L β θ).re) := by
  apply Complex.continuous_re.comp
  apply Auxiliary215.continuous_fourier_series
  refine (Auxiliary75.marked_mass hβ).1.congr fun x => ?_
  exact (Complex.norm_real _).trans (Real.norm_of_nonneg
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) |>.symm

theorem ball_bound {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (r : ℝ) (hr : 0 ≤ r) :
    (nuMeasure L β).real {θ | torusFreqNorm θ * corrLength L β ≤ r} ≤ r ^ 6 := by
  let ξ := corrLength L β
  have hS := Auxiliary269.ball_volume_le hξ hr
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [measureReal_def, nuMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ ξ ^ 6 * (r / (Real.pi * ξ)) ^ 6 := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (r / Real.pi) ^ 6 := by
      rw [← mul_pow]
      congr 1
      field_simp [show ξ ≠ 0 from hξ.ne']
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (div_le_self hr hπ) 6

private theorem scaled_length_eq {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb0 : 0 < b) (hb : ENNReal.ofReal b < criticalIntensity L) :
    corrLength L b.toNNReal = Real.exp ((Real.log (flowS L b) + flowTime L b) / 2) := by
  have hc := chiReal_pos hb
  have hxi : 0 < xiSqReal L b := (div_pos_iff_of_pos_right hc).mp (flowS_pos hL hb0 hb)
  rw [corrLength, Real.coe_toNNReal _ hb0.le]
  apply (Real.log_injOn_pos (Real.sqrt_pos.2 hxi) (Real.exp_pos _))
  rw [Real.log_exp, Real.log_sqrt hxi.le, flowS, Real.log_div hxi.ne' hc.ne', flowTime]
  ring

private theorem cutoff_deriv {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb0 : 0 < (β : ℝ))
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hu : uRate L β ≠ 0) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (k : ℝ) :
    let x := k * corrLength L β
    timeDeriv L (fun a => f (k * corrLength L a.toNNReal)) β =
      deriv f x * x * ((uRate L β + 1) / 2) := by
  intro x
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  let s := fun b : ℝ => Real.log (flowS L b)
  let g := fun b : ℝ => (s b + flowTime L b) / 2
  have he : (fun b : ℝ => k * corrLength L b.toNNReal) =ᶠ[𝓝 (β : ℝ)]
      fun b => k * Real.exp (g b) := by
    filter_upwards [lt_mem_nhds hb0,
      (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb')] with b h0 h
    rw [scaled_length_eq hL h0 h]
  have hx : x = k * Real.exp (g β) := by simpa [x] using he.eq_of_nhds
  have hs : derivWithin s (Ici 0) β ≠ 0 := by
    intro hs
    apply hu
    change timeDeriv L s β = 0
    rw [timeDeriv, hs, zero_div]
  let speed := flowG L β * chiReal L β
  have hspeed : 0 < speed := mul_pos hG (chiReal_pos hb')
  have ds : HasDerivAt s (uRate L β * speed) β :=
    Auxiliary603.hasDerivAt_of_timeDeriv hb0 hb' hG (differentiableWithinAt_of_derivWithin_ne_zero hs)
  have dt : HasDerivAt (flowTime L) speed β := Auxiliary603.hasDerivAt_flowTime hb0 hb'
  have dg : HasDerivAt g ((uRate L β * speed + speed) / 2) β := (ds.add dt).div_const 2
  have de := (dg.exp.const_mul k).congr_of_eventuallyEq he
  have dF : HasDerivAt f (deriv f (k * corrLength L (β : ℝ).toNNReal))
      (k * corrLength L (β : ℝ).toNNReal) := (hf _).hasDerivAt
  have df := dF.comp (β : ℝ) de
  have hd : deriv (fun a : ℝ => f (k * corrLength L a.toNNReal)) (β : ℝ) =
      deriv f x * (k * (Real.exp (g β) * ((uRate L β * speed + speed) / 2))) := by simpa only [Function.comp_def, Real.toNNReal_coe, x] using df.deriv
  rw [timeDeriv_eq _ hb0.le hb', derivWithin_of_mem_nhds (Ici_mem_nhds hb0), hd]
  change _ / speed = _
  rw [hx]
  field_simp

private theorem annulus_forcing {μ : Measure Freq} [IsFiniteMeasure μ] {x q de : Freq → ℝ}
    {D R A : ℝ} {f : ℝ → ℝ} (hR : 0 < R) (hD : 0 < D)
    (hball : μ.real {k | x k ≤ 2 * R} ≤ (2 * R) ^ 6)
    (hc : ∀ s, |deriv f s * s| ≤ D ∧ (s < 1 ∨ 2 < s → deriv f s = 0))
    {H : ℝ} (hde : ∀ k, de k = deriv f (x k / R) * (x k / R) * H) (hH : |H| ≤ 1)
    (hq : ∀ k, 0 ≤ q k) (houter : ∀ k, R ≤ x k → q k ≤ A) :
    |∫ k, de k * q k ^ 2 ∂μ| ≤ D * A ^ 2 * (2 * R) ^ 6 := by
  let B := {k | x k ≤ 2 * R}
  have hs (k : Freq) (hk : k ∉ B) : de k * q k ^ 2 = 0 := by
    have h : 2 < x k / R := (lt_div_iff₀ hR).mpr (lt_of_not_ge hk)
    rw [hde, (hc _).2 (.inr h)]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := D * A ^ 2)
    (measure_lt_top μ B) ?_).trans (mul_le_mul_of_nonneg_left hball (by positivity))
  intro k _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (q k)), hde]
  rcases lt_or_ge (x k) R with hx | hx
  · rw [(hc _).2 (.inl ((div_lt_one hR).mpr hx)), zero_mul, zero_mul, abs_zero, zero_mul]
    positivity
  · rw [abs_mul]
    have hd : |deriv f (x k / R) * (x k / R)| * |H| ≤ D := by
      simpa using mul_le_mul (hc _).1 hH (abs_nonneg _) hD.le
    exact mul_le_mul hd (pow_le_pow_left₀ (hq k) (houter k hx) 2) (sq_nonneg _) hD.le

theorem cutoff_forcing {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb0 : 0 < (β : ℝ))
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hu : uRate L β ≠ 0)
    (hξ : 0 < corrLength L β) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {R D A : ℝ} (hR : 0 < R) (hD : 0 < D)
    (hc : ∀ s, |deriv f s * s| ≤ D ∧ (s < 1 ∨ 2 < s → deriv f s = 0))
    (hH : |(uRate L β + 1) / 2| ≤ 1)
    (houter : ∀ k : Freq, R ≤ torusFreqNorm k * corrLength L β →
      (markedKernelHat L β k).re ≤ A) :
    |∫ k, timeDeriv L (fun u => f (torusFreqNorm k * corrLength L u.toNNReal / R)) β *
        (markedKernelHat L β k).re ^ 2 ∂nuMeasure L β| ≤ D * A ^ 2 * (2 * R) ^ 6 := by
  refine annulus_forcing hR hD (ball_bound hξ _ (by positivity)) hc
    (fun k => ?_) hH (q_nonneg hL hb) houter
  simpa only [div_mul_eq_mul_div] using
    cutoff_deriv hL hb0 hb hG hu hf (torusFreqNorm k / R)

/-- An upper differential inequality with positive damping. -/
theorem damped_energy {a b F : ℝ} (hab : a ≤ b) (hf : 0 ≤ F) {t e T : ℝ → ℝ}
    (ht : ∀ x ∈ Icc a b, HasDerivAt t (T x) x)
    (he : ∀ x ∈ Icc a b, DifferentiableAt ℝ e x)
    (hd : ∀ x ∈ Icc a b, deriv e x ≤ T x * (F - e x / 2)) :
    e b ≤ 2 * F + e a * Real.exp (-(t b - t a) / 2) := by
  let ψ x := (e x - 2 * F) * Real.exp ((t x - t a) / 2)
  have hder (x) (hx : x ∈ Icc a b) :
      HasDerivAt ψ (deriv e x * Real.exp ((t x - t a) / 2) +
        (e x - 2 * F) * (Real.exp ((t x - t a) / 2) * (T x / 2))) x :=
    ((he x hx).hasDerivAt.sub_const (2 * F)).mul (((ht x hx).sub_const (t a)).div_const 2).exp
  have ha : AntitoneOn ψ (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hder x hx').deriv]
    have h := mul_le_mul_of_nonneg_right (hd x hx') (Real.exp_pos ((t x - t a) / 2)).le
    nlinarith
  have h := ha ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [ψ] at h
  simp only [sub_self, zero_div, Real.exp_zero, mul_one] at h
  have hh := (le_div_iff₀ (Real.exp_pos ((t b - t a) / 2))).2 h
  rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_div] at hh
  have ht0 : 0 ≤ Real.exp (-(t b - t a) / 2) := (Real.exp_pos _).le
  nlinarith [mul_nonneg hf ht0]

/-- The direct row term after absorbing a fraction of the cutoff energy. -/
theorem direct_forcing {μ : Measure Freq} {e q b : Freq → ℝ} {n : Freq → ℝ≥0∞}
    {A U : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U)
    (he : ∀ k, 0 ≤ e k ∧ e k ≤ 1) (hq : ∀ k, 0 ≤ q k)
    (hou : ∀ k, e k ≠ 0 → q k ≤ A)
    (hn : ∀ k, n k < ⊤ ∧ ENNReal.ofReal (b k ^ 2) ≤ ENNReal.ofReal (q k) * n k)
    (htr : (∫⁻ k, n k ∂μ) ≤ ENNReal.ofReal U)
    (heI : Integrable (fun k => e k * q k ^ 2) μ) :
    4 * (∫ k, e k * q k * b k ∂μ) ≤ (∫ k, e k * q k ^ 2 ∂μ) / 8 + 32 * A * U := by
  have hpt (k : Freq) : ‖4 * (e k * q k * b k)‖ ≤ e k * q k ^ 2 / 8 + 32 * A * (n k).toReal := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (he k).1,
      abs_of_nonneg (hq k), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    by_cases h : e k = 0
    · simpa [h] using (show 0 ≤ 32 * A * (n k).toReal by positivity)
    have hb : b k ^ 2 ≤ q k * (n k).toReal := by
      have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hn k).1.ne)
        (hn k).2
      rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hq k)] at hh
    have hn' := mul_nonneg (mul_nonneg (he k).1 (by norm_num : (0 : ℝ) ≤ 32))
      (sub_nonneg.mpr (hb.trans (mul_le_mul_of_nonneg_right (hou k h) ENNReal.toReal_nonneg)))
    have he' := mul_nonneg (sub_nonneg.mpr (he k).2)
      (show 0 ≤ 32 * A * (n k).toReal by positivity)
    have hs := mul_nonneg (div_nonneg (he k).1 (by norm_num : (0 : ℝ) ≤ 8))
      (sq_nonneg (q k - 16 * |b k|))
    have hsq : e k * |b k| ^ 2 = e k * b k ^ 2 := by rw [sq_abs]
    nlinarith only [hn', he', hs, hsq]
  have hIe : 0 ≤ ∫ k, e k * q k ^ 2 ∂μ :=
    integral_nonneg fun k => mul_nonneg (he k).1 (sq_nonneg _)
  refine ENNReal.ofReal_le_ofReal_iff (by positivity) |>.1 ?_
  rw [← integral_const_mul]
  calc
    _ ≤ ∫⁻ k, ENNReal.ofReal ‖4 * (e k * q k * b k)‖ ∂μ := by
      simp only [ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (by
        simpa only [← Real.norm_eq_abs, ofReal_norm] using
          (eNorm_integral_le_lintegral_eNorm (μ := μ) (fun k => 4 * (e k * q k * b k))))
    _ ≤ ∫⁻ k, ENNReal.ofReal (e k * q k ^ 2 / 8) + ENNReal.ofReal (32 * A) * n k ∂μ := by
      apply lintegral_mono
      intro k
      refine (ENNReal.ofReal_le_ofReal (hpt k)).trans ?_
      rw [ENNReal.ofReal_add (div_nonneg (mul_nonneg (he k).1 (sq_nonneg _)) (by norm_num)) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * A), ENNReal.ofReal_toReal (hn k).1.ne]
    _ ≤ _ := by
      have hi : Integrable (fun k => e k * q k ^ 2 / 8) μ := heI.div_const 8
      rw [lintegral_add_left' hi.aemeasurable.ennreal_ofReal,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun k => div_nonneg (mul_nonneg (he k).1 (sq_nonneg _)) (by norm_num)),
        integral_div, ENNReal.ofReal_add (by positivity : 0 ≤ (∫ k, e k * q k ^ 2 ∂μ) / 8)
          (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * A)]
      gcongr

theorem tail_le_cutoff {μ : Measure Freq} {x q e : Freq → ℝ} {r : ℝ}
    (hm : MeasurableSet {k | r < x k}) (he : ∀ k, 0 ≤ e k) (h₁ : ∀ k, r < x k → e k = 1)
    (hi : Integrable (fun k => e k * q k ^ 2) μ) :
    (∫⁻ k in {k | r < x k}, ENNReal.ofReal (q k ^ 2) ∂μ) ≤
      ENNReal.ofReal (∫ k, e k * q k ^ 2 ∂μ) := by
  have hh : ∀ k ∈ {k | r < x k}, ENNReal.ofReal (q k ^ 2) =
      ENNReal.ofReal (e k * q k ^ 2) := fun k hk => by rw [h₁ k hk, one_mul]
  rw [lintegral_congr_ae ((ae_restrict_mem hm).mono hh)]
  exact (lintegral_mono' (Measure.restrict_le_self (s := {k | r < x k})) (le_refl _)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun k =>
      mul_nonneg (he k) (sq_nonneg _))).symm

noncomputable abbrev vertexTest (L : ℕ) (β : ℝ≥0) (g : Site → ℝ) (A : Set Site) : ℝ :=
  corrLength L β ^ 6 * (((A.encard : ℝ≥0∞).toReal)⁻¹ *
    ∑' x : A, ∑' y : A, g ((x : Site) - y)) / zetaReal L β

noncomputable abbrev centered (L : ℕ) (β : ℝ≥0) (θ : Freq) : ℝ :=
  volumeBiasedReal L β (finLift fun A =>
    (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
      ‖fourierMark θ (A : Set Site)‖ ^ 2)

private theorem inverse_fourier {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    {w : Freq → ℝ} (hw : Continuous w) :
    let g := fun x => ∫ θ, w θ * (mFourier x θ).re
    (∀ x, g (-x) = g x) ∧ (∃ _hg : Summable (fun x => g x ^ 2),
      scaledNorm L β 2 g ^ 2 ≤ ENNReal.ofReal (∫ θ, w θ ^ 2 ∂nuMeasure L β)) := by
  classical
  intro g
  let F := fun θ : Freq => (w θ : ℂ)
  have hFc : Continuous F := Complex.continuous_ofReal.comp hw
  have hcoeff (x : Site) : g x = (mFourierCoeff F x).re := by
    unfold mFourierCoeff
    change g x = (∫ θ : Freq, mFourier (-x) θ • F θ
      ∂(Measure.pi fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle))).re
    rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    let f := fun θ : Freq => mFourier (-x) θ • F θ
    have hf : Integrable f (volume : Measure Freq) :=
      ((mFourier (-x)).continuous.smul hFc).integrable_of_hasCompactSupport (.of_compactSpace _)
    calc
      g x = ∫ θ, Complex.reCLM (f θ) := by
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        simp [f, F, smul_eq_mul, Complex.mul_re, mFourier_neg, mul_comm]
      _ = Complex.reCLM (∫ θ, f θ) := Complex.reCLM.integral_comp_comm hf
      _ = _ := Complex.reCLM_apply _
  have := Auxiliary214.holder_two
  have hs := eLpNorm_mFourierCoeff_le_tsum (d := Fin 6) hFc.aestronglyMeasurable
    (p := 2) (q := 2) le_rfl ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hFc.aestronglyMeasurable, ENNReal.toReal_ofNat] at hs
  have hs' := (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (1 / 2 : ℝ))).1 hs
  simp only [ENNReal.rpow_two] at hs'
  have he : (∫⁻ k, ‖F k‖ₑ ^ 2) = ENNReal.ofReal (∫ k, w k ^ 2) := by
    have hi : Integrable (fun k => w k ^ 2) (volume : Measure Freq) :=
      (hw.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun k => ?_
    simp only [← Auxiliary214.ofReal_norm_sq, F, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hle : (∑' x, ENNReal.ofReal (g x ^ 2)) ≤ ENNReal.ofReal (∫ k, w k ^ 2) := by
    rw [← he]
    refine (tsum_le_tsum (f := fun x => ENNReal.ofReal (g x ^ 2))
      (g := fun x => ‖mFourierCoeff F x‖ₑ ^ 2) (fun x => ?_)).trans hs'
    change ENNReal.ofReal (g x ^ 2) ≤ ‖mFourierCoeff F x‖ₑ ^ 2
    rw [← Auxiliary214.ofReal_norm_sq, hcoeff, ← sq_abs ((mFourierCoeff F x).re)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have hsum : Summable fun x => g x ^ 2 := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal ((hle.trans_lt ENNReal.ofReal_lt_top).ne)
  have hsum' : (∑' x, g x ^ 2) ≤ ∫ k, w k ^ 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => sq_nonneg _) hsum] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hle
  refine ⟨fun x => ?_, hsum, ?_⟩
  · apply integral_congr_ae
    exact Eventually.of_forall fun θ => by simp [mFourier_neg]
  · rw [Auxiliary215.scaledNorm_two hξ _ hsum, ← ENNReal.ofReal_pow (by positivity), nuMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_pow,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), ← pow_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum' (by positivity))

private theorem phi_norm_power {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {p : ℝ} (hp : 0 < p)
    (hi : Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β)) :
    (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ p =
      ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) := by
  have hφ (θ : Freq) := (phi_bounds hL hb θ).1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    (Auxiliary215.continuous_phi hb).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun θ =>
      Real.rpow_nonneg (hφ θ) _)]
  refine lintegral_congr fun θ => ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (hφ θ), ENNReal.ofReal_rpow_of_nonneg (hφ θ) hp.le]

private theorem biased_square {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set Site → ℝ) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hf : volumeBiased L β (fun A => ENNReal.ofReal (f A ^ 2)) ≤ ENNReal.ofReal P)
    (hg : volumeBiased L β (fun A => ENNReal.ofReal (g A ^ 2)) ≤ ENNReal.ofReal Q) :
    (volumeBiasedReal L β (fun A => f A * g A)) ^ 2 ≤ P * Q := by
  have hχ := Auxiliary214.chiReal_pos' hb
  have ha : ENNReal.ofReal |volumeBiasedReal L β (fun A => f A * g A)| ≤
      volumeBiased L β (fun A => ENNReal.ofReal |f A| * ENNReal.ofReal |g A|) := by
    unfold volumeBiasedReal volumeBiased
    rw [abs_div, abs_of_nonneg hχ.le, ENNReal.ofReal_div_of_pos hχ, Auxiliary214.ofReal_chiReal hb]
    refine ENNReal.div_le_div_right ?_ _
    calc
      _ ≤ ∫⁻ ω, ‖(((cluster ω 0).encard : ℝ≥0∞).toReal) *
          (f (cluster ω 0) * g (cluster ω 0))‖ₑ ∂percolationMeasure L β := by
        simpa only [← Real.norm_eq_abs, ofReal_norm] using
          (eNorm_integral_le_lintegral_eNorm (μ := percolationMeasure L β)
            (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal) *
              (f (cluster ω 0) * g (cluster ω 0))))
      _ = _ := by
        refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono (fun ω hω => ?_))
        simp only [← ofReal_norm, Real.norm_eq_abs, abs_mul, ← ENNReal.ofReal_mul (abs_nonneg _),
          abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hω]
  have hc := Auxiliary214.volumeBiased_cs hb (fun A => ENNReal.ofReal |f A|) (fun A => ENNReal.ofReal |g A|)
  simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at hc
  have he := (pow_le_pow_left' ha 2).trans
    (hc.trans (mul_le_mul' hf hg))
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_mul hP] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP hQ)).mp he

private theorem mark_test_identity {L : ℕ} {β : ℝ≥0} {w : Freq → ℝ}
    (hw : Continuous w) (A : Set Site) :
    (∫ θ, w θ * (normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) ∂nuMeasure L β) =
      vertexTest L β (fun z => ∫ θ, w θ * (mFourier z θ).re) A := by
  classical
  by_cases hA : A.Finite
  · lift A to Finset Site using hA
    simp only [vertexTest, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, Auxiliary214.fourierMark_coe, norm_mul, mul_pow, norm_inv,
      Complex.norm_real, Real.norm_natCast, Auxiliary23.norm_sum_mFourier_sq]
    let g (z : Site) := ∫ θ, w θ * (mFourier z θ).re
    have hsum : (∑' i : (A : Set Site), ∑' j : (A : Set Site), g ((i : Site) - j)) =
        ∑ i ∈ A, ∑ j ∈ A, g (i - j) := by
      have hinner (i : (A : Set Site)) := Finset.tsum_subtype' A fun j => g ((i : Site) - j)
      simp_rw [hinner]
      exact Finset.tsum_subtype' A fun i => ∑ j ∈ A, g (i - j)
    change _ = corrLength L β ^ 6 * ((A.card : ℝ)⁻¹ * (∑' i : (A : Set Site),
      ∑' j : (A : Set Site), g ((i : Site) - j))) / zetaReal L β
    rw [hsum]
    rw [nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have he (θ : Freq) :
        w θ * ((A.card : ℝ) / zetaReal L β * ((A.card : ℝ)⁻¹ ^ 2 *
        ∑ i ∈ A, ∑ j ∈ A, (mFourier (j - i) θ).re)) =
        ((A.card : ℝ)⁻¹ / zetaReal L β) *
          ∑ i ∈ A, ∑ j ∈ A, w θ * (mFourier (j - i) θ).re := by
      simp_rw [Finset.mul_sum]
      rcases eq_or_ne (A.card : ℝ) 0 with h | h
      · simp [h]
      · field_simp
    simp_rw [he]
    have hinter (i j : Site) : Integrable (fun θ => w θ * (mFourier (j - i) θ).re)
        (volume : Measure Freq) :=
      Continuous.integrable_of_hasCompactSupport
        (hw.mul (Complex.continuous_re.comp (mFourier (j - i)).continuous)) (.of_compactSpace _)
    have hy (i : Site) : (∫ θ, ∑ j ∈ A, w θ * (mFourier (j - i) θ).re) =
        ∑ j ∈ A, g (j - i) := integral_finsetSum _ (fun j _ => hinter i j)
    rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ => hinter i j)]
    simp_rw [hy]
    rw [Finset.sum_comm]
    ring
  · have htop : (A.encard : ℝ≥0∞) = ⊤ := by
      rw [Set.encard_eq_top_iff.mpr hA]
      rfl
    simp [vertexTest, normalizedVolume, htop]

private theorem centered_identity {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {w : Freq → ℝ} (hw : Continuous w) :
    let D := fun A => finLift (attachRate L β 1) A - 1
    let g := fun z => ∫ θ, w θ * (mFourier z θ).re
    (∫ θ, w θ * centered L β θ ∂nuMeasure L β) =
      volumeBiasedReal L β (fun A => D A * vertexTest L β g A) := by
  classical
  intro D g
  let μ := percolationMeasure L β
  let mass (A : Set Site) : ℝ := (A.encard : ℝ≥0∞).toReal
  let J (θ : Freq) (A : Set Site) : ℝ :=
    finLift (fun S => (S.card : ℝ) / zetaReal L β * (attachRate L β 1 S - 1) *
      ‖fourierMark θ (S : Set Site)‖ ^ 2) A
  have hJ (θ : Freq) (A : Set Site) :
      J θ A = D A * (normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
    by_cases hA : A.Finite
    · lift A to Finset Site using hA
      simp only [J, D, finLift_coe, normalizedVolume, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe, ENNReal.toReal_natCast]
      ring
    · have htop : (A.encard : ℝ≥0∞) = ⊤ := by rw [Set.encard_eq_top_iff.mpr hA]; rfl
      simp [J, finLift, hA, normalizedVolume, htop]
  have hJm : Measurable (Function.uncurry J) := by
    let : MeasurableSpace (Finset Site) := ⊤
    let : MeasurableSingletonClass (Finset Site) := ⟨fun _ => trivial⟩
    let get (A : Set Site) : Finset Site := if h : A.Finite then h.toFinset else ∅
    have hg : Measurable get := by
      apply (measurable_const (a := (∅ : Finset Site))).measurable_of_countable_ne
      refine Set.Countable.ofPred_finite.mono fun A h => ?_
      by_contra hA
      apply h
      unfold get
      rw [dite_eq_right (show ¬ A.Finite from hA)]
    let F (p : Freq × Finset Site) :=
      (p.2.card : ℝ) / zetaReal L β * (attachRate L β 1 p.2 - 1) *
        ‖fourierMark p.1 (p.2 : Set Site)‖ ^ 2
    have hm : Measurable F := by
      apply measurable_from_prod_countable_left
      intro A
      have hc : Continuous (fun k => fourierMark k (A : Set Site)) := by
        simp only [Auxiliary214.fourierMark_coe]
        exact continuous_const.mul (continuous_finsetSum _ fun a _ => (mFourier a).continuous)
      change Measurable (fun k => (A.card / zetaReal L β * (attachRate L β 1 A - 1)) *
        ‖fourierMark k (A : Set Site)‖ ^ 2)
      exact (continuous_const.mul (hc.norm.pow 2)).measurable
    have hj : Function.uncurry J = fun p : Freq × Set Site => F (p.1, get p.2) := by
      funext p
      by_cases hA : p.2.Finite
      · unfold Function.uncurry J
        rw [finLift, dite_eq_left hA]
        simp [F, get, hA, hA.coe_toFinset]
      · simp [Function.uncurry, J, get, finLift, hA, F]
    rw [hj]
    exact hm.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  have hζ : 0 < zetaReal L β := Auxiliary214.zetaReal_pos' hb
  have hmassm : Measurable (fun ω => mass (cluster ω 0)) :=
    measurable_encard_cluster.ennreal_toReal
  have hmass : Integrable (fun ω => mass (cluster ω 0) ^ 2) μ := by
    have hf := volumeMoment_lt_top hb 2
    unfold volumeMoment at hf
    simpa only [ENNReal.toReal_pow, mass] using integrable_toReal_of_lintegral_ne_top
      (measurable_encard_cluster.pow_const 2).aemeasurable hf.ne
  let U := (flowG L β)⁻¹ + 1
  have hD A : |D A| ≤ U := by
    obtain ⟨ha, hb'⟩ := Auxiliary49.finLift_attachRate_one_bounds hL hb hG A
    apply abs_le.mpr
    have := inv_nonneg.mpr hG.le
    exact ⟨by dsimp [D, U]; linarith, by dsimp [D, U]; linarith⟩
  have hJbound (θ : Freq) (A : Set Site) : ‖J θ A‖ ≤ U * (mass A / zetaReal L β) := by
    have hm : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hζ.le
    have hv : ‖fourierMark θ A‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ A)
    rw [hJ, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg hm (sq_nonneg _))]
    exact mul_le_mul (hD A) (mul_le_of_le_one_right hm hv)
      (mul_nonneg hm (sq_nonneg _)) (by dsimp [U]; positivity)
  let H (θ : Freq) (ω : Bond → Bool) := w θ * (mass (cluster ω 0) * J θ (cluster ω 0))
  have hi : Integrable (Function.uncurry H) ((nuMeasure L β).prod μ) := by
    have hw' := hw.abs.integrable_of_hasCompactSupport (μ := nuMeasure L β) (.of_compactSpace _)
    have hd := hw'.mul_prod (hmass.const_mul (U / zetaReal L β))
    apply hd.mono'
    · exact (hw.measurable.comp measurable_fst |>.mul
        ((hmassm.comp measurable_snd).mul
          (hJm.comp (measurable_fst.prodMk ((Bridge.measurable_cluster 0).comp measurable_snd))))).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      dsimp [Function.uncurry, H]
      rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJbound _ _)
        ENNReal.toReal_nonneg) (abs_nonneg _)).trans_eq ?_
      ring
  unfold volumeBiasedReal
  calc
    (∫ θ, w θ * ((∫ ω, mass (cluster ω 0) * J θ (cluster ω 0) ∂μ) / chiReal L β)
      ∂nuMeasure L β) =
        (∫ θ, ∫ ω, H θ ω ∂μ ∂nuMeasure L β) / chiReal L β := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      dsimp only
      rw [show w θ * ((∫ ω, mass (cluster ω 0) * J θ (cluster ω 0) ∂μ) / chiReal L β) =
        (w θ * ∫ ω, mass (cluster ω 0) * J θ (cluster ω 0) ∂μ) / chiReal L β by ring,
        ← integral_const_mul]
    _ = _ := by
      rw [integral_integral_swap hi]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have he (θ : Freq) : H θ ω = (mass (cluster ω 0) * D (cluster ω 0)) *
          (w θ * (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2)) := by
        dsimp only [H]
        rw [hJ]
        ring
      simp_rw [he, integral_const_mul, mark_test_identity hw]
      ring

private theorem ofReal_square_split (x : ℝ) :
    ENNReal.ofReal (x ^ 2) = (ENNReal.ofReal x) ^ 2 + (ENNReal.ofReal (-x)) ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.ofReal_pow hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), zero_pow (by norm_num), add_zero]
  · rw [← neg_sq x, ENNReal.ofReal_pow (neg_nonneg.mpr hx), ENNReal.ofReal_of_nonpos hx,
      zero_pow (by norm_num), zero_add]

/-- The inverse Fourier test and variance give the centered forcing coefficient. -/
theorem centered_forcing {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hξ : 0 < corrLength L β) {p P A : ℝ} (hp : 0 < p) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hη : eta1 L β ≤ ENNReal.ofReal P)
    (hφ : Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β))
    (htest : ∀ g : Site → ℝ, (∀ x, g (-x) = g x) → Summable (fun x => g x ^ 2) →
      volumeBiased L β (fun S => (ENNReal.ofReal (vertexTest L β g S)) ^ 2) ≤
        (ENNReal.ofReal A * (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) *
          scaledNorm L β 2 g) ^ 2)
    {e q : Freq → ℝ} (he : Continuous e) (hq : Continuous q)
    (he01 : ∀ k, 0 ≤ e k ∧ e k ≤ 1) :
    2 * (∫ k, e k * q k * centered L β k ∂nuMeasure L β) ≤
      (∫ k, e k * q k ^ 2 ∂nuMeasure L β) / 8 +
        16 * (P * A ^ 2 * ∫ k, phi L β k ^ p ∂nuMeasure L β) := by
  let w := fun k => e k * q k
  let D := fun S => finLift (attachRate L β 1) S - 1
  let g := fun z => ∫ θ, w θ * (mFourier z θ).re
  let I := ∫ k, e k * q k ^ 2 ∂nuMeasure L β
  let F := ∫ k, phi L β k ^ p ∂nuMeasure L β
  have hI : 0 ≤ I := integral_nonneg fun k => mul_nonneg (he01 k).1 (sq_nonneg _)
  have hF : 0 ≤ F := integral_nonneg fun k => Real.rpow_nonneg (phi_bounds hL hb k).1 _
  have hw : Continuous w := he.mul hq
  obtain ⟨hge, hgs, hnorm⟩ := inverse_fourier hξ hw
  have hnorm' : scaledNorm L β 2 g ^ 2 ≤ ENNReal.ofReal I := by
    refine hnorm.trans (ENNReal.ofReal_le_ofReal ?_)
    apply integral_mono ((hw.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((he.mul (hq.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
    intro k
    change (e k * q k) ^ 2 ≤ e k * q k ^ 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [(he01 k).1, (he01 k).2, mul_nonneg (he01 k).1 (sub_nonneg.mpr (he01 k).2)])
      (sq_nonneg _)
  -- The two signs recover the full square from the two positive-part squares.
  have htestPos := htest g hge hgs
  have htestNeg := htest (-g) (fun x => congrArg Neg.neg (hge x))
    (by simpa only [Pi.neg_apply, neg_sq] using hgs)
  have hneg (S : Set Site) : vertexTest L β (-g) S = -vertexTest L β g S := by
    simp only [vertexTest, Pi.neg_apply, tsum_neg]
    ring
  have hnormNeg : scaledNorm L β 2 (-g) = scaledNorm L β 2 g := by
    rw [scaledNorm, scaledNorm, eLpNorm_neg]
  rw [hnormNeg] at htestNeg
  simp_rw [hneg] at htestNeg
  have hnormφ : ((eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2)) ^ 2 =
      ENNReal.ofReal F := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show p / 2 * (2 : ℕ) = p by push_cast; ring]
    exact phi_norm_power hL hb hp hφ
  have hbad : volumeBiased L β (fun S => ENNReal.ofReal (D S ^ 2)) ≤ ENNReal.ofReal P := by
    refine le_trans (le_of_eq ?_) hη
    rw [eta1, (attachment_normalization hL hb).2.2.2.1, Auxiliary214.volumeBiased_eq_tsum hb,
      Auxiliary214.volumeBiased_eq_tsum hb]
    apply tsum_congr
    intro S
    simp [D, finLift_coe]
  have hnormTest :
      (ENNReal.ofReal A * eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ^ (p / 2) *
          scaledNorm L β 2 g) ^ 2 ≤ ENNReal.ofReal (A ^ 2 * F * I) := by
    rw [mul_pow, mul_pow, hnormφ, ← ENNReal.ofReal_pow hA,
      ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hF), ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr
  have hgood : volumeBiased L β (fun S => ENNReal.ofReal (vertexTest L β g S ^ 2)) ≤
      ENNReal.ofReal (2 * (A ^ 2 * F * I)) := by
    have heq : volumeBiased L β (fun S => ENNReal.ofReal (vertexTest L β g S ^ 2)) =
        volumeBiased L β (fun S => (ENNReal.ofReal (vertexTest L β g S)) ^ 2) +
          volumeBiased L β (fun S => (ENNReal.ofReal (-vertexTest L β g S)) ^ 2) := by
      simp only [Auxiliary214.volumeBiased_eq_tsum hb, ofReal_square_split, mul_add, tsum_add]
    rw [heq]
    exact (add_le_add (htestPos.trans hnormTest) (htestNeg.trans hnormTest)).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring)
  change 2 * (∫ k, w k * centered L β k ∂nuMeasure L β) ≤ I / 8 + 16 * (P * A ^ 2 * F)
  rw [centered_identity hL hb hG hw]
  have hsq := biased_square hb D (vertexTest L β g) hP (by positivity) hbad hgood
  have hB : 0 ≤ P * A ^ 2 * F := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hsq, sq_nonneg (I / 8 - 16 * (P * A ^ 2 * F))]

private theorem radial_integral {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) :
    ∫ θ, Auxiliary344.profile (corrLength L β) (-9 / 2) θ ∂nuMeasure L β ≤ (24 : ℝ) ^ 6 := by
  let ξ := corrLength L β
  let f := Auxiliary344.profile ξ (-9 / 2)
  have hi : Integrable f (nuMeasure L β) :=
    (Auxiliary344.continuous_profile ξ (-9 / 2) hξ.le).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf (k) : 0 ≤ f k := Auxiliary344.profile_nonneg ξ (-9 / 2) hξ.le k
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (24 : ℝ) ^ 6)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)]
  have he : (∫⁻ k, ENNReal.ofReal (f k) ∂nuMeasure L β) = ∫⁻ k, ‖f k‖ₑ ∂nuMeasure L β :=
    lintegral_congr fun k => by rw [← ofReal_norm, Real.norm_of_nonneg (hf k)]
  rw [he, ← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable, eLpNorm_nuMeasure hξ]
  have hn : eLpNorm f 1 volume ≤ ENNReal.ofReal ((24 : ℝ) ^ 6 * ξ ^ (-6 : ℝ)) := by
    have h := Auxiliary344.profile_norm ξ (-9 / 2) 1 hξ (by norm_num) (by norm_num)
    rw [show 2 / (1 * (2 - -9 / 2) / 6 - 1 : ℝ) = 24 by norm_num,
      div_one, div_one, ENNReal.ofReal_one,
      show (24 : ℝ) ^ (6 : ℝ) = (24 : ℝ) ^ (6 : ℕ) from Real.rpow_natCast _ _] at h
    exact h
  refine (mul_le_mul' le_rfl hn).trans_eq ?_
  norm_num only [ENNReal.toReal_one, inv_one, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hξ,
    add_neg_cancel, Real.rpow_zero, mul_one]

/-- The preliminary envelope integrated between the two target cutoffs. -/
theorem band_energy {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    {q : Freq → ℝ} (hq : Continuous q) (hq0 : ∀ k, 0 ≤ q k)
    {A d : ℝ} (hA : 0 < A) (hd : 0 < d) (hd1 : d ≤ 1)
    (henv : ∀ k, q k ≤ A * ((1 + torusFreqNorm k * corrLength L β) ^ (-4 + 1 / 1000 : ℝ)
      + d ^ (3 / 5 - 1 / 1000 : ℝ))) :
    let x := fun k => torusFreqNorm k * corrLength L β
    let B := {k | d ^ (-1 / 8 : ℝ) < x k ∧ x k ≤ 2 * d ^ (-3 / 20 : ℝ)}
    (∫⁻ k in B, ENNReal.ofReal (q k ^ 2) ∂nuMeasure L β) ≤
      ENNReal.ofReal (2 * A ^ 2 * ((24 : ℝ) ^ 6 + 64) * d ^ (14 / 100 : ℝ)) := by
  intro x B
  let μ := nuMeasure L β
  let P := Auxiliary344.profile (corrLength L β) (-9 / 2)
  let R := d ^ (-3 / 20 : ℝ)
  let r := d ^ (-1 / 8 : ℝ)
  let a : ℝ := 14 / 100
  have hsub : B ⊆ {k | x k ≤ 2 * R} := fun _ hk => hk.2
  have hμ : μ.real B ≤ (2 * R) ^ 6 :=
    (measureReal_mono hsub).trans (ball_bound hξ _ (by positivity))
  have hi : Integrable P μ := (Auxiliary344.continuous_profile _ _ hξ.le).integrable_of_hasCompactSupport
    (.of_compactSpace _)
  have hP := fun k => Auxiliary344.profile_nonneg _ (-9 / 2) hξ.le k
  have hp0 : 0 ≤ d ^ a := by positivity
  have hqI : Integrable (fun k => q k ^ 2) μ :=
    (hq.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hqI.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ k in B, 2 * A ^ 2 * (d ^ a * P k + (d ^ (3 / 5 - 1 / 1000 : ℝ)) ^ 2) ∂μ := by
      have hm : MeasurableSet B := (measurableSet_lt measurable_const
        (freq_cont.mul continuous_const).measurable).inter
          (measurableSet_le (freq_cont.mul continuous_const).measurable measurable_const)
      apply setIntegral_mono_on hqI.integrableOn (((hi.const_mul _).add (integrable_const _)).const_mul _).integrableOn hm
      intro k hk
      have hx : 0 ≤ x k := mul_nonneg (freq_nonneg k) hξ.le
      have hkr : r ≤ 1 + x k := by have hk' : r < x k := hk.1; linarith
      have hrp : (1 + x k) ^ (-749 / 500 : ℝ) ≤ d ^ a := by
        refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd _) hkr (by norm_num)).trans ?_
        rw [← Real.rpow_mul hd.le]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num [a])
      have hp : ((1 + x k) ^ (-4 + 1 / 1000 : ℝ)) ^ 2 ≤ d ^ a * P k := by
        rw [← Real.rpow_mul_natCast (by positivity), show (-4 + 1 / 1000 : ℝ) * (2 : ℕ) =
          -749 / 500 + (-2 + (-9 / 2)) by norm_num, Real.rpow_add (by positivity)]
        exact mul_le_mul hrp (Auxiliary344.radial_le_profile _ _ hξ.le (by norm_num) k)
          (by positivity) hp0
      let U := (1 + x k) ^ (-4 + 1 / 1000 : ℝ)
      let V := d ^ (3 / 5 - 1 / 1000 : ℝ)
      have h : q k ^ 2 ≤ A ^ 2 * (U + V) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (hq0 k) (henv k) 2
      have hsq : (U + V) ^ 2 ≤ 2 * (d ^ a * P k + V ^ 2) := by
        change U ^ 2 ≤ d ^ a * P k at hp
        nlinarith only [hp, sq_nonneg (U - V)]
      change _ ≤ 2 * A ^ 2 * (d ^ a * P k + V ^ 2)
      exact h.trans ((mul_le_mul_of_nonneg_left hsq (sq_nonneg A)).trans_eq (by ring))
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (hi.integrableOn.const_mul _) (integrable_const _),
        integral_const_mul, setIntegral_const, smul_eq_mul]
      have hPr : (∫ k in B, P k ∂μ) ≤ (24 : ℝ) ^ 6 :=
        (setIntegral_le_integral hi (Eventually.of_forall hP)).trans (radial_integral hξ)
      have hfloor : μ.real B * (d ^ (3 / 5 - 1 / 1000 : ℝ)) ^ 2 ≤ 64 * d ^ a := by
        refine (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans ?_
        dsimp [R]
        rw [mul_pow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le,
          mul_assoc, ← Real.rpow_add hd]
        rw [show (2 : ℝ) ^ 6 = 64 by norm_num]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num [a]))
          (by norm_num)
      have hpol := mul_le_mul_of_nonneg_left hPr hp0
      refine (mul_le_mul_of_nonneg_left (add_le_add hpol hfloor)
        (by positivity : 0 ≤ 2 * A ^ 2)).trans_eq ?_
      change _ = 2 * A ^ 2 * ((24 : ℝ) ^ 6 + 64) * d ^ a
      ring

end Z6.Auxiliary431
