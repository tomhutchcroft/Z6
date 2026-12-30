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
import Z6.Foundations.RootedLaw
import Z6.Proofs.MarkedEnergyHighFrequencyTailAux
import Z6.Assembly.PhiBounds
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Concentration.TreeConsumers
import Z6.Proofs.CriticalDistanceIntegralInLogTime

/-!
# Early window high-frequency tail: helpers

Power counting for the high-frequency tail.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

namespace Auxiliary2615

open Auxiliary431

theorem cutoff_control {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : ∀ s ≤ 1, f s = 0) (hf1 : ∀ s ≥ 2, f s = 1) :
    ∃ D > (0 : ℝ), ∀ s, |deriv f s * s| ≤ D ∧
      (s < 1 ∨ 2 < s → deriv f s = 0) := by
  have hc := (hf.continuous_deriv (by norm_num)).mul continuous_id
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s => ?_⟩
  have hz : s < 1 ∨ 2 < s → deriv f s = 0 := by
    rintro (hs | hs)
    · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        ((gt_mem_nhds hs).mono fun y hy => hf0 y (le_of_lt hy))).deriv
    · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        ((lt_mem_nhds hs).mono fun y hy => hf1 y (le_of_lt hy))).deriv
  refine ⟨?_, hz⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · exact le_trans (by simpa [Real.norm_eq_abs] using hD s hs : |deriv f s * s| ≤ D)
      (le_max_left _ _)
  · rw [hz (by simp only [Set.mem_Icc] at hs; grind), zero_mul, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

theorem log_loss {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    1 + Real.log (1 / d) ^ 4 ≤ (1 + 24 * 1000 ^ 4) * d ^ (-1 / 1000 : ℝ) := by
  have hlog : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith))
  have h := Real.pow_div_factorial_le_exp (Real.log (1 / d) / 1000)
    (div_nonneg hlog (by norm_num : (0 : ℝ) ≤ 1000)) 4
  have he : Real.exp (Real.log (1 / d) / 1000) = d ^ (-1 / 1000 : ℝ) := by
    rw [Real.rpow_def_of_pos hd, one_div, Real.log_inv]
    congr 1
    ring
  rw [he] at h
  norm_num [div_pow] at h
  have h1 : 1 ≤ d ^ (-1 / 1000 : ℝ) := by
    rw [← Real.rpow_zero d]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  rw [one_div, Real.log_inv, show (-Real.log d) ^ 4 = Real.log d ^ 4 by ring]
  linarith only [h, h1]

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
    (hsd : DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Ici 0) (β : ℝ))
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (k : ℝ) :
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
  let speed := flowG L β * chiReal L β
  have ds : HasDerivAt s (uRate L β * speed) β :=
    Auxiliary603.hasDerivAt_of_timeDeriv hb0 hb' hG hsd
  have dt : HasDerivAt (flowTime L) speed β := Auxiliary603.hasDerivAt_flowTime hb0 hb'
  have dg : HasDerivAt g ((uRate L β * speed + speed) / 2) β := (ds.add dt).div_const 2
  have de := (dg.exp.const_mul k).congr_of_eventuallyEq he
  have dF : HasDerivAt f (deriv f (k * corrLength L (β : ℝ).toNNReal))
      (k * corrLength L (β : ℝ).toNNReal) := (hf _).hasDerivAt
  have df := dF.comp (β : ℝ) de
  have hd : deriv (fun a : ℝ => f (k * corrLength L a.toNNReal)) (β : ℝ) =
      deriv f x * (k * (Real.exp (g β) * ((uRate L β * speed + speed) / 2))) := by
    simpa only [Function.comp_def, Real.toNNReal_coe, x] using df.deriv
  rw [timeDeriv_eq _ hb0.le hb', derivWithin_of_mem_nhds (Ici_mem_nhds hb0), hd]
  change _ / speed = _
  have hspeed : 0 < speed := mul_pos hG (chiReal_pos hb')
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

/-- The cutoff forcing term, with the differentiability of `log S` supplied directly. -/
theorem cutoff_forcing {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb0 : 0 < (β : ℝ))
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hsd : DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Ici 0) (β : ℝ))
    (hξ : 0 < corrLength L β) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {R D A : ℝ} (hR : 0 < R) (hD : 0 < D)
    (hc : ∀ s, |deriv f s * s| ≤ D ∧ (s < 1 ∨ 2 < s → deriv f s = 0))
    (hH : |(uRate L β + 1) / 2| ≤ 1)
    (houter : ∀ k : UnitAddTorus (Fin 6), R ≤ torusFreqNorm k * corrLength L β →
      (markedKernelHat L β k).re ≤ A) :
    |∫ k, timeDeriv L (fun u => f (torusFreqNorm k * corrLength L u.toNNReal / R)) β *
        (markedKernelHat L β k).re ^ 2 ∂nuMeasure L β| ≤ D * A ^ 2 * (2 * R) ^ 6 := by
  refine annulus_forcing hR hD (ball_bound hξ _ (by positivity)) hc
    (fun k => ?_) hH (q_nonneg hL hb) houter
  simpa only [div_mul_eq_mul_div] using
    cutoff_deriv hL hb0 hb hG hsd hf (torusFreqNorm k / R)

theorem normalized_pow {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ j) =
      ENNReal.ofReal ((volumeMoment L b (j + 1)).toReal / (chiReal L b * zetaReal L b ^ j)) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hζ : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hχ := chiReal_pos hb'
  let Z := ENNReal.ofReal (zetaReal L b) ^ j
  have hZ : Z ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hint : (∫⁻ w0, ((cluster w0 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L b (cluster w0 0)) ^ j ∂percolationMeasure L b) =
      volumeMoment L b (j + 1) / Z := by
    unfold volumeMoment
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun w0 hω => ?_)
    simp only [normalizedVolume]
    rw [← ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg hζ.le), div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos hζ j), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω, ENNReal.ofReal_pow hζ.le, div_eq_mul_inv, ← mul_assoc, pow_succ']
  rw [volumeBiased, hint, ENNReal.ofReal_div_of_pos (mul_pos hχ (pow_pos hζ j)),
    ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_pow hζ.le, chiReal_coe,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hb _).ne,
    ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hZf : Z ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  change volumeMoment L b (j + 1) / Z / susceptibility L b =
    volumeMoment L b (j + 1) / (susceptibility L b * Z)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr hZf) (Or.inr hZ)]
  ac_rfl

theorem vertex_test {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {p C₁ : ℝ} (hp : 3 < p) (hp4 : p ≤ 4) (hC₁ : 0 < C₁)
    (hE3 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal C₁)
    (g : (Fin 6 → ℤ) → ℝ) (hgeven : ∀ x, g (-x) = g x) (hg2 : Summable (fun x => g x ^ 2)) :
    volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) ≤
        (ENNReal.ofReal (Real.sqrt (2 * C₁ + 6) * flowV L β ^ (-p / 4)) *
          (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) *
            scaledNorm L β 2 g) ^ 2 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hV : 0 < flowV L β := flowV_pos hβ'
  by_cases hξ0 : corrLength L β = 0
  · have h0 : (fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) = fun _ => 0 := by
      funext A
      simp [hξ0]
    rw [h0]
    have : volumeBiased L β (fun _ => 0) = 0 := by simp [volumeBiased]
    rw [this]
    exact bot_le
  have hξ : 0 < corrLength L β := lt_of_le_of_ne (corrLength_nonneg L β) (Ne.symm hξ0)
  have hgen := fun a (ha : 0 < a) => Auxiliary215.general_bound hβ hξ hζ hp hp4 g hg2
    (fun a ha gt hgt => four_point_tree_bound hβ g hgeven hg2 ha gt hgt) hE3 ha
  refine le_trans (Auxiliary215.volumeBiased_mono (G := fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal
        (((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2)) fun A => Auxiliary215.ofReal_sq_le _) ?_
  rw [Auxiliary215.scaledNorm_two hξ g hg2]
  have hG0 : 0 ≤ corrLength L β ^ 3 * (∑' x, g x ^ 2) ^ ((1 : ℝ) / 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (tsum_nonneg fun _ => sq_nonneg _) _)
  generalize corrLength L β ^ 3 * (∑' x, g x ^ 2) ^ ((1 : ℝ) / 2) = G₀ at hgen hG0 ⊢
  generalize eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) = Φ at hgen ⊢
  have hp0 : 0 < p := by linarith
  by_cases hz : Φ = 0 ∨ G₀ = 0
  · have hX := Auxiliary215.eq_zero_of_small (C₁ := C₁) fun a ha => (hgen a ha).trans (by
      have : ENNReal.ofReal (a ^ (1 - 4 / p) * G₀ ^ (4 / p)) * Φ ^ 2 = 0 := by
        rcases hz with hΦ0 | hG00
        · rw [hΦ0]; simp
        · rw [hG00, Real.zero_rpow (by positivity)]; simp
      rw [this]; simp)
    rw [hX]
    exact bot_le
  push Not at hz
  obtain ⟨hΦ0, hG00⟩ := hz
  have hGpos : 0 < G₀ := lt_of_le_of_ne hG0 (Ne.symm hG00)
  by_cases hΦt : Φ = ⊤
  · have hc : ENNReal.ofReal (Real.sqrt (2 * C₁ + 6) * flowV L β ^ (-p / 4)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos hV _)
    rw [hΦt, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top hc,
      ENNReal.top_mul (by simpa using hGpos), ENNReal.top_pow two_ne_zero]
    exact le_top
  obtain ⟨φ₀, hφ, rfl⟩ : ∃ φ₀ : ℝ, 0 < φ₀ ∧ Φ = ENNReal.ofReal φ₀ :=
    ⟨Φ.toReal, ENNReal.toReal_pos hΦ0 hΦt, (ENNReal.ofReal_toReal hΦt).symm⟩
  have ha0 : 0 < flowV L β ^ (-p / 4) * φ₀ ^ (p / 2) * G₀ := by positivity
  have h := hgen _ ha0
  rw [Auxiliary215.balance hp hV hφ hGpos hC₁] at h
  exact h

/-- The lookback window `[s₀/32 - K log(1/j), s₀]` lies in the coarse interval `[C_b R, s₀]`
and above time one, for all large ranges. -/
theorem window {Cb Klook : ℝ} (hK : 0 ≤ Klook) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ,
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ t → Cb * entryR L ≤ t ∧ 1 ≤ t := by
  set M : ℝ := 32 * (Klook + |Cb| + 1) with hM
  refine ⟨max 1 ⌈Real.exp M⌉₊, le_max_left _ _, ?_⟩
  intro L hL t ht
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLe : ⌈Real.exp M⌉₊ ≤ L := (le_max_right _ _).trans hL
  have hrcN : L ≤ rangeCount L := by have := two_mul_le_rangeCount L; omega
  have hrc : (L : ℝ) ≤ rangeCount L := by exact_mod_cast hrcN
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hX : M ≤ Real.log (rangeCount L : ℝ) := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos M)
          ((Nat.le_ceil _).trans (by exact_mod_cast hLe))
      _ ≤ _ := Real.log_le_log hLpos hrc
  have hH : Real.log (1 / entryJ L) = Real.log (rangeCount L : ℝ) := by
    rw [one_div, entryJ, inv_inv]
  rw [hH, entryS0_eq] at ht
  rw [entryR_eq]
  set X := Real.log (rangeCount L : ℝ)
  have hCb : Cb ≤ |Cb| := le_abs_self Cb
  have hCb0 : 0 ≤ |Cb| := abs_nonneg Cb
  have hX0 : 32 ≤ X := by linarith
  have hp : (1 + X) * (32 * (Klook + |Cb| + 1)) ≤ (1 + X) * X :=
    mul_le_mul_of_nonneg_left (hM ▸ hX) (by linarith)
  have hc : Cb * (1 + X) ≤ |Cb| * (1 + X) := mul_le_mul_of_nonneg_right hCb (by linarith)
  constructor <;> nlinarith

theorem entryJ_le_one {L : ℕ} (hL : 1 ≤ L) : entryJ L ≤ 1 := by
  unfold entryJ
  have : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL
  exact inv_le_one_of_one_le₀ this

/-- `∫ q φ² ≤ (∫ q² + ∫ φ⁴)/2`, as a lower integral. -/
theorem q_phi_lintegral {L : ℕ} {β : ℝ≥0} {CI C4 : ℝ}
    (hint : Integrable (fun θ => (markedKernelHat L β θ).re ^ 2) (nuMeasure L β))
    (hI : markedSquareIntegral L β ≤ CI)
    (hφi : Integrable (fun θ => phi L β θ ^ (4 : ℝ)) (nuMeasure L β))
    (hφ : (∫ θ, phi L β θ ^ (4 : ℝ) ∂nuMeasure L β) ≤ C4) :
    (∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β) ≤
      ENNReal.ofReal ((CI + C4) / 2) := by
  have h4 : ∀ y : ℝ, y ^ (4 : ℝ) = (y ^ 2) ^ 2 := fun y => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  have hsum : Integrable (fun θ => (markedKernelHat L β θ).re ^ 2 / 2 +
      phi L β θ ^ (4 : ℝ) / 2) (nuMeasure L β) := (hint.div_const 2).add (hφi.div_const 2)
  have hnn : 0 ≤ᵐ[nuMeasure L β] fun θ => (markedKernelHat L β θ).re ^ 2 / 2 +
      phi L β θ ^ (4 : ℝ) / 2 :=
    Eventually.of_forall fun θ => by
      simp only [Pi.zero_apply]
      rw [h4]
      positivity
  calc _ ≤ ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2 / 2 +
        phi L β θ ^ (4 : ℝ) / 2) ∂nuMeasure L β := by
        refine lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_
        rw [h4]
        nlinarith [sq_nonneg ((markedKernelHat L β θ).re - phi L β θ ^ 2)]
    _ = ENNReal.ofReal (∫ θ, ((markedKernelHat L β θ).re ^ 2 / 2 +
        phi L β θ ^ (4 : ℝ) / 2) ∂nuMeasure L β) :=
        (ofReal_integral_eq_lintegral_ofReal hsum hnn).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_add (hint.div_const 2) (hφi.div_const 2), integral_div, integral_div]
        have : (∫ θ, (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β) ≤ CI := hI
        linarith

/-- On `w ≥ j^(-3/20)` the early envelope with `ς = 1/1000` is at most `2 C j^(3/5 - 1/1000)`. -/
theorem outer_bound {j x Cenv q : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (hC : 0 ≤ Cenv)
    (hx : j ^ (-(3 / 20) : ℝ) ≤ x)
    (hq : q ≤ Cenv * ((1 + x) ^ (-4 + 1 / 1000 : ℝ) + j ^ (1 - 1 / 1000 : ℝ))) :
    q ≤ 2 * Cenv * j ^ (3 / 5 - 1 / 1000 : ℝ) := by
  have hR : 0 < j ^ (-(3 / 20) : ℝ) := Real.rpow_pos_of_pos hj _
  have h1 : (1 + x) ^ (-4 + 1 / 1000 : ℝ) ≤ (j ^ (-(3 / 20) : ℝ)) ^ (-4 + 1 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hR (by linarith) (by norm_num)
  have h2 : (j ^ (-(3 / 20) : ℝ)) ^ (-4 + 1 / 1000 : ℝ) ≤ j ^ (3 / 5 - 1 / 1000 : ℝ) := by
    rw [← Real.rpow_mul hj.le]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have h3 : j ^ (1 - 1 / 1000 : ℝ) ≤ j ^ (3 / 5 - 1 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have := mul_le_mul_of_nonneg_left (add_le_add (h1.trans h2) h3) hC
  linarith

theorem cut_scale {j D Cenv : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (hD : 0 ≤ D) :
    D * (2 * Cenv * j ^ (3 / 5 - 1 / 1000 : ℝ)) ^ 2 * (2 * j ^ (-(3 / 20) : ℝ)) ^ 6 ≤
      256 * D * Cenv ^ 2 * j ^ (14 / 100 : ℝ) := by
  have e : D * (2 * Cenv * j ^ (3 / 5 - 1 / 1000 : ℝ)) ^ 2 * (2 * j ^ (-(3 / 20) : ℝ)) ^ 6 =
      256 * D * Cenv ^ 2 * j ^ ((3 / 5 - 1 / 1000) * (2 : ℕ) + (-(3 / 20)) * (6 : ℕ) : ℝ) := by
    rw [Real.rpow_add hj, Real.rpow_mul_natCast hj.le, Real.rpow_mul_natCast hj.le]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num))
    (by positivity)

theorem cent_scale {j V P A Φ Cc Cp : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (hCc : 0 ≤ Cc)
    (hCp : 0 ≤ Cp) (hA : 0 ≤ A) (hV : 1 / 2 ≤ V) (hP : P = Cc * j ^ 2)
    (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ Cp * (1 + Real.log (1 / j) ^ 4)) :
    P * (A * V ^ (-(3001 / 1000) / 4 : ℝ)) ^ 2 * Φ ≤
      4 * Cc * A ^ 2 * Cp * (1 + 24 * 1000 ^ 4) * j ^ (14 / 100 : ℝ) := by
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have hv1 : V ^ (-(3001 / 1000) / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (-(3001 / 1000) / 4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hV (by norm_num)
  have hv2 : (1 / 2 : ℝ) ^ (-(3001 / 1000) / 4 : ℝ) ≤ 2 := by
    calc (1 / 2 : ℝ) ^ (-(3001 / 1000) / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [Real.rpow_neg_one]; norm_num
  have hv : V ^ (-(3001 / 1000) / 4 : ℝ) ≤ 2 := hv1.trans hv2
  have hv0 : 0 ≤ V ^ (-(3001 / 1000) / 4 : ℝ) := Real.rpow_nonneg hV0.le _
  have hΦ' := hΦ.trans (mul_le_mul_of_nonneg_left (log_loss hj hj1) hCp)
  have hjj : j ^ 2 * j ^ (-1 / 1000 : ℝ) ≤ j ^ (14 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hj]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have hAV : (A * V ^ (-(3001 / 1000) / 4 : ℝ)) ^ 2 ≤ 4 * A ^ 2 := by
    have : A * V ^ (-(3001 / 1000) / 4 : ℝ) ≤ A * 2 := mul_le_mul_of_nonneg_left hv hA
    nlinarith [mul_nonneg hA hv0]
  rw [hP]
  calc Cc * j ^ 2 * (A * V ^ (-(3001 / 1000) / 4 : ℝ)) ^ 2 * Φ
      ≤ Cc * j ^ 2 * (4 * A ^ 2) * (Cp * ((1 + 24 * 1000 ^ 4) * j ^ (-1 / 1000 : ℝ))) := by
        gcongr
    _ = 4 * Cc * A ^ 2 * Cp * (1 + 24 * 1000 ^ 4) * (j ^ 2 * j ^ (-1 / 1000 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hjj (by positivity)

theorem dir_scale {j Cenv Cc C4 Φ : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (hCenv : 0 ≤ Cenv)
    (hCc : 0 ≤ Cc) (hC4 : 0 ≤ C4) (hΦ : Φ ≤ C4 * (1 + Real.log (1 / j) ^ 4)) :
    (2 * Cenv * j ^ (3 / 5 - 1 / 1000 : ℝ)) * (4 * ((Cc + Φ) / 2)) ≤
      4 * Cenv * (Cc + C4 * (1 + 24 * 1000 ^ 4)) * j ^ (14 / 100 : ℝ) := by
  have hΦ' := hΦ.trans (mul_le_mul_of_nonneg_left (log_loss hj hj1) hC4)
  have h1 : 1 ≤ j ^ (-1 / 1000 : ℝ) := by
    rw [← Real.rpow_zero j]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have hS : Cc + Φ ≤ (Cc + C4 * (1 + 24 * 1000 ^ 4)) * j ^ (-1 / 1000 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hCc]
  have hjj : j ^ (3 / 5 - 1 / 1000 : ℝ) * j ^ (-1 / 1000 : ℝ) ≤ j ^ (14 / 100 : ℝ) := by
    rw [← Real.rpow_add hj]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have hp : 0 ≤ j ^ (3 / 5 - 1 / 1000 : ℝ) := Real.rpow_nonneg hj.le _
  calc (2 * Cenv * j ^ (3 / 5 - 1 / 1000 : ℝ)) * (4 * ((Cc + Φ) / 2))
      = 4 * Cenv * j ^ (3 / 5 - 1 / 1000 : ℝ) * (Cc + Φ) := by ring
    _ ≤ 4 * Cenv * j ^ (3 / 5 - 1 / 1000 : ℝ) *
        ((Cc + C4 * (1 + 24 * 1000 ^ 4)) * j ^ (-1 / 1000 : ℝ)) := by gcongr
    _ = 4 * Cenv * (Cc + C4 * (1 + 24 * 1000 ^ 4)) *
        (j ^ (3 / 5 - 1 / 1000 : ℝ) * j ^ (-1 / 1000 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hjj (by positivity)

end Auxiliary2615

end Z6
