/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Bootstrap/SquareFixedRangeOfChildrenCube.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
import Z6.Defs.Sec10
import Z6.Assembly.PhiBounds
import Z6.Foundations.ContinuumIntegrals
import Z6.Proofs.EvenKernelFourVertexTest
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-! # Fourier integral estimate for the quantitative square profile -/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology Pointwise

namespace Z6.Auxiliary434

private theorem rescaled_integral {L : ℕ} {β : ℝ≥0}
    (hξ : 0 < corrLength L β) (g : UnitAddTorus (Fin 6) → ℝ) :
    (∫ k, g k ∂nuMeasure L β) =
      (∫ w : EuclideanSpace ℝ (Fin 6) in
        {w | ∀ i, w i ∈ Ioc (-(Real.pi * corrLength L β)) (Real.pi * corrLength L β)},
        g (F19.rescaledTorusFrequency (corrLength L β) w)) /
        (2 * Real.pi) ^ 6 := by
  let ξ := corrLength L β
  let a := 2 * Real.pi * ξ
  let F (w : Fin 6 → ℝ) := g (fun i => ((w i / a : ℝ) : UnitAddCircle))
  let Q : Set (Fin 6 → ℝ) := {w | ∀ i, w i ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)}
  let Q' : Set (Fin 6 → ℝ) := {w | ∀ i, w i ∈ Ioc (-(Real.pi * ξ)) (Real.pi * ξ)}
  have ha : 0 < a := by dsimp [a]; positivity
  have hQ : a • Q = Q' := by
    ext w
    rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
    change (∀ i, -(1 / 2 : ℝ) < a⁻¹ * w i ∧ a⁻¹ * w i ≤ 1 / 2) ↔ w ∈ Q'
    simp_rw [← div_eq_inv_mul, lt_div_iff₀ ha, div_le_iff₀ ha]
    simp only [Q', Set.mem_ofPred_eq, Set.mem_Ioc,
      show -(1 / 2 : ℝ) * a = -(Real.pi * ξ) by unfold a; ring,
      show (1 / 2 : ℝ) * a = Real.pi * ξ by unfold a; ring]
  have hhaar := UnitAddTorus.integral_preimage g
    (fun _ : Fin 6 => -(1 / 2 : ℝ))
  change (∫ k, g k ∂Measure.pi (fun _ : Fin 6 => AddCircle.haarAddCircle)) = _
    at hhaar
  have hdim : Module.finrank ℝ (Fin 6 → ℝ) = 6 := by simp
  have hscale := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin 6 → ℝ)) F Q ha
  rw [hQ, hdim, smul_eq_mul] at hscale
  have hF (v : Fin 6 → ℝ) : F (a • v) = g (fun i => (v i : UnitAddCircle)) := by
    simp only [F, Pi.smul_apply, smul_eq_mul, mul_comm a]
    simp [ha.ne']
  simp_rw [hF] at hscale
  have hre := (PiLp.volume_preserving_toLp (Fin 6)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun w => g (F19.rescaledTorusFrequency ξ w))
    {w : EuclideanSpace ℝ (Fin 6) | ∀ i, w i ∈ Ioc (-(Real.pi * ξ)) (Real.pi * ξ)}
  change (∫ w in Q', F w) =
    (∫ w : EuclideanSpace ℝ (Fin 6) in
      {w | ∀ i, w i ∈ Ioc (-(Real.pi * ξ)) (Real.pi * ξ)},
      g (F19.rescaledTorusFrequency ξ w)) at hre
  rw [nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hξ.le _),
    smul_eq_mul, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, hhaar]
  norm_num only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  change ξ ^ 6 * (∫ v in Q, g (fun i => (v i : UnitAddCircle))) = _
  rw [hscale, ← hre]
  have hp : (2 * Real.pi) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  rw [show a = (2 * Real.pi) * ξ from rfl, mul_pow, mul_inv]
  have hξ0 : ξ ≠ 0 := hξ.ne'
  field_simp [hξ0, hp]

private abbrev Frequency := EuclideanSpace ℝ (Fin 6)

private theorem frequency_eq_norm {ξ : ℝ} (hξ : 0 < ξ) (w : Frequency)
    (hw : ∀ i, w i ∈ Ioc (-(Real.pi * ξ)) (Real.pi * ξ)) :
    torusFreqNorm (F19.rescaledTorusFrequency ξ w) * ξ = ‖w‖ := by
  let a := 2 * Real.pi * ξ
  have ha : 0 < a := by dsimp [a]; positivity
  have hc (i : Fin 6) : ‖((w i / a : ℝ) : UnitAddCircle)‖ = |w i| / a := by
    have he : |w i| / a = |w i / a| := by rw [abs_div, abs_of_nonneg ha.le]
    rw [he]
    apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
    rw [abs_div, abs_of_nonneg ha.le, abs_one, div_le_iff₀ ha]
    have h := hw i
    change -(Real.pi * ξ) < w i ∧ w i ≤ Real.pi * ξ at h
    rw [show 1 / 2 * a = Real.pi * ξ by dsimp [a]; ring, abs_le]
    exact ⟨h.1.le, h.2⟩
  unfold torusFreqNorm F19.rescaledTorusFrequency
  change 2 * Real.pi * Real.sqrt (∑ i, ‖((w i / a : ℝ) : UnitAddCircle)‖ ^ 2) * ξ = ‖w‖
  simp_rw [hc, div_pow, sq_abs]
  rw [← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq ha.le, EuclideanSpace.norm_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  calc
    _ = a * (Real.sqrt (∑ i, w i ^ 2) / a) := by ring
    _ = _ := by field_simp

private theorem fourth_power_error {x w : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |x ^ 4 - (1 / (1 + w ^ 2 / 12)) ^ 4| ≤ 4 * |x⁻¹ - 1 - w ^ 2 / 12| := by
  let y : ℝ := 1 / (1 + w ^ 2 / 12)
  have hy : 0 < y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg w])
  have hid : x ^ 4 - y ^ 4 =
      -(x⁻¹ - 1 - w ^ 2 / 12) * (x * y * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3)) := by
    dsimp [y]
    field_simp
    ring
  change |x ^ 4 - y ^ 4| ≤ _
  have hpoly0 : 0 ≤ x * y * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by positivity
  rw [hid, abs_mul, abs_neg, abs_of_nonneg hpoly0]
  have hpoly : x * y * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) ≤
      1 * 1 * ((1 : ℝ) ^ 3 + 1 ^ 2 * 1 + 1 * 1 ^ 2 + 1 ^ 3) := by gcongr
  norm_num at hpoly
  rw [mul_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)

/-- Compare the compact torus integral with its Euclidean profile and add the two tails. -/
theorem fourier_integral_error {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hL : 1 ≤ L)
    (hξ : 0 < corrLength L β) {Ω E B : ℝ} (hΩ : 0 < Ω)
    (hΩξ : Ω ≤ Real.pi * corrLength L β)
    (hprof : ∀ k, torusFreqNorm k * corrLength L β < Ω →
      |(phi L β k)⁻¹ - 1 - (torusFreqNorm k * corrLength L β) ^ 2 / 12| ≤ E)
    (htail : (∫⁻ k in {k | Ω ≤ torusFreqNorm k * corrLength L β},
      ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal B)
    (hB : 0 ≤ B) :
    |(∫ k, phi L β k ^ 4 ∂nuMeasure L β) - continuumC4| ≤
      (4 * (Real.pi ^ 3 / 6) * Ω ^ 6 * E +
        4 / Ω * (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ))) /
      (2 * Real.pi) ^ 6 + B := by
  let ξ := corrLength L β
  let U : Set (UnitAddTorus (Fin 6)) := {k | torusFreqNorm k * ξ < Ω}
  let S : Set Frequency := Metric.ball 0 Ω
  let Q : Set Frequency := {w | ∀ i, w i ∈ Ioc (-(Real.pi * ξ)) (Real.pi * ξ)}
  let f (k : UnitAddTorus (Fin 6)) := phi L β k ^ 4
  let F (w : Frequency) := f (F19.rescaledTorusFrequency ξ w)
  let P (w : Frequency) := profilePsi w ^ 4
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hfreq : Continuous torusFreqNorm := by unfold torusFreqNorm; fun_prop
  have hU : MeasurableSet U :=
    measurableSet_lt (hfreq.mul continuous_const).measurable measurable_const
  have hQ : MeasurableSet Q := by
    rw [show Q = ⋂ i, (fun w : Frequency => w i) ⁻¹' Ioc (-(Real.pi * ξ)) (Real.pi * ξ) by
      ext w; simp [Q]]
    exact MeasurableSet.iInter fun i => (by fun_prop : Measurable (fun w : Frequency => w i))
      measurableSet_Ioc
  have hSQ : S ⊆ Q := by
    intro w hw j
    have hw' : ‖w‖ < Ω := by simpa [S, Metric.mem_ball, dist_zero_right] using hw
    have hcoord : |w j| ≤ ‖w‖ := PiLp.norm_apply_le (p := 2) w j
    have hh := abs_lt.mp (hcoord.trans_lt (hw'.trans_le hΩξ))
    exact ⟨hh.1, hh.2.le⟩
  have hchart (w : Frequency) (hw : w ∈ Q) :
      F19.rescaledTorusFrequency ξ w ∈ U ↔ w ∈ S := by
    change torusFreqNorm (F19.rescaledTorusFrequency ξ w) * ξ < Ω ↔ _
    rw [frequency_eq_norm hξ w hw]
    simp [S, Metric.mem_ball, dist_zero_right]
  have hcomp : (∫ k in U, f k ∂nuMeasure L β) = (∫ w in S, F w) / (2 * Real.pi) ^ 6 := by
    rw [← integral_indicator hU, rescaled_integral hξ]
    congr 1
    calc
      _ = ∫ w in Q, S.indicator F w := by
        refine setIntegral_congr_fun hQ fun w hw => ?_
        by_cases hs : w ∈ S
        · rw [indicator_of_mem ((hchart w hw).2 hs), indicator_of_mem hs]
        · rw [indicator_of_notMem (fun h => hs ((hchart w hw).1 h)), indicator_of_notMem hs]
      _ = ∫ w in S, F w := by rw [setIntegral_indicator hS, inter_eq_right.mpr hSQ]
  have hf : Integrable f (nuMeasure L β) :=
    (Auxiliary215.continuous_phi hβ).pow 4 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : IntegrableOn F S := by
    have hcont : Continuous F := (Auxiliary215.continuous_phi hβ |>.pow 4).comp (by
      unfold F19.rescaledTorusFrequency
      fun_prop)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Frequency) Ω)).mono_set
      Metric.ball_subset_closedBall
  have hP : Integrable P := by
    simpa only [P, Real.rpow_ofNat] using continuum_integrals.1 4 (by norm_num) |>.1
  have hPnorm : (∫ w, P w) / (2 * Real.pi) ^ 6 = continuumC4 := by
    simpa only [P, Real.rpow_ofNat] using continuum_integrals.2
  have hinner : |(∫ w in S, F w) - ∫ w in S, P w| ≤ 4 * (Real.pi ^ 3 / 6) * Ω ^ 6 * E := by
    rw [← integral_sub hF hP.integrableOn, ← Real.norm_eq_abs]
    have hvol : volume.real S = Ω ^ 6 * (Real.pi ^ 3 / 6) := by
      unfold S Measure.real
      rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp)]
      simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hΩ.le,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi ^ 3 / 6), Nat.factorial]
    have hh : ∀ w ∈ S, ‖F w - P w‖ ≤ 4 * E := by
      intro w hw
      let k := F19.rescaledTorusFrequency ξ w
      have he := frequency_eq_norm (ξ := ξ) hξ w (hSQ hw)
      have hφ := phi_bounds hL hβ k
      have h := (fourth_power_error (hφ.2.2.1.trans_le hφ.2.2.2) hφ.2.1
        (w := torusFreqNorm k * ξ)).trans
          (mul_le_mul_of_nonneg_left (hprof k ((hchart w (hSQ hw)).2 hw)) (by norm_num))
      change |phi L β (F19.rescaledTorusFrequency ξ w) ^ 4 -
        (1 / (1 + (torusFreqNorm (F19.rescaledTorusFrequency ξ w) * ξ) ^ 2 / 12)) ^ 4| ≤ 4 * E at h
      simpa only [Real.norm_eq_abs, F, f, P, profilePsi, he] using h
    calc
      _ ≤ 4 * E * volume.real S := norm_setIntegral_le_of_norm_le_const
        (by simp [S, measure_ball_lt_top]) hh
      _ = _ := by rw [hvol]; ring
  have hPt : (∫ w in Sᶜ, P w) ≤ 4 / Ω * ∫ w : Frequency, profilePsi w ^ (7 / 2 : ℝ) := by
    let g (w : Frequency) := profilePsi w ^ (7 / 2 : ℝ)
    have hg : Integrable g := (continuum_integrals.1 (7 / 2) (by norm_num)).1
    rw [← integral_const_mul]
    refine (setIntegral_mono_on hP.integrableOn (hg.const_mul _).integrableOn hS.compl ?_).trans
      (setIntegral_le_integral (hg.const_mul _) (ae_of_all _ fun _ => by dsimp [g, profilePsi]; positivity))
    intro w hw
    have hrad : Ω ≤ ‖w‖ := by
      simpa [S, Metric.mem_ball, dist_zero_right] using hw
    have hψ : 0 < profilePsi w := by unfold profilePsi; positivity
    have hdec : Real.sqrt (profilePsi w) ≤ 4 / Ω := by
      apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      unfold profilePsi
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ hΩ.le hrad 2]
    calc
      P w = g w * Real.sqrt (profilePsi w) := by
        rw [Real.sqrt_eq_rpow]
        dsimp [P, g]
        rw [← Real.rpow_add hψ, show (7 / 2 + 1 / 2 : ℝ) = 4 by norm_num, Real.rpow_ofNat]
      _ ≤ _ := by rw [mul_comm (4 / Ω)]; gcongr
  have hft : (∫ k in Uᶜ, f k ∂nuMeasure L β) ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by dsimp [f]; positivity)
      hf.integrableOn.aestronglyMeasurable]
    rw [← ENNReal.toReal_ofReal hB]
    have he : Uᶜ = {k | Ω ≤ torusFreqNorm k * corrLength L β} := by
      ext k; simp [U, ξ, not_lt]
    rw [he]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
  have hft0 : 0 ≤ ∫ k in Uᶜ, f k ∂nuMeasure L β := integral_nonneg fun _ => by dsimp [f]; positivity
  have hPt0 : 0 ≤ ∫ w in Sᶜ, P w := integral_nonneg fun _ => by dsimp [P]; positivity
  rw [← integral_add_compl hU hf, hcomp, ← hPnorm, ← integral_add_compl hS hP,
    add_div, show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + b - d by intros; ring,
    ← sub_div]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ 6), abs_of_nonneg hft0,
    abs_of_nonneg (div_nonneg hPt0 (by positivity))]
  rw [add_div]
  linarith [div_le_div_of_nonneg_right hinner (by positivity : 0 ≤ (2 * Real.pi) ^ 6),
    div_le_div_of_nonneg_right hPt (by positivity : 0 ≤ (2 * Real.pi) ^ 6)]

end Z6.Auxiliary434
