module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TripleContactPairMoments

/-!
# Reduction of the marked energy to the cutoff energy (EntryStanding form)

The three-fifths envelope controls both the omitted ball and the moving annulus. The stopped
window controls the logarithmic derivative of the cutoff scale.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977.MarkedEnergyCutoffReduction

abbrev Freq := UnitAddTorus (Fin 6)

private theorem freq_cont : Continuous torusFreqNorm := by
  unfold torusFreqNorm
  fun_prop

private theorem q_nonneg {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    0 ≤ (markedKernelHat L β θ).re := by
  have h := mark_residual_and_kernel_identities_of_inputs
    @attachment_normalization (fun _ _ => fourier_mark_norm) hL hβ θ
  rw [h.2.2.2.2.1, Complex.ofReal_re, volumeBiasedReal]
  have hc := chiReal_pos (L := L) (β := β) (by simpa using hβ)
  refine div_nonneg (integral_nonneg fun w => mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg ?_ (sq_nonneg _))) hc.le
  unfold normalizedVolume zetaReal
  positivity

private theorem q_cont {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (fun θ => (markedKernelHat L β θ).re) :=
  Complex.continuous_re.comp (Auxiliary269.fourier_facts (markedKernel L β)
    (fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Auxiliary75.marked_mass hβ).1).2.1

private theorem ball_bound {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (r : ℝ) (hr : 0 ≤ r) :
    (nuMeasure L β).real {θ | torusFreqNorm θ * corrLength L β ≤ r} ≤ r ^ 6 := by
  rw [measureReal_def, nuMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Auxiliary269.ball_volume_le hξ hr) (by positivity :
    0 ≤ corrLength L β ^ 6)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
    (mul_nonneg hr hξ.le)]

-- A shell of inner radius r ≥ 1 costs at most 64/r.
private theorem radial_integral {μ : Measure Freq} [IsFiniteMeasure μ] {x : Freq → ℝ}
    (hx : Continuous x) (hx0 : ∀ k, 0 ≤ x k)
    (hball : ∀ r : ℝ, 0 ≤ r → μ.real {k | x k ≤ r} ≤ r ^ 6) (R : ℝ) :
    (∫ k in {k | x k ≤ R}, ((1 + x k) ^ 7)⁻¹ ∂μ) ≤ 129 := by
  let B (r : ℝ) := {k | x k ≤ r}
  let f (k : Freq) := ((1 + x k) ^ 7)⁻¹
  have hf : Continuous f := ((continuous_const.add hx).pow 7).inv₀ fun k => by
    have := hx0 k
    exact pow_ne_zero _ (by linarith : (1 + x k) ≠ 0)
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf0 (k : Freq) : 0 ≤ f k := by have := hx0 k; unfold f; positivity
  have aux (n : ℕ) : (∫ k in B (2 ^ n), f k ∂μ) ≤ 129 - 128 / (2 ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      have h := norm_setIntegral_le_of_norm_le_const (f := f) (C := 1)
        (measure_lt_top μ (B 1)) (by
          intro k _
          rw [Real.norm_of_nonneg (hf0 k)]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (hx0 k))))
      have hb : μ.real (B 1) ≤ 1 := by simpa [B] using hball 1 zero_le_one
      rw [Real.norm_eq_abs] at h
      linarith [(abs_le.mp h).2]
    | succ n ih =>
      rw [pow_succ]
      set r : ℝ := 2 ^ n
      have hr : 0 < r := by positivity
      have hs : B r ⊆ B (r * 2) := fun k hk => (show x k ≤ r from hk).trans (by linarith)
      have hm : MeasurableSet (B r) := measurableSet_le hx.measurable measurable_const
      have h := norm_setIntegral_le_of_norm_le_const (f := f) (C := (r ^ 7)⁻¹)
        (measure_lt_top μ (B (r * 2) \ B r)) (by
          intro k hk
          have hkr : r < x k := lt_of_not_ge hk.2
          rw [Real.norm_of_nonneg (hf0 k)]
          simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < r ^ 7)
            (pow_le_pow_left₀ hr.le (by linarith : r ≤ 1 + x k) 7))
      rw [Real.norm_eq_abs, setIntegral_sdiff hm hi.integrableOn hs] at h
      have hm' : μ.real (B (r * 2) \ B r) ≤ (r * 2) ^ 6 :=
        (measureReal_mono Set.sdiff_subset).trans (hball _ (by positivity))
      have h' : (r ^ 7)⁻¹ * μ.real (B (r * 2) \ B r) ≤ 64 / r := by
        refine (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (r ^ 7)⁻¹)).trans_eq ?_
        field_simp
        ring
      have he : 128 / (r * 2) = 64 / r := by ring
      rw [he]
      rw [show 128 / r = 2 * (64 / r) by ring] at ih
      linarith [(abs_le.mp h).2]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  exact (setIntegral_mono_set hi.integrableOn (Eventually.of_forall hf0)
    (Eventually.of_forall fun k hk => (show x k ≤ R from hk).trans hn.le)).trans
    ((aux n).trans (sub_le_self _ (by positivity)))

private theorem envelope_square {ε x q p A : ℝ} (he : ε < 1 / 10) (hx : 0 ≤ x)
    (hq : 0 ≤ q) (hb : q ≤ A * ((1 + x) ^ (-4 + ε) + p)) :
    q ^ 2 ≤ 2 * A ^ 2 * (((1 + x) ^ 7)⁻¹ + p ^ 2) := by
  have h : ((1 + x) ^ (-4 + ε)) ^ 2 ≤ ((1 + x) ^ 7)⁻¹ := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast (1 + x) 7,
      ← Real.rpow_neg (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast
    linarith
  refine (pow_le_pow_left₀ hq hb 2).trans ?_
  rw [mul_pow, mul_assoc]
  have ha : ((1 + x) ^ (-4 + ε) + p) ^ 2 ≤ 2 * (((1 + x) ^ 7)⁻¹ + p ^ 2) := by
    nlinarith [sq_nonneg ((1 + x) ^ (-4 + ε) - p)]
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg A)]

private theorem outer_envelope {ε x q d A : ℝ} (he : 0 < ε) (hes : ε < 1 / 10)
    (hd : 0 < d) (hd1 : d ≤ 1) (hA : 0 < A)
    (hb : q ≤ A * ((1 + x) ^ (-4 + ε) + d ^ (3 / 5 - ε)))
    (hr : d ^ (-3 / 20 : ℝ) ≤ x) :
    q ≤ 2 * A * d ^ (3 / 5 - ε) := by
  have h : (1 + x) ^ (-4 + ε) ≤ d ^ (3 / 5 - ε) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd (-3 / 20))
      (by linarith : d ^ (-3 / 20 : ℝ) ≤ 1 + x) (by linarith : -4 + ε ≤ 0)).trans ?_
    rw [← Real.rpow_mul hd.le]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  linarith [mul_le_mul_of_nonneg_left h hA.le]

private theorem volume_power {d : ℝ} (hd : 0 < d) (ε : ℝ) :
    (d ^ (3 / 5 - ε)) ^ 2 * (2 * d ^ (-3 / 20 : ℝ)) ^ 6 =
      64 * d ^ (3 / 10 - 2 * ε) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le,
    mul_left_comm, ← Real.rpow_add hd]
  push_cast
  rw [show (3 / 5 - ε) * 2 + -3 / 20 * 6 = 3 / 10 - 2 * ε by ring]
  norm_num

private theorem low_energy {μ : Measure Freq} [IsFiniteMeasure μ] {x q e : Freq → ℝ}
    (hx : Continuous x) (hx0 : ∀ k, 0 ≤ x k)
    (hball : ∀ r : ℝ, 0 ≤ r → μ.real {k | x k ≤ r} ≤ r ^ 6)
    (hi : Integrable (fun k => q k ^ 2) μ) (hi' : Integrable (fun k => e k * q k ^ 2) μ)
    {A R p : ℝ} (hR : 0 < R) (hp : p ^ 2 * (2 * R) ^ 6 ≤ 64)
    (hb : ∀ k, q k ^ 2 ≤ 2 * A ^ 2 * (((1 + x k) ^ 7)⁻¹ + p ^ 2))
    (he : ∀ k, 0 ≤ e k) (he1 : ∀ k, 2 * R ≤ x k → e k = 1) :
    (∫ k, q k ^ 2 ∂μ) ≤ 2 * A ^ 2 * (129 + 64) + ∫ k, e k * q k ^ 2 ∂μ := by
  let B := {k | x k ≤ 2 * R}
  let f := fun k => ((1 + x k) ^ 7)⁻¹
  have hf : Continuous f := ((continuous_const.add hx).pow 7).inv₀ fun k =>
    pow_ne_zero _ (by linarith [hx0 k] : 1 + x k ≠ 0)
  have hf' : Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : IntegrableOn (fun k => f k + p ^ 2) B μ := (hf'.add (integrable_const _)).integrableOn
  rw [← sub_le_iff_le_add, ← integral_sub hi hi',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (by
      intro k hk
      rw [he1 k (le_of_not_ge hk), one_mul, sub_self])]
  calc
    _ ≤ ∫ k in B, 2 * A ^ 2 * (f k + p ^ 2) ∂μ := by
      apply integral_mono (hi.sub hi').integrableOn (hj.const_mul _)
      intro k
      exact (sub_le_self _ (mul_nonneg (he k) (sq_nonneg _))).trans (hb k)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hf'.integrableOn (integrable_const _),
        setIntegral_const, smul_eq_mul, mul_comm _ (p ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (radial_integral hx hx0 hball _) ((mul_le_mul_of_nonneg_left
        (hball _ (by positivity)) (sq_nonneg p)).trans hp)

-- Nonzero rates also give differentiability, since Lean uses zero for a
-- derivative at a point of non-differentiability.
private theorem rates {u d l δ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : δ ≤ 1e-5)
    (hu : |u / d + 1 / 2| ≤ δ) (hl : |l / d ^ 2 + 21 / 2| ≤ δ) :
    u ≠ 0 ∧ l ≠ 0 ∧ |(u + 1) / 2 + 3 / 20 * (l / d)| ≤ 3 := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  have hu' : -1 ≤ u / d ∧ u / d < 0 := by constructor <;> linarith
  have hl' : -11 ≤ l / d ^ 2 ∧ l / d ^ 2 < 0 := by constructor <;> linarith
  have hu₃ := (le_div_iff₀ hd).mp hu'.1
  have hu₄ := (div_lt_iff₀ hd).mp hu'.2
  have hl₃ := (le_div_iff₀ (sq_pos_of_pos hd)).mp hl'.1
  have hl₄ := (div_lt_iff₀ (sq_pos_of_pos hd)).mp hl'.2
  have hl₅ : -11 ≤ l / d := (le_div_iff₀ hd).mpr (by nlinarith)
  have hl₆ : l / d < 0 := (div_lt_iff₀ hd).mpr (by linarith)
  exact ⟨ne_of_lt (by linarith), ne_of_lt (by linarith), abs_le.mpr (by constructor <;> linarith)⟩

private theorem scale_eq {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb0 : 0 < b) (hb : ENNReal.ofReal b < criticalIntensity L) (k : ℝ) :
    k * corrLength L b.toNNReal / flowLambda L b.toNNReal ^ (-3 / 20 : ℝ) =
      k * Real.exp ((Real.log (flowS L b) + flowTime L b) / 2 +
        3 / 20 * Real.log (flowLambda L b)) := by
  have hs := flowS_pos hL hb0 hb
  have hc := chiReal_pos hb
  have hd := flowLambda_pos hL hb0 hb
  have hxi : 0 < xiSqReal L b := by
    rw [flowS] at hs
    simpa using (lt_div_iff₀ hc).mp hs
  rw [corrLength, Real.coe_toNNReal _ hb0.le, mul_div_assoc]
  congr 1
  rw [← Real.exp_log (div_pos (Real.sqrt_pos.2 hxi) (Real.rpow_pos_of_pos hd (-3 / 20))),
    Real.log_div (Real.sqrt_pos.2 hxi).ne' (Real.rpow_pos_of_pos hd _).ne',
    Real.log_sqrt hxi.le, Real.log_rpow hd, flowS, Real.log_div hxi.ne' hc.ne', flowTime]
  congr 1
  ring

private theorem cutoff_deriv {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb0 : 0 < (β : ℝ))
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hu : uRate L β ≠ 0) (hl : timeDeriv L (flowLambda L) β ≠ 0)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (k : ℝ) :
    let x := k * corrLength L β / flowLambda L β ^ (-3 / 20 : ℝ)
    timeDeriv L (fun a => f (k * corrLength L a.toNNReal /
      flowLambda L a.toNNReal ^ (-3 / 20 : ℝ))) β =
      deriv f x * x * ((uRate L β + 1) / 2 +
        3 / 20 * (timeDeriv L (flowLambda L) β / flowLambda L β)) := by
  intro x
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hd := flowLambda_pos hL hb0 hb'
  let s := fun b : ℝ => Real.log (flowS L b)
  let g := fun b : ℝ => (s b + flowTime L b) / 2 + 3 / 20 * Real.log (flowLambda L b)
  have he : (fun b : ℝ => k * corrLength L b.toNNReal /
      flowLambda L b.toNNReal ^ (-3 / 20 : ℝ)) =ᶠ[𝓝 (β : ℝ)] fun b => k * Real.exp (g b) := by
    filter_upwards [lt_mem_nhds hb0,
      (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb')] with b h0 h
    exact scale_eq hL h0 h k
  have hx : x = k * Real.exp (g β) := by simpa [x] using he.eq_of_nhds
  unfold uRate at hu ⊢
  simp only [timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds hb0)] at hu hl ⊢
  have ht : deriv (flowTime L) β ≠ 0 := fun h => hu (by rw [h, div_zero])
  have hs : deriv s β ≠ 0 := fun h => hu (by change deriv s β / _ = 0; rw [h, zero_div])
  have hla : deriv (flowLambda L) β ≠ 0 := fun h => hl (by rw [h, zero_div])
  have dg := (((differentiableAt_of_deriv_ne_zero hs).hasDerivAt.add
    (differentiableAt_of_deriv_ne_zero ht).hasDerivAt).div_const 2).add
    (((differentiableAt_of_deriv_ne_zero hla).hasDerivAt.log hd.ne').const_mul (3 / 20))
  have de := (dg.exp.const_mul k).congr_of_eventuallyEq he
  have df := (hf _).hasDerivAt.comp (β : ℝ) de
  dsimp only [Function.comp_def] at df
  rw [df.deriv]
  simp only [Real.toNNReal_coe]
  dsimp [x, g, s] at hx ⊢
  rw [hx]
  field_simp

private theorem profile_control {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ s ≤ 1, f s = 0) (hf1 : ∀ s ≥ 2, f s = 1) :
    ∃ D > (0 : ℝ), ∀ s, |deriv f s * s| ≤ D ∧
      (s < 1 ∨ 2 < s → deriv f s = 0) := by
  have hc := (hf.continuous_deriv (by simp)).mul continuous_id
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
  by_cases hs : s ∈ Set.Icc (1 : ℝ) 2
  · exact le_trans (by simpa [Real.norm_eq_abs] using hD s hs : |deriv f s * s| ≤ D)
      (le_max_left _ _)
  · rw [hz (by simp only [Set.mem_Icc] at hs; grind), zero_mul, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

private theorem annulus {μ : Measure Freq} [IsFiniteMeasure μ] {x q de : Freq → ℝ}
    {D H R A p : ℝ} {f : ℝ → ℝ} (hR : 0 < R) (hD : 0 < D)
    (hball : μ.real {k | x k ≤ 2 * R} ≤ (2 * R) ^ 6)
    (hc : ∀ s, |deriv f s * s| ≤ D ∧ (s < 1 ∨ 2 < s → deriv f s = 0))
    (hde : ∀ k, de k = deriv f (x k / R) * (x k / R) * H) (hH : |H| ≤ 3)
    (hq : ∀ k, 0 ≤ q k) (houter : ∀ k, R ≤ x k → q k ≤ 2 * A * p) :
    |∫ k, de k * q k ^ 2 ∂μ| ≤ 3 * D * (2 * A) ^ 2 * (p ^ 2 * (2 * R) ^ 6) := by
  let B := {k | x k ≤ 2 * R}
  have hs (k : Freq) (hk : k ∉ B) : de k * q k ^ 2 = 0 := by
    have h : 2 < x k / R := (lt_div_iff₀ hR).mpr (lt_of_not_ge hk)
    rw [hde, (hc _).2 (.inr h)]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 3 * D * (2 * A * p) ^ 2)
    (measure_lt_top μ B) ?_).trans ?_
  · intro k _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (q k)), hde]
    rcases lt_or_ge (x k) R with hx | hx
    · rw [(hc _).2 (.inl ((div_lt_one hR).mpr hx)), zero_mul, zero_mul, abs_zero, zero_mul]
      positivity
    · rw [abs_mul]
      exact mul_le_mul ((mul_le_mul (hc _).1 hH (abs_nonneg _) hD.le).trans_eq (mul_comm _ _))
        (pow_le_pow_left₀ (hq k) (houter k hx) 2) (sq_nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_left hball (by positivity :
      0 ≤ 3 * D * (2 * A * p) ^ 2)).trans_eq ?_
    ring

private theorem estimate {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb0 : 0 < (β : ℝ))
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {δ ε A D : ℝ} (hδ : δ ≤ 1e-5) (he : 0 < ε) (hes : ε < 1 / 10)
    (hA : 0 < A) (hD : 0 < D)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hu : |uRate L β / flowLambda L β + 1 / 2| ≤ δ)
    (hl : |timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 + 21 / 2| ≤ δ)
    (henv : ∀ θ : Freq, (markedKernelHat L β θ).re ≤
      A * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (3 / 5 - ε)))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s ≥ 2, f s = 1)
    (hc : ∀ s, |deriv f s * s| ≤ D ∧ (s < 1 ∨ 2 < s → deriv f s = 0)) :
    let R := fun b : ℝ≥0 => flowLambda L b ^ (-3 / 20 : ℝ)
    let e := fun (b : ℝ≥0) (k : Freq) => f (torusFreqNorm k * corrLength L b / R b)
    let de := fun k => timeDeriv L (fun a => e a.toNNReal k) β
    let q := fun k => (markedKernelHat L β k).re
    let C := max (2 * A) (3 * D * (2 * A) ^ 2 * 64)
    Integrable (fun k => e β k * q k ^ 2) (nuMeasure L β) ∧
    Integrable (fun k => de k * q k ^ 2) (nuMeasure L β) ∧
    markedSquareIntegral L β ≤ 2 * A ^ 2 * (129 + 64) +
      (∫ k, e β k * q k ^ 2 ∂nuMeasure L β) ∧
    |∫ k, de k * q k ^ 2 ∂nuMeasure L β| ≤ C * flowLambda L β ^ (3 / 10 - 2 * ε) ∧
    ∀ k : Freq, R β ≤ torusFreqNorm k * corrLength L β →
      q k ≤ C * flowLambda L β ^ (3 / 5 - ε) := by
  intro R e de q C
  let x := fun k => torusFreqNorm k * corrLength L β
  let p := flowLambda L β ^ (3 / 5 - ε)
  let H := (uRate L β + 1) / 2 + 3 / 20 * (timeDeriv L (flowLambda L) β / flowLambda L β)
  have hR : 0 < R β := Real.rpow_pos_of_pos hd _
  have hξ : 0 < corrLength L β := by
    have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
    have hs := flowS_pos hL hb0 hb'
    rw [flowS, lt_div_iff₀ (chiReal_pos hb'), zero_mul] at hs
    exact Real.sqrt_pos.2 hs
  have hx : Continuous x := freq_cont.mul continuous_const
  have hx0 : ∀ k, 0 ≤ x k := fun k =>
    mul_nonneg (by unfold torusFreqNorm; positivity) hξ.le
  have hq := q_nonneg hL hb
  have hqc : Continuous q := q_cont hb
  have houter : ∀ k, R β ≤ x k → q k ≤ 2 * A * p :=
    fun k => outer_envelope he hes hd hd1 hA (henv k)
  obtain ⟨hu', hl', hH⟩ := rates hd hd1 hδ hu hl
  have hde : ∀ k, de k = deriv f (x k / R β) * (x k / R β) * H :=
    fun k => cutoff_deriv hL hb0 hb hu' hl' (hf.differentiable (by simp)) (torusFreqNorm k)
  have hxc : Continuous (fun k => x k / R β) := hx.div_const _
  have hec : Continuous (e β) := hf.continuous.comp hxc
  have hdec : Continuous de := by
    rw [funext hde]
    exact (((hf.continuous_deriv (by simp)).comp hxc).mul hxc).mul continuous_const
  have hi : Integrable (fun k => e β k * q k ^ 2) (nuMeasure L β) :=
    (hec.mul (hqc.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hi, (hdec.mul (hqc.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _),
    ?_, ?_, fun k hk => (houter k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd.le _))⟩
  · have hp : p ^ 2 * (2 * R β) ^ 6 ≤ 64 := by
      rw [show p ^ 2 * (2 * R β) ^ 6 = _ from volume_power hd ε]
      exact mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one hd.le hd1 (by linarith))
    exact low_energy hx hx0 (ball_bound hξ)
      ((hqc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) hi hR hp
      (fun k => envelope_square hes (hx0 k) (hq k) (henv k)) (fun _ => hf0 _)
      (fun _ hk => hf1 _ ((le_div_iff₀ hR).mpr hk))
  · refine (annulus hR hD (ball_bound hξ _ (by positivity)) hc hde hH hq houter).trans ?_
    rw [show p ^ 2 * (2 * R β) ^ 6 = _ from volume_power hd ε, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd.le _)

end Auxiliary2977.MarkedEnergyCutoffReduction

/-- Conditional on the two envelope and window inputs. -/
theorem marked_energy_cutoff_reduction_alt_of_inputs
    (h_marked_and_two_point_fourier_envelopes : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
    δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∀ (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    (∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ κ)) ∧
    (∀ ε > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ (3 / 5 : ℝ))))
    (h_stopped_scale_window : ∀ (W a : ℝ), 0 ≤ W → 0 < a →
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun w A =>
        ∑' C : {C : Set Site // C ∈ clusters w ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
      let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
      let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
    Integrable (fun θ => e β θ * (markedKernelHat L β θ).re ^ 2) (nuMeasure L β) ∧
    Integrable (fun θ => timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2)
      (nuMeasure L β) ∧
    markedSquareIntegral L β ≤ C₀ + I β ∧
    |∫ θ, timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β| ≤
      C * flowLambda L β ^ (3 / 10 - 2 * ε) ∧
    ∀ θ : UnitAddTorus (Fin 6), R β ≤ torusFreqNorm θ * corrLength L β →
      (markedKernelHat L β θ).re ≤ C * flowLambda L β ^ (3 / 5 - ε) := by
  have _ := hη01 0
  obtain ⟨τe₀, hτe₀, henv⟩ := (h_marked_and_two_point_fourier_envelopes Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth).2 ε hε
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hw⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  have hf : ContDiff ℝ ∞ (fun s => η s ^ 2) := hη.pow 2
  obtain ⟨D, hD, hDc⟩ := Auxiliary2977.MarkedEnergyCutoffReduction.profile_control hf
    (fun s hs => by simp [hη₀ s hs]) (fun s hs => by simp [hη₁ s hs])
  refine ⟨τe₀, hτe₀, fun τe hτe hτel Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨A, hA, Le, henv'⟩ := henv τe hτe hτel Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨2 * A ^ 2 * (129 + 64), by positivity, max (2 * A) (3 * D * (2 * A) ^ 2 * 64),
    lt_max_of_lt_left (by positivity), max (max Le Lw) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T H β hβ hs hT
  have hL1 : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLe : Le ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLw : Lw ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have H0 := H.1
  obtain ⟨hd0, hd1⟩ := Auxiliary242.lambda_le_one hL1 hLc H0 hβ hs hT
  have hs1 := Auxiliary269.one_le_entryS0 hL1
  have hs2 : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨-, hwu, hwb⟩ := hw L hLw T H0
  have hβ0 : 0 < (β : ℝ) := by linarith [(hwb β hβ hs2 hT).1]
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨-, hδ', -, hpb⟩ := H0.1
  obtain ⟨-, -, hl, -⟩ := hpb (β : ℝ) β.coe_nonneg hβ' hs2 hT
  exact Auxiliary2977.MarkedEnergyCutoffReduction.estimate hL1 hβ0 hβ hδ' hε hεsmall hA hD hd0 hd1
    (hwu β hβ hs hT).1 hl
    (fun θ => by
      have h := (henv' L hLe T H β hβ hs hT θ).1
      rwa [min_eq_left (by norm_num : (3 / 5 : ℝ) ≤ 1)] at h) hf (fun s => sq_nonneg _)
    (fun s hs => by simp [hη₁ s hs]) hDc

end Z6
