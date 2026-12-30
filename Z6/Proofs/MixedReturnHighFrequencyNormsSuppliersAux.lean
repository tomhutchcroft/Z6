module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import Z6.Proofs.RootedTestRefinedTreeNormAux
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Analytic lemmas for the high-frequency norms of the mixed return

The transform of a lattice convolution, the dual Parseval bound, the interpolation of scaled norms
between the exponents one and two, and the frequency integral of a weighted marked energy with a
preliminary envelope below a cut and a tail above it.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2479

/-- The transform of a convolution of absolutely summable families. -/
theorem hat_conv (a b : (Fin 6 → ℤ) → ℝ) (ha : Summable fun x => |a x|)
    (hb : Summable fun x => |b x|) (θ : UnitAddTorus (Fin 6)) :
    ∑' x, (((a ⋆ᵣ₊ b) x : ℝ) : ℂ) • mFourier x θ =
      (∑' x, (a x : ℂ) • mFourier x θ) * ∑' x, (b x : ℂ) • mFourier x θ := by
  have han : Summable fun x => ‖(a x : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ha
  have hb' : Summable fun x => |b (-x)| := hb.comp_injective neg_injective
  have hbn : Summable fun x => ‖(b (-x) : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb'
  have key := (Auxiliary214.conv_transform (fun x => (a x : ℂ)) (fun v => (b (-v) : ℂ)) han hbn θ).2
  have e1 : ∀ y, (((a ⋆ᵣ₊ b) y : ℝ) : ℂ) = ∑' z, (a z : ℂ) * (b (-(z - y)) : ℂ) := by
    intro y
    rw [Auxiliary501.conv_eq, Complex.ofReal_tsum]
    refine tsum_congr fun z => ?_
    rw [neg_sub, Complex.ofReal_mul]
  have e2 : ∑' v, (b (-v) : ℂ) * mFourier (-v) θ = ∑' x, (b x : ℂ) * mFourier x θ :=
    (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun x => (b x : ℂ) * mFourier x θ)
  simp_rw [e1, smul_eq_mul]
  rw [key, e2]

/-- Hölder interpolation of lattice sums between the exponents one and two. -/
theorem tsum_rpow_interp (g : (Fin 6 → ℤ) → ℝ≥0∞) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∑' x, g x ^ p ≤ (∑' x, g x) ^ (2 - p) * (∑' x, g x ^ (2 : ℝ)) ^ (p - 1) := by
  have hpq : (1 / (2 - p)).HolderConjugate (1 / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · simp only [one_div, inv_inv]
      ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure (Fin 6 → ℤ)) hpq
    (f := fun x => g x ^ (2 - p)) (g := fun x => g x ^ (2 * (p - 1)))
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  simp only [lintegral_count, Pi.mul_apply] at h
  have e1 : ∀ x, g x ^ (2 - p) * g x ^ (2 * (p - 1)) = g x ^ p := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith)]
    congr 1
    ring
  have e2 : ∀ x, (g x ^ (2 - p)) ^ (1 / (2 - p)) = g x := by
    intro x
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : (2 - p) ≠ 0), ENNReal.rpow_one]
  have e3 : ∀ x, (g x ^ (2 * (p - 1))) ^ (1 / (p - 1)) = g x ^ (2 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  simp only [e1, e2, e3, one_div_one_div] at h
  exact h

/-- The scaled norm at exponent one is the plain lattice sum. -/
theorem scaledNorm_one_eq (L : ℕ) (β : ℝ≥0) (f : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β 1 f = ∑' x, ‖f x‖ₑ := by
  rw [scaledNorm, eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
  simp

/-- Interpolation of scaled norms between the exponents one and two. -/
theorem scaledNorm_interp (L : ℕ) (β : ℝ≥0) (f : (Fin 6 → ℤ) → ℝ) {a b p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp1 : 1 < p) (hp2 : p < 2)
    (h1 : scaledNorm L β 1 f ≤ ENNReal.ofReal a)
    (h2 : scaledNorm L β 2 f ^ 2 ≤ ENNReal.ofReal b) :
    scaledNorm L β (ENNReal.ofReal p) f ≤
      ENNReal.ofReal ((a ^ (2 - p) * b ^ (p - 1)) ^ (1 / p)) := by
  have hξ := corrLength_nonneg L β
  set ξ := corrLength L β with hξdef
  set g : (Fin 6 → ℤ) → ℝ≥0∞ := fun x => ‖f x‖ₑ with hg
  have hp0 : 0 < p := by linarith
  have hN1 : scaledNorm L β 1 f = ∑' x, g x := scaledNorm_one_eq L β f
  have hN2 : scaledNorm L β 2 f ^ 2 = ENNReal.ofReal (ξ ^ (6 : ℝ)) * ∑' x, g x ^ (2 : ℝ) := by
    rw [scaledNorm, eLpNorm_count_eq_tsum two_ne_zero ENNReal.ofNat_ne_top, mul_pow,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξ _) (by norm_num),
      ← Real.rpow_mul hξ]
    norm_num
    rfl
  have hNp : scaledNorm L β (ENNReal.ofReal p) f ^ p =
      ENNReal.ofReal (ξ ^ (6 * (p - 1))) * ∑' x, g x ^ p := by
    rw [scaledNorm, eLpNorm_count_eq_tsum (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξ _) hp0.le, ← Real.rpow_mul hξ]
    congr 3
    field_simp
  have hS := tsum_rpow_interp g hp1 hp2
  rw [hN1] at h1
  rw [hN2] at h2
  have hpow : scaledNorm L β (ENNReal.ofReal p) f ^ p ≤ ENNReal.ofReal (a ^ (2 - p) * b ^ (p - 1)) := by
    rw [hNp]
    have hsplit : ENNReal.ofReal (ξ ^ (6 * (p - 1))) =
        ENNReal.ofReal (ξ ^ (6 : ℝ)) ^ (p - 1) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξ _) (by linarith), ← Real.rpow_mul hξ]
    calc ENNReal.ofReal (ξ ^ (6 * (p - 1))) * ∑' x, g x ^ p
        ≤ ENNReal.ofReal (ξ ^ (6 : ℝ)) ^ (p - 1) *
            ((∑' x, g x) ^ (2 - p) * (∑' x, g x ^ (2 : ℝ)) ^ (p - 1)) := by
          rw [hsplit]
          gcongr
      _ = (∑' x, g x) ^ (2 - p) *
            (ENNReal.ofReal (ξ ^ (6 : ℝ)) * ∑' x, g x ^ (2 : ℝ)) ^ (p - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
          ring
      _ ≤ ENNReal.ofReal a ^ (2 - p) * ENNReal.ofReal b ^ (p - 1) := by
          gcongr
      _ = ENNReal.ofReal (a ^ (2 - p) * b ^ (p - 1)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg ha (by linarith),
            ENNReal.ofReal_rpow_of_nonneg hb (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  have hq : 0 ≤ a ^ (2 - p) * b ^ (p - 1) := by positivity
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
    ← Real.rpow_mul hq, one_div_mul_cancel hp0.ne', Real.rpow_one]
  exact hpow

/-- At radius at most `t^(-1/8)`, a power `t^a` with `a ≥ 1/2` is below the decaying profile. -/
theorem floor_le {t a ς u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ha : 1 / 2 ≤ a) (hς : 0 ≤ ς)
    (hu : 0 ≤ u) (hut : u ≤ t ^ (-1 / 8 : ℝ)) : t ^ a ≤ 16 * (1 + u) ^ (-4 + ς) := by
  have hR : 1 ≤ t ^ (-1 / 8 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  have h1u : 0 < 1 + u := by linarith
  calc t ^ a ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht1 ha
    _ = 16 * (2 * t ^ (-1 / 8 : ℝ)) ^ (-4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le,
        show (-1 / 8 : ℝ) * (-4) = 1 / 2 by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
      ring
    _ ≤ 16 * (1 + u) ^ (-4 : ℝ) := by
      gcongr 16 * ?_
      exact Real.rpow_le_rpow_of_nonpos h1u (by linarith) (by norm_num)
    _ ≤ 16 * (1 + u) ^ (-4 + ς) := by
      gcongr 16 * ?_
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- The frequency weight is below a power of the radius. -/
theorem weight_le {u T s : ℝ} (hu : 0 ≤ u) (hT : 0 < T) (hs : 0 ≤ s) (hs4 : s ≤ 4) :
    min 1 ((u / T) ^ 4) ≤ T ^ (-s) * (1 + u) ^ s := by
  have hx : 0 ≤ u / T := div_nonneg hu hT.le
  have key : min 1 ((u / T) ^ 4) ≤ (u / T) ^ s := by
    rcases le_total (u / T) 1 with h | h
    · refine (min_le_right _ _).trans ?_
      have : (u / T) ^ (4 : ℕ) = (u / T) ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast]
        norm_num
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_ge' hx h hs hs4
    · exact (min_le_left _ _).trans (Real.one_le_rpow h hs)
  calc _ ≤ (u / T) ^ s := key
    _ ≤ ((1 + u) / T) ^ s := Real.rpow_le_rpow hx (by gcongr; linarith) hs
    _ = T ^ (-s) * (1 + u) ^ s := by
      rw [Real.div_rpow (by linarith) hT.le, Real.rpow_neg hT.le]
      ring

/-- The frequency integral of an integrable radial power is bounded uniformly in the scale. -/
theorem profile_lintegral {ς : ℝ} (hς : 0 < ς) :
    ∃ D > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0), 0 < corrLength L β →
      ∫⁻ θ, ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L β) ^ (-6 - 2 * ς))
        ∂nuMeasure L β ≤ ENNReal.ofReal D := by
  set D := (2 / ((1 : ℝ) * (2 - (-4 - 2 * ς)) / 6 - 1)) ^ (6 / (1 : ℝ)) with hDdef
  have hD : 0 < D := by
    have : 0 < (1 : ℝ) * (2 - (-4 - 2 * ς)) / 6 - 1 := by linarith
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) this) _
  refine ⟨D, hD, fun L β hξ => ?_⟩
  set ξ := corrLength L β with hξdef
  have hpt : ∀ θ, ENNReal.ofReal ((1 + torusFreqNorm θ * ξ) ^ (-6 - 2 * ς)) ≤
      ‖Auxiliary344.profile ξ (-4 - 2 * ς) θ‖ₑ := by
    intro θ
    rw [Real.eNorm_eq_ofReal (Auxiliary344.profile_nonneg ξ _ hξ.le θ)]
    apply ENNReal.ofReal_le_ofReal
    have := Auxiliary344.radial_le_profile ξ (-4 - 2 * ς) hξ.le (by linarith) θ
    convert this using 2
    ring
  have hn := Auxiliary344.profile_norm ξ (-4 - 2 * ς) 1 hξ one_pos (by linarith)
  rw [ENNReal.ofReal_one] at hn
  have hn' := lintegral_eNorm_le_eLpNorm_one.trans hn
  rw [nuMeasure, lintegral_smul_measure, smul_eq_mul]
  calc ENNReal.ofReal (ξ ^ 6) *
        ∫⁻ θ, ENNReal.ofReal ((1 + torusFreqNorm θ * ξ) ^ (-6 - 2 * ς)) ∂volume
      ≤ ENNReal.ofReal (ξ ^ 6) * ENNReal.ofReal (D * ξ ^ (-6 / (1 : ℝ))) := by
        gcongr
        exact (lintegral_mono hpt).trans hn'
    _ = ENNReal.ofReal D := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (-6 / (1 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hξ.le,
          Real.rpow_natCast]
        field_simp

/-- The weighted frequency integral of the squared marked transform, from an envelope
below the cut and a tail bound above it. -/
theorem core {L : ℕ} {b : ℝ≥0} {T Rc A tl ς D : ℝ}
    (hT : 0 < T) (hς : 0 ≤ ς) (hς2 : ς ≤ 1 / 2)
    (hD : ∫⁻ θ, ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L b) ^ (-6 - 2 * ς))
        ∂nuMeasure L b ≤ ENNReal.ofReal D)
    (hq0 : ∀ θ, 0 ≤ (markedKernelHat L b θ).re)
    (henv : ∀ θ, torusFreqNorm θ * corrLength L b ≤ Rc →
      (markedKernelHat L b θ).re ≤ A * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + ς))
    (htail : ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | Rc < torusFreqNorm θ * corrLength L b},
        ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b ≤ ENNReal.ofReal tl) :
    ∫⁻ θ, ENNReal.ofReal (min 1 ((torusFreqNorm θ * corrLength L b / T) ^ 4) *
        (markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b ≤
      ENNReal.ofReal (A ^ 2 * T ^ (-(2 - 4 * ς))) * ENNReal.ofReal D + ENNReal.ofReal tl := by
  set ξ := corrLength L b with hξdef
  have hξ := corrLength_nonneg L b
  have hu0 : ∀ θ, 0 ≤ torusFreqNorm θ * ξ := fun θ =>
    mul_nonneg (by unfold torusFreqNorm; positivity) hξ
  have hcont : Continuous fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ := by
    unfold torusFreqNorm
    fun_prop
  have hAm : MeasurableSet {θ : UnitAddTorus (Fin 6) | Rc < torusFreqNorm θ * ξ} :=
    measurableSet_lt measurable_const hcont.measurable
  rw [← lintegral_add_compl _ hAm, add_comm (ENNReal.ofReal (A ^ 2 * _) * _)]
  refine add_le_add ?_ ?_
  · refine (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_).trans htail
    exact mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  · set s := 2 - 4 * ς with hsdef
    have hpt : ∀ θ ∈ {θ : UnitAddTorus (Fin 6) | Rc < torusFreqNorm θ * ξ}ᶜ,
        ENNReal.ofReal (min 1 ((torusFreqNorm θ * ξ / T) ^ 4) * (markedKernelHat L b θ).re ^ 2) ≤
          ENNReal.ofReal (A ^ 2 * T ^ (-s)) *
            ENNReal.ofReal ((1 + torusFreqNorm θ * ξ) ^ (-6 - 2 * ς)) := by
      intro θ hθ
      have hle : torusFreqNorm θ * ξ ≤ Rc := not_lt.mp hθ
      set u := torusFreqNorm θ * ξ with hudef
      have hu : 0 ≤ u := hu0 θ
      have h1u : 0 < 1 + u := by linarith
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hw := weight_le hu hT (by linarith : 0 ≤ s) (by linarith : s ≤ 4)
      have hq := henv θ hle
      have hq2 : (markedKernelHat L b θ).re ^ 2 ≤ A ^ 2 * (1 + u) ^ (2 * (-4 + ς)) := by
        calc (markedKernelHat L b θ).re ^ 2 ≤ (A * (1 + u) ^ (-4 + ς)) ^ 2 :=
              pow_le_pow_left₀ (hq0 θ) hq 2
          _ = A ^ 2 * (1 + u) ^ (2 * (-4 + ς)) := by
              rw [mul_pow, ← Real.rpow_natCast ((1 + u) ^ (-4 + ς)) 2,
                ← Real.rpow_mul h1u.le]
              congr 2
              push_cast
              ring
      calc min 1 ((u / T) ^ 4) * (markedKernelHat L b θ).re ^ 2
          ≤ (T ^ (-s) * (1 + u) ^ s) * (A ^ 2 * (1 + u) ^ (2 * (-4 + ς))) :=
            mul_le_mul hw hq2 (sq_nonneg _) (by positivity)
        _ = A ^ 2 * T ^ (-s) * ((1 + u) ^ s * (1 + u) ^ (2 * (-4 + ς))) := by ring
        _ = A ^ 2 * T ^ (-s) * (1 + u) ^ (-6 - 2 * ς) := by
            rw [← Real.rpow_add h1u]
            congr 2
            rw [hsdef]
            ring
    calc _ ≤ ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | Rc < torusFreqNorm θ * ξ}ᶜ,
          ENNReal.ofReal (A ^ 2 * T ^ (-s)) *
            ENNReal.ofReal ((1 + torusFreqNorm θ * ξ) ^ (-6 - 2 * ς)) ∂nuMeasure L b :=
          setLIntegral_mono' hAm.compl hpt
      _ ≤ ∫⁻ θ, ENNReal.ofReal (A ^ 2 * T ^ (-s)) *
            ENNReal.ofReal ((1 + torusFreqNorm θ * ξ) ^ (-6 - 2 * ς)) ∂nuMeasure L b :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (A ^ 2 * T ^ (-s)) *
            ∫⁻ θ, ENNReal.ofReal ((1 + torusFreqNorm θ * ξ) ^ (-6 - 2 * ς)) ∂nuMeasure L b :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr

/-- The marked transform is real and nonnegative. -/
theorem q_real {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    markedKernelHat L β θ = ((markedKernelHat L β θ).re : ℂ) ∧
      0 ≤ (markedKernelHat L β θ).re := by
  have hm := mark_residual_and_kernel_identities_of_inputs
    (fun _ hl _ hb => attachment_normalization hl hb)
    (fun _ _ hb θ => fourier_mark_norm hb θ) hL hβ θ
  have h := hm.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [h, Complex.ofReal_re]
  · rw [h, Complex.ofReal_re]
    unfold volumeBiasedReal
    exact div_nonneg (integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Auxiliary214.normalizedVolume_nonneg hβ _) (sq_nonneg _))) (Auxiliary214.chiReal_pos' hβ).le

/-- Dual Parseval: the scaled square norm of a summable family is at most the frequency
square norm of its transform. -/
theorem scaledNorm_two_le_hat (L : ℕ) (β : ℝ≥0) (c : (Fin 6 → ℤ) → ℝ)
    (hc : Summable fun x => |c x|) :
    scaledNorm L β 2 c ≤
      eLpNorm (fun θ => ∑' x, (c x : ℂ) • mFourier x θ) 2 (nuMeasure L β) := by
  have hcn : Summable fun x => ‖(c x : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hc
  have h := scaledNorm_mFourierCoeff_le L β (p := 2) (q := 2)
    (Auxiliary214.continuous_hat (fun x => (c x : ℂ)) hcn).aestronglyMeasurable le_rfl
  simp only [Auxiliary214.mFourierCoeff_hat (fun x => (c x : ℂ)) hcn] at h
  refine le_trans ?_ h
  unfold scaledNorm
  exact mul_le_mul_of_nonneg_left (eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable
    (fun x => by simp)) zero_le

/-- The square of an `L²` norm. -/
theorem sq_eLpNorm_two {μ : Measure (UnitAddTorus (Fin 6))} {f : UnitAddTorus (Fin 6) → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ θ, ‖f θ‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A negative power of the cut radius at the scale `λ^(-13/200)`. -/
theorem T_pow {T d e : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hT : 1 / 2 * d ^ (-(13 / 200) : ℝ) ≤ T) :
    T ^ (-(2 - 4 * e)) ≤ 4 * d ^ (13 / 100 - e) := by
  have hT0 : 0 < 1 / 2 * d ^ (-(13 / 200) : ℝ) := by positivity
  calc T ^ (-(2 - 4 * e)) ≤ (1 / 2 * d ^ (-(13 / 200) : ℝ)) ^ (-(2 - 4 * e)) :=
        Real.rpow_le_rpow_of_nonpos hT0 hT (by linarith)
    _ = 2 ^ (2 - 4 * e) * d ^ (13 / 200 * (2 - 4 * e)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hd0.le,
          Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
        norm_num
        left
        ring_nf
    _ ≤ 2 ^ (2 : ℝ) * d ^ (13 / 100 - e) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          (Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by linarith)) (by positivity)
          (by positivity)
    _ = 4 * d ^ (13 / 100 - e) := by norm_num

/-- Exponent bookkeeping for the interpolated norms. -/
theorem interp_real {v d B ε e p : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hv : d ^ (8 / 25 : ℝ) ≤ v) (hB : 0 ≤ B) (he : 0 < e) (heε : e ≤ ε) (he1 : e ≤ 1 / 100)
    (hp : 3 / 2 ≤ p) (hp' : p ≤ 3 / 2 + e / 2) :
    (v ^ (2 - p) * (B * d ^ (13 / 100 - e) / v) ^ (p - 1)) ^ (1 / p) ≤
      max 1 B * d ^ (13 / 300 - ε) := by
  have hv0 : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hd0 _) hv
  have hp0 : 0 < p := by linarith
  set B' := max 1 B with hB'
  have hB1 : 1 ≤ B' := le_max_left _ _
  have hBB : B ≤ B' := le_max_right _ _
  set α := 13 / 100 - e with hα
  have hα0 : 0 ≤ α := by linarith
  -- the exponent of d after collecting powers
  set E := (8 / 25) * (3 - 2 * p) + α * (p - 1) with hE
  have hX : v ^ (2 - p) * (B * d ^ α / v) ^ (p - 1) ≤ B' ^ (p - 1) * d ^ E := by
    have h1 : v ^ (2 - p) * (B * d ^ α / v) ^ (p - 1) =
        B ^ (p - 1) * v ^ (3 - 2 * p) * d ^ (α * (p - 1)) := by
      rw [Real.div_rpow (by positivity) hv0.le, Real.mul_rpow hB (by positivity),
        ← Real.rpow_mul hd0.le]
      have : v ^ (3 - 2 * p) = v ^ (2 - p) / v ^ (p - 1) := by
        rw [← Real.rpow_sub hv0]
        ring_nf
      rw [this]
      field_simp
    have h2 : v ^ (3 - 2 * p) ≤ d ^ ((8 / 25) * (3 - 2 * p)) := by
      rw [Real.rpow_mul hd0.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd0 _) hv (by linarith)
    rw [h1, hE, Real.rpow_add hd0]
    calc B ^ (p - 1) * v ^ (3 - 2 * p) * d ^ (α * (p - 1))
        ≤ B' ^ (p - 1) * d ^ ((8 / 25) * (3 - 2 * p)) * d ^ (α * (p - 1)) := by
          gcongr
          linarith
      _ = _ := by ring
  have hEp : (13 / 300 - ε) * p ≤ E := by
    have ht : 0 ≤ p - 3 / 2 := by linarith
    nlinarith [mul_nonneg ht (sub_nonneg.2 heε)]
  have hXn : 0 ≤ v ^ (2 - p) * (B * d ^ α / v) ^ (p - 1) := by positivity
  calc (v ^ (2 - p) * (B * d ^ α / v) ^ (p - 1)) ^ (1 / p)
      ≤ (B' ^ (p - 1) * d ^ E) ^ (1 / p) :=
        Real.rpow_le_rpow hXn hX (by positivity)
    _ = B' ^ ((p - 1) / p) * d ^ (E / p) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul hd0.le]
        congr 2 <;> ring
    _ ≤ B' ^ (1 : ℝ) * d ^ (13 / 300 - ε) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hB1 (by
            rw [div_le_one hp0]
            linarith))
          (Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by
            rw [le_div_iff₀ hp0]
            exact hEp)) (by positivity) (by positivity)
    _ = B' * d ^ (13 / 300 - ε) := by rw [Real.rpow_one]

end Auxiliary2479
end Z6
