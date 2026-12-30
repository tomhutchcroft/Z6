module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SquareProfileOnInitialHistoryAux
import Z6.Proofs.SquareProfileOnInitialHistoryAux2

/-! # Sublevel estimate for the Fourier square on a window -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2980

private theorem phi_nonneg {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : UnitAddTorus (Fin 6)) : 0 ≤ phi L b k := by
  rw [← fourier_mark_norm hb k, volumeBiasedReal]
  exact div_nonneg (integral_nonneg fun _ => by positivity) (chiReal_pos (by simpa using hb)).le

private theorem corr_length_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb₀ : 0 < (b : ℝ))
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < corrLength L b := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  exact Real.sqrt_pos_of_pos ((div_pos_iff_of_pos_right (chiReal_pos hb')).1 (flowS_pos hL hb₀ hb'))

private theorem fourth_power_split {x y u v m : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hum : u ≤ m) :
    u ^ 4 ≤ 16 * (y / x) ^ 4 * v ^ 4 + (4 * m ^ 2 / x ^ 2) * (x * u - y * v) ^ 2 := by
  by_cases h : x * u ≤ 2 * (y * v)
  · have hle : u ≤ 2 * (y / x) * v := by
      calc
        u ≤ 2 * (y * v) / x := (le_div_iff₀ hx).2 (by linarith)
        _ = _ := by ring
    calc
      u ^ 4 ≤ (2 * (y / x) * v) ^ 4 := pow_le_pow_left₀ hu hle 4
      _ = 16 * (y / x) ^ 4 * v ^ 4 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hle : u ≤ 2 / x * (x * u - y * v) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx]
      linarith
    have hum2 : u ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hu hum 2
    have hdiff2 := pow_le_pow_left₀ hu hle 2
    calc
      u ^ 4 = u ^ 2 * u ^ 2 := by ring
      _ ≤ m ^ 2 * (2 / x * (x * u - y * v)) ^ 2 :=
        mul_le_mul hum2 hdiff2 (sq_nonneg _) (sq_nonneg _)
      _ = (4 * m ^ 2 / x ^ 2) * (x * u - y * v) ^ 2 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem integral_sq_le_of_eLpNorm {d : UnitAddTorus (Fin 6) → ℝ} (hd : Continuous d)
    {D : ℝ} (hD : 0 ≤ D) (h : eLpNorm (fun k => (d k : ℂ)) 2 volume ≤ ENNReal.ofReal D) :
    (∫ k, d k ^ 2) ≤ D ^ 2 := by
  have hdc : Continuous (fun k => (d k : ℂ)) := Complex.continuous_ofReal.comp hd
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := (2 : ℝ≥0))
    (by norm_num) hdc.aestronglyMeasurable
  have hsq : eLpNorm (fun k => (d k : ℂ)) 2 volume ^ 2 =
      ∫⁻ k, ENNReal.ofReal (d k ^ 2) := by
    convert hnorm using 1
    · norm_num [ENNReal.rpow_natCast]
    · apply lintegral_congr
      intro k
      norm_num [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg (d k)), sq_abs]
  have hi : Integrable (fun k => d k ^ 2) volume := (hd.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg D)).1
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ← hsq, ENNReal.ofReal_pow hD]
  exact pow_le_pow_left' h 2

private theorem sublevel_integral {L : ℕ} {β b : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hξb : 0 < corrLength L b) {m Q D : ℝ} (hD : 0 ≤ D)
    (hQ : (∫ k, phi L b k ^ 4 ∂nuMeasure L b) ≤ Q)
    (hDiff : eLpNorm (fun k => (chiReal L β : ℂ) * phiHat L β k -
      (chiReal L b : ℂ) * phiHat L b k) 2 volume ≤ ENNReal.ofReal D) :
    (∫⁻ k in {k | phi L β k ≤ m}, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (16 * Q * (chiReal L b / chiReal L β) ^ 4 *
        (corrLength L β ^ 6 / corrLength L b ^ 6) +
        (4 * m ^ 2 / chiReal L β ^ 2) * corrLength L β ^ 6 * D ^ 2) := by
  let x := chiReal L β
  let y := chiReal L b
  let d := fun k => x * phi L β k - y * phi L b k
  let s := {k | phi L β k ≤ m}
  have hx : 0 < x := chiReal_pos (by simpa using hβ)
  have hy : 0 < y := chiReal_pos (by simpa using hb)
  have hβc := Auxiliary215.continuous_phi hβ
  have hbc := Auxiliary215.continuous_phi hb
  have hdc : Continuous d := (hβc.const_mul x).sub (hbc.const_mul y)
  have hDvol : (∫ k, d k ^ 2) ≤ D ^ 2 := by
    apply integral_sq_le_of_eLpNorm hdc hD
    simpa only [d, x, y, Complex.ofReal_sub, Complex.ofReal_mul, phiHat_eq_ofReal_phi] using hDiff
  have hQi : (∫ k, phi L b k ^ 4) ≤ Q / corrLength L b ^ 6 := by
    apply (le_div_iff₀ (pow_pos hξb 6)).2
    rw [mul_comm]
    simpa only [nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity :
        0 ≤ corrLength L b ^ 6), smul_eq_mul] using hQ
  have hi {p : ℕ} {f : UnitAddTorus (Fin 6) → ℝ} (hf : Continuous f)
      (μ : Measure (UnitAddTorus (Fin 6))) [IsFiniteMeasure μ] : Integrable (fun k => f k ^ p) μ :=
    (hf.pow p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : ∀ k, k ∈ s → phi L β k ^ 4 ≤
      16 * (y / x) ^ 4 * phi L b k ^ 4 + (4 * m ^ 2 / x ^ 2) * d k ^ 2 :=
    fun k hk => fourth_power_split hx hy (phi_nonneg hβ k) hk
  have hsplit : (∫ k in s, phi L β k ^ 4) ≤
      16 * (y / x) ^ 4 * (∫ k, phi L b k ^ 4) + (4 * m ^ 2 / x ^ 2) * ∫ k, d k ^ 2 := by
    calc
      _ ≤ ∫ k in s, (16 * (y / x) ^ 4 * phi L b k ^ 4 + (4 * m ^ 2 / x ^ 2) * d k ^ 2) := by
        exact setIntegral_mono_on (hi hβc _)
          (((hi hbc _).const_mul _).add ((hi hdc _).const_mul _))
          (measurableSet_le hβc.measurable measurable_const) hp
      _ ≤ ∫ k, (16 * (y / x) ^ 4 * phi L b k ^ 4 + (4 * m ^ 2 / x ^ 2) * d k ^ 2) :=
        setIntegral_le_integral (((hi hbc _).const_mul _).add ((hi hdc _).const_mul _))
          (Eventually.of_forall fun _ => by positivity)
      _ = _ := by
        rw [integral_add ((hi hbc _).const_mul _) ((hi hdc _).const_mul _)]
        simp only [integral_const_mul]
  change (∫⁻ k in s, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ _
  rw [nuMeasure, setLIntegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (hi hβc _) (Eventually.of_forall fun _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ corrLength L β ^ 6 *
        (16 * (y / x) ^ 4 * (Q / corrLength L b ^ 6) + (4 * m ^ 2 / x ^ 2) * D ^ 2) :=
      mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add
        (mul_le_mul_of_nonneg_left hQi (by positivity))
        (mul_le_mul_of_nonneg_left hDvol (by positivity)))) (by positivity)
    _ = _ := by dsimp only [x, y]; ring

private theorem chi_mono {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    chiReal L a ≤ chiReal L b := by
  simp only [chiReal_coe]
  exact ENNReal.toReal_mono (susceptibility_lt_top hb).ne (susceptibility_mono L hab)

private theorem corr6 (L : ℕ) (b : ℝ≥0) : corrLength L b ^ 6 = xiSqReal L b ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, corrLength_sq]

/-- Sublevel estimate for the fourth power of the transform on a window. -/
theorem sublevel_window {L : ℕ} (hL : 1 ≤ L) {β₀ β : ℝ≥0} (hββ : β₀ ≤ β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (h0 : 0 < (β₀ : ℝ)) (Q A Gm : ℝ)
    (hQ0 : 0 < Q) (hA1 : 1 ≤ A) (hGm : 0 < Gm)
    (hGmin : ∀ b ∈ Icc (β₀ : ℝ) β, Gm ≤ flowG L b)
    (hamax : ∀ b ∈ Icc (β₀ : ℝ) β, chiReal L b ^ 3 / xiSqReal L b ^ 3 ≤
      A * (chiReal L β ^ 3 / xiSqReal L β ^ 3))
    (hin : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b ∧
      DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b ∧
      ∀ z, DifferentiableWithinAt ℝ (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ∧
        derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ≤
          (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L (b : ℝ).toNNReal w).toReal) ⋆ᵣ₊
            fun w => (twoPoint L (b : ℝ).toNNReal w).toReal)) z)
    (hQ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → β₀ ≤ b → b ≤ β →
      Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
        ∫ k, phi L b k ^ 4 ∂nuMeasure L b ≤ Q)
    {m : ℝ} (hm : 0 ≤ m) :
    (∫⁻ k in {k | phi L β k ≤ m}, ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (32 * Q * A * (chiReal L β₀ / chiReal L β + m / Gm)) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβpos : 0 < (β : ℝ) := h0.trans_le (NNReal.coe_le_coe.mpr hββ)
  have hβ₀c : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hββ) hβ
  let x := chiReal L β
  let x₀ := chiReal L β₀
  have hx : 0 < x := chiReal_pos hβ'
  have hx₀ : 0 < x₀ := chiReal_pos (by simpa using hβ₀c)
  have hx₀x : x₀ ≤ x := chi_mono hββ hβ
  have hCpos : 0 < 32 * Q * A := by positivity
  by_cases hmG : Gm ≤ m
  · obtain ⟨hi, hq⟩ := hQ β hβ hββ le_rfl
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (∫ k, phi L β k ^ 4 ∂nuMeasure L β) ≤ 32 * Q * A * (x₀ / x + m / Gm)
    have hle : 1 ≤ x₀ / x + m / Gm :=
      ((one_le_div hGm).2 hmG).trans (le_add_of_nonneg_left (div_nonneg hx₀.le hx.le))
    refine hq.trans (le_trans ?_ (le_mul_of_one_le_right hCpos.le hle))
    nlinarith [mul_pos hQ0 (zero_lt_one.trans_le hA1)]
  · replace hmG : m < Gm := not_le.mp hmG
    let y := max x₀ (m / Gm * x)
    have hy : 0 < y := hx₀.trans_le (le_max_left _ _)
    have hmx : m / Gm * x ≤ x :=
      mul_le_of_le_one_left hx.le ((div_le_one hGm).2 hmG.le)
    have hyx : y ≤ x := max_le hx₀x hmx
    have hcont : ContinuousOn (chiReal L) (Icc (β₀ : ℝ) β) := by
      intro z hz
      have hzpos : 0 < z := h0.trans_le hz.1
      have hzc : ENNReal.ofReal z < criticalIntensity L :=
        (ENNReal.ofReal_le_ofReal hz.2).trans_lt hβ'
      exact (Auxiliary269.analyticOnNhd_chiReal L z ⟨hzpos, hzc⟩).continuousAt.continuousWithinAt
    obtain ⟨bR, hbR, hbχ⟩ := intermediate_value_Icc (NNReal.coe_le_coe.mpr hββ) hcont
      (show y ∈ Icc (chiReal L β₀) (chiReal L β) from ⟨le_max_left _ _, hyx⟩)
    have hb0R : 0 ≤ bR := (NNReal.coe_nonneg β₀).trans hbR.1
    let b : ℝ≥0 := bR.toNNReal
    have hbc : (b : ℝ) = bR := Real.coe_toNNReal _ hb0R
    have hbβ : b ≤ β := by
      rw [← NNReal.coe_le_coe, hbc]; exact hbR.2
    have hβ₀b : β₀ ≤ b := by
      rw [← NNReal.coe_le_coe, hbc]; exact hbR.1
    have hb : (b : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hbβ) hβ
    have hbχ' : chiReal L b = y := by rw [hbc]; exact hbχ
    have hbpos : 0 < (b : ℝ) := h0.trans_le (NNReal.coe_le_coe.mpr hβ₀b)
    have hξb := corr_length_pos hL hbpos hb
    have hsubI : Icc (b : ℝ) β ⊆ Icc (β₀ : ℝ) β :=
      Icc_subset_Icc_left (NNReal.coe_le_coe.mpr hβ₀b)
    let X := corrLength L β ^ 6
    let Y := corrLength L b ^ 6
    have hX : 0 < X := pow_pos (corr_length_pos hL hβpos hβ) 6
    have hY : 0 < Y := pow_pos hξb 6
    have hxiβ : xiSqReal L β ^ 3 = X := (corr6 L β).symm
    have hxib : xiSqReal L b ^ 3 = Y := (corr6 L b).symm
    let D := 2 * Real.sqrt Q * Real.sqrt (A * (x ^ 3 / xiSqReal L β ^ 3)) / (Gm * Real.sqrt y)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hnorm := diff_eLpNorm_window hL Q A Gm hGm (zero_le_one.trans hA1) hβ hbβ hbpos
      (fun z hz => hGmin z (hsubI hz)) (fun z hz => hamax z (hsubI hz)) hin
      (fun c hc h1 h2 => hQ c hc (hβ₀b.trans h1) h2)
    rw [hbχ'] at hnorm
    have hsub := sublevel_integral hβ hb hξb hD (hQ b hb hβ₀b hbβ).2 (m := m) (by
      simpa only [D, x, hbχ'] using hnorm)
    rw [hbχ'] at hsub
    refine hsub.trans (ENNReal.ofReal_le_ofReal ?_)
    change 16 * Q * (y / x) ^ 4 * (X / Y) + (4 * m ^ 2 / x ^ 2) * X * D ^ 2 ≤
      32 * Q * A * (x₀ / x + m / Gm)
    have hamono : y ^ 3 / Y ≤ A * (x ^ 3 / X) := by
      have h := hamax b ⟨NNReal.coe_le_coe.mpr hβ₀b, NNReal.coe_le_coe.mpr hbβ⟩
      rw [hbχ', hxib] at h
      rw [← hxiβ]
      exact h
    have hQnn : 0 ≤ Q := hQ0.le
    have hApos : 0 < A := zero_lt_one.trans_le hA1
    have hfirst : 16 * Q * (y / x) ^ 4 * (X / Y) ≤ 16 * Q * A * (y / x) := by
      calc
        _ = (16 * Q * (y / x)) * ((y ^ 3 / Y) / (x ^ 3 / X)) := by
          field_simp
        _ ≤ (16 * Q * (y / x)) * A := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith only [hamono]
        _ = _ := by ring
    have hr : m / Gm ≤ y / x := (le_div_iff₀ hx).2 (le_max_right _ _)
    have hsecond : (4 * m ^ 2 / x ^ 2) * X * D ^ 2 ≤ 16 * Q * A * (y / x) := by
      have hDsq : D ^ 2 = 4 * Q * (A * (x ^ 3 / X)) / (Gm ^ 2 * y) := by
        dsimp only [D]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hQnn,
          Real.sq_sqrt (mul_nonneg hApos.le (div_nonneg (pow_nonneg hx.le 3)
            (by rw [hxiβ]; exact hX.le))), mul_pow, Real.sq_sqrt hy.le, hxiβ]
        ring
      calc
        _ = 16 * Q * A * ((m / Gm) ^ 2 / (y / x)) := by
          rw [hDsq]
          field_simp
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (div_pos hy hx), ← sq]
          exact pow_le_pow_left₀ (div_nonneg hm hGm.le) hr 2
    have hyr : y / x ≤ x₀ / x + m / Gm := by
      rw [div_le_iff₀ hx, add_mul, div_mul_cancel₀ x₀ hx.ne']
      exact max_le (le_add_of_nonneg_right (mul_nonneg (div_nonneg hm hGm.le) hx.le))
        (le_add_of_nonneg_left hx₀.le)
    calc
      _ ≤ 16 * Q * A * (y / x) + 16 * Q * A * (y / x) := add_le_add hfirst hsecond
      _ = 32 * Q * A * (y / x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hyr hCpos.le

end Auxiliary2980
end Z6
