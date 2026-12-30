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
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.External.YoungConvolution
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
import Z6.Proofs.DyadicSpatialRowRateOfInputsAux
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux

/-!
# Early-window mixed return: local estimates for the good rows

Elementary pieces of the good-row bound: the Duhamel factor is at most `2` (`factor_le_two`, `H =
log (1/j)` large, the history `[j⁴⁸ χ, χ]`), the scaled test `p_v = v J * q` is between `0` and `1`
(`pv_nonneg`, `pv_le_one`), Young's inequality for the majorant convolution (`young_row`), the chart
lies in the coarse interval (`chart_flowTime_ge`, `flowTime = log χ`), the split of the nine arm
pairs and the closing arithmetic (`close_real_rows`).
-/

public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2620

/-- The Duhamel factor `exp (∫ₛ^χ a(r)/r dr)` with `0 ≤ a ≤ H⁻²` is at most `2` on a history
of logarithmic length at most `48 H`, `H ≥ 70`. -/
theorem factor_le_two {χ s Hc : ℝ} (τ σ : ℝ → ℝ) (hs : 0 < s) (hsχ : s ≤ χ) (hHc : 70 ≤ Hc)
    (hlog : Real.log (χ / s) ≤ 48 * Hc) :
    Real.exp (∫ r in s..χ, (if τ r = 0 then 0 else min ((Hc ^ 2)⁻¹) (r * σ r / τ r)) / r) ≤ 2 := by
  have hχ : 0 < χ := hs.trans_le hsχ
  have hH0 : 0 < Hc := by linarith
  set f : ℝ → ℝ := fun r => (if τ r = 0 then 0 else min ((Hc ^ 2)⁻¹) (r * σ r / τ r)) / r with hf
  by_cases hi : IntervalIntegrable f volume s χ
  · have hg : IntervalIntegrable (fun r => (Hc ^ 2)⁻¹ * r⁻¹) volume s χ := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (continuousOn_inv₀.mono fun r hr => ?_)
      rw [Set.uIcc_of_le hsχ] at hr
      exact (hs.trans_le hr.1).ne'
    have h1 : ∫ r in s..χ, f r ≤ ∫ r in s..χ, (Hc ^ 2)⁻¹ * r⁻¹ := by
      refine intervalIntegral.integral_mono_on hsχ hi hg fun r hr => ?_
      have hr0 : 0 < r := hs.trans_le hr.1
      simp only [hf, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hr0.le)
      split_ifs
      · positivity
      · exact min_le_left _ _
    have h2 : ∫ r in s..χ, (Hc ^ 2)⁻¹ * r⁻¹ = (Hc ^ 2)⁻¹ * Real.log (χ / s) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs hχ]
    have h3 : (Hc ^ 2)⁻¹ * Real.log (χ / s) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      have h4 : (Hc ^ 2)⁻¹ * Real.log (χ / s) ≤ (Hc ^ 2)⁻¹ * (48 * Hc) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h5 : (Hc ^ 2)⁻¹ * (48 * Hc) = 48 / Hc := by field_simp
      have h6 : 48 / Hc ≤ 48 / 70 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hHc
      linarith
    calc Real.exp (∫ r in s..χ, f r) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (h1.trans (h2.le.trans h3))
      _ = 2 := Real.exp_log two_pos
  · show Real.exp (∫ r in s..χ, f r) ≤ 2
    rw [intervalIntegral.integral_undef hi, Real.exp_zero]
    norm_num

/-- `q ≤ 1` (the marked kernel is a probability kernel). -/
theorem marked_le_one {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (x : Fin 6 → ℤ) : markedKernel L b x ≤ 1 := by
  unfold markedKernel
  have h1 : volumeMarkedTwoPoint L b x ≤ volumeMoment L b 2 := by
    rw [← Auxiliary75.volumeMarked_sum]
    exact le_tsum (fun y => volumeMarkedTwoPoint L b y) x
  exact div_le_one_of_le₀ (ENNReal.toReal_mono (volumeMoment_lt_top hb 2).ne h1)
    ENNReal.toReal_nonneg

theorem marked_nonneg' (L : ℕ) (b : ℝ≥0) (x : Fin 6 → ℤ) : 0 ≤ markedKernel L b x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `p_v = v J * q_b ≥ 0`. -/
theorem pv_nonneg (L : ℕ) (b : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) (x : Fin 6 → ℤ) :
    0 ≤ v * ∑' z, interaction L z * markedKernel L b (x - z) :=
  mul_nonneg hv (tsum_nonneg fun z =>
    mul_nonneg (Bridge.interaction_nonneg L z) (marked_nonneg' L b _))

/-- `p_v = v J * q_b ≤ 1` for `v ≤ 1`. -/
theorem pv_le_one {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) {v : ℝ}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (x : Fin 6 → ℤ) :
    v * ∑' z, interaction L z * markedKernel L b (x - z) ≤ 1 := by
  have h1 : ∑' z, interaction L z * markedKernel L b (x - z) ≤ ∑' z, interaction L z * 1 :=
    Summable.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left (marked_le_one hb _)
      (Bridge.interaction_nonneg L z)) (Auxiliary2102.summable_interaction_mul L _)
      (Auxiliary2102.summable_interaction_mul L _)
  simp only [mul_one] at h1
  have h2 := h1.trans (Auxiliary336.tsum_interaction_le_one' L)
  have h0 : 0 ≤ ∑' z, interaction L z * markedKernel L b (x - z) :=
    tsum_nonneg fun z => mul_nonneg (Bridge.interaction_nonneg L z) (marked_nonneg' L b _)
  nlinarith

/-- Young's inequality for the majorant convolution `K * g` with `‖K‖₁ ≤ Mj`: the convolution exists
and its scaled `p` norm is at most `Mj ‖g‖_(p)`. -/
theorem young_row {L : ℕ} {β : ℝ≥0} (major : (Fin 6 → ℤ) → ℝ≥0∞) (g : (Fin 6 → ℤ) → ℝ)
    {M Mj N : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hmaj : ∑' y, major y ≤ ENNReal.ofReal Mj) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M)
    (hN : scaledNorm L β p g ≤ ENNReal.ofReal N) :
    (∀ x, HasSum (fun y => (major y).toReal * g (x - y))
      (∑' y, (major y).toReal * g (x - y))) ∧
    scaledNorm L β p (fun x => ∑' y, (major y).toReal * g (x - y)) ≤
      ENNReal.ofReal Mj * ENNReal.ofReal N := by
  have hfin : ∑' y, major y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmaj
  have hs : Summable (fun y => (major y).toReal) := ENNReal.summable_toReal hfin
  refine ⟨fun x => ?_, ?_⟩
  · refine Summable.hasSum ?_
    exact Summable.of_nonneg_of_le (fun y => mul_nonneg ENNReal.toReal_nonneg (hg0 _))
      (fun y => mul_le_mul_of_nonneg_left (hgM _) ENNReal.toReal_nonneg) (hs.mul_right M)
  · have hY := eLpNorm_convolution_le (G := Fin 6 → ℤ) (p := 1) (q := p) (r := p) le_rfl hp hp
      (by simp) (fun y => (major y).toReal) g
    have h1 : eLpNorm (fun y => (major y).toReal) 1 Measure.count ≤ ENNReal.ofReal Mj := by
      rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count]
      refine le_trans (tsum_le_tsum fun y => ?_) hmaj
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    unfold scaledNorm at hN ⊢
    calc ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
          eLpNorm (fun x => ∑' y, (major y).toReal * g (x - y)) p Measure.count
        ≤ ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
          (eLpNorm (fun y => (major y).toReal) 1 Measure.count * eLpNorm g p Measure.count) :=
          mul_le_mul_right hY _
      _ = eLpNorm (fun y => (major y).toReal) 1 Measure.count *
          (ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
            eLpNorm g p Measure.count) := by ring
      _ ≤ _ := mul_le_mul' h1 hN

/-- On the chart of the history `[j⁴⁸ χ, χ]` the flow time stays in the coarse interval
`[C_b R, s₀]` once `R ≥ 32 (C_b + 48)` (`flowTime = log χ`, `s₀ = R²`, `log (1/j) = R - 1`). -/
theorem chart_flowTime_ge {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs1 : entryS0 L / 32 ≤ flowTime L β) {Cb : ℝ}
    (hCb : 0 < Cb) (hR : 32 * (Cb + 48) ≤ entryR L) {b : ℝ≥0} {s : ℝ}
    (hs : entryJ L ^ (48 : ℝ) * chiReal L β ≤ s) (hbs : chiReal L b = s) :
    Cb * entryR L ≤ flowTime L b := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hd0 : 0 < entryJ L := entryJ_pos hL
  have hx₀ : 0 < entryJ L ^ (48 : ℝ) * chiReal L β := by positivity
  have h1 : flowTime L b = Real.log s := by unfold flowTime; rw [hbs]
  have h2 : Real.log (entryJ L ^ (48 : ℝ) * chiReal L β) =
      48 * Real.log (entryJ L) + flowTime L β := by
    rw [Real.log_mul (by positivity) hχ.ne', Real.log_rpow hd0]
    rfl
  have h3 : Real.log (entryJ L) = 1 - entryR L := by
    unfold entryR
    rw [Real.log_inv]
    ring
  have h4 : entryS0 L = entryR L ^ 2 := rfl
  have h5 := Real.log_le_log hx₀ hs
  rw [h1]
  rw [h2, h3] at h5
  rw [h4] at hs1
  nlinarith

/-- The nine arm pairs: all but the good-good pair, plus the good-good pair. -/
theorem sum_split (f : Fin 3 → Fin 3 → ℝ≥0∞) :
    ∑ i, ∑ j, f i j =
      (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else f i j) + f 1 1 := by
  simp only [Fin.sum_univ_three]
  simp
  ring

/-- `log (χ / (j⁴⁸ χ)) = 48 log (1/j)`. -/
theorem log_ratio {d χ : ℝ} (hd : 0 < d) (hχ : 0 < χ) :
    Real.log (χ / (d ^ (48 : ℝ) * χ)) = 48 * Real.log (1 / d) := by
  rw [div_mul_cancel_right₀ hχ.ne', Real.log_inv, Real.log_rpow hd, one_div, Real.log_inv]
  ring

/-- The closing arithmetic of the exploration bound on the early window (`G, V ≥ c`). -/
theorem close_real_rows {d H G V c C₈ Csrc C₄ C₁ C₆ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hH : H = Real.log (1 / d)) (hc : 0 < c) (hG : c ≤ G) (hV : c ≤ V) (hC₈ : 0 ≤ C₈)
    (hCsrc : 0 ≤ Csrc) (hC₄ : 0 ≤ C₄) (hC₁ : 0 ≤ C₁) (hC₆ : 0 ≤ C₆) :
    C₈ * d ^ 3 + 8 * Csrc * H ^ 4 * (48 * H + 1) ^ 2 *
        (C₄ * d ^ (-(1 / 10) : ℝ) * (C₁ * H ^ 4 * (C₆ * d ^ (-(1 / 20) : ℝ)))) ≤
      (C₈ + 8 * Csrc * C₄ * C₁ * C₆ * (16 * 6000 ^ 4 * (49 * 6000) ^ 2) ^ 2) / c ^ 3 *
        G * V ^ 2 * d ^ (-(247 / 250) : ℝ) := by
  set K₀ : ℝ := 16 * 6000 ^ 4 * (49 * 6000) ^ 2 with hK₀
  have hH0 : 0 ≤ H := by rw [hH]; exact Real.log_nonneg (one_le_one_div hd0 hd1)
  have hab := Auxiliary2110.log_absorb hd0 hd1
  rw [← hH] at hab
  have hq : 0 < d ^ (-(1 / 1000) : ℝ) := Real.rpow_pos_of_pos hd0 _
  have h1 : 1 ≤ (48 * H + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h24 : H ^ 4 ≤ (2 * H) ^ 4 := pow_le_pow_left₀ hH0 (by linarith) 4
  have hA : H ^ 4 * (48 * H + 1) ^ 2 ≤ K₀ * d ^ (-(1 / 1000) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h24 (by positivity)) hab
  have hB : H ^ 4 ≤ K₀ * d ^ (-(1 / 1000) : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) h1) hA
  set D : ℝ := d ^ (-(247 / 250) : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hd0 _
  have hpow : d ^ (-(1 / 1000) : ℝ) * d ^ (-(1 / 1000) : ℝ) * d ^ (-(1 / 10) : ℝ) *
      d ^ (-(1 / 20) : ℝ) ≤ D := by
    rw [← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
    exact Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
  have hd3 : d ^ 3 ≤ D := by
    rw [hD, show d ^ 3 = d ^ (3 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
  have hGV : c ^ 3 ≤ G * V ^ 2 := by
    have hV2 : c ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hc.le hV 2
    calc c ^ 3 = c * c ^ 2 := by ring
      _ ≤ G * V ^ 2 := mul_le_mul hG hV2 (by positivity) (hc.le.trans hG)
  set K' : ℝ := 8 * Csrc * C₄ * C₁ * C₆ * K₀ ^ 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hsecond : 8 * Csrc * H ^ 4 * (48 * H + 1) ^ 2 *
      (C₄ * d ^ (-(1 / 10) : ℝ) * (C₁ * H ^ 4 * (C₆ * d ^ (-(1 / 20) : ℝ)))) ≤ K' * D := by
    have e : 8 * Csrc * H ^ 4 * (48 * H + 1) ^ 2 *
        (C₄ * d ^ (-(1 / 10) : ℝ) * (C₁ * H ^ 4 * (C₆ * d ^ (-(1 / 20) : ℝ)))) =
        (8 * Csrc * C₄ * C₁ * C₆) * ((H ^ 4 * (48 * H + 1) ^ 2) * H ^ 4 *
          (d ^ (-(1 / 10) : ℝ) * d ^ (-(1 / 20) : ℝ))) := by ring
    rw [e, hK']
    have hp10 : 0 ≤ d ^ (-(1 / 10) : ℝ) * d ^ (-(1 / 20) : ℝ) := by positivity
    calc (8 * Csrc * C₄ * C₁ * C₆) * ((H ^ 4 * (48 * H + 1) ^ 2) * H ^ 4 *
          (d ^ (-(1 / 10) : ℝ) * d ^ (-(1 / 20) : ℝ)))
        ≤ (8 * Csrc * C₄ * C₁ * C₆) * ((K₀ * d ^ (-(1 / 1000) : ℝ)) *
          (K₀ * d ^ (-(1 / 1000) : ℝ)) * (d ^ (-(1 / 10) : ℝ) * d ^ (-(1 / 20) : ℝ))) := by
          gcongr
      _ = (8 * Csrc * C₄ * C₁ * C₆) * K₀ ^ 2 * (d ^ (-(1 / 1000) : ℝ) *
          d ^ (-(1 / 1000) : ℝ) * d ^ (-(1 / 10) : ℝ) * d ^ (-(1 / 20) : ℝ)) := by ring
      _ ≤ (8 * Csrc * C₄ * C₁ * C₆) * K₀ ^ 2 * D := by gcongr
  have hc3 : 0 < c ^ 3 := by positivity
  calc C₈ * d ^ 3 + 8 * Csrc * H ^ 4 * (48 * H + 1) ^ 2 *
        (C₄ * d ^ (-(1 / 10) : ℝ) * (C₁ * H ^ 4 * (C₆ * d ^ (-(1 / 20) : ℝ))))
      ≤ C₈ * D + K' * D := add_le_add (mul_le_mul_of_nonneg_left hd3 hC₈) hsecond
    _ = (C₈ + K') / c ^ 3 * c ^ 3 * D := by field_simp
    _ ≤ (C₈ + K') / c ^ 3 * (G * V ^ 2) * D := by gcongr
    _ = _ := by ring

/-- The block-row bound `Φ`: the spatial-rate factor at `p = q₀/2` (no power of `V`), the
majorant mass `C H⁴ u ≤ C H⁴` and the scaled `p_v` norm `C v^(3/p - 2) ≤ C j^(-1/20)` on
`v ≥ j⁴⁸`, `q₀ = 3 + η'`, `η' ≤ 10⁻³`. -/
theorem phi_bound {C₄ C₁ C₆ d H V z χ v η' : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hη0 : 0 < η')
    (hη1 : η' ≤ 1 / 1000) (hv : d ^ (48 : ℝ) ≤ v) (hz0 : 0 ≤ z) (hzχ : z ≤ χ) (hχ : 0 < χ)
    (hC₄ : 0 ≤ C₄) (hC₁ : 0 ≤ C₁) (hC₆ : 0 ≤ C₆) :
    ENNReal.ofReal (C₄ * d ^ (-(1 / 10) : ℝ) *
        V ^ (1 - (3 + η') / 2 * (ENNReal.ofReal ((3 + η') / 2)).toReal⁻¹)) *
      (ENNReal.ofReal (C₁ * H ^ 4 * (z / χ)) *
        ENNReal.ofReal (C₆ * v ^ (3 / ((3 + η') / 2) - 2))) ≤
      ENNReal.ofReal (C₄ * d ^ (-(1 / 10) : ℝ) * (C₁ * H ^ 4 * (C₆ * d ^ (-(1 / 20) : ℝ)))) := by
  have hp : (ENNReal.ofReal ((3 + η') / 2)).toReal = (3 + η') / 2 :=
    ENNReal.toReal_ofReal (by positivity)
  rw [hp, mul_inv_cancel₀ (by positivity), sub_self, Real.rpow_zero, mul_one]
  have hu : z / χ ≤ 1 := div_le_one_of_le₀ hzχ hχ.le
  have hd48 : 0 < d ^ (48 : ℝ) := Real.rpow_pos_of_pos hd0 _
  have he0 : 3 / ((3 + η') / 2) - 2 ≤ 0 := by
    rw [div_div_eq_mul_div, sub_nonpos, div_le_iff₀ (by positivity)]
    linarith
  have he1 : -(1 / 20) ≤ 48 * (3 / ((3 + η') / 2) - 2) := by
    have e : 3 / ((3 + η') / 2) - 2 = -(2 * η') / (3 + η') := by
      field_simp
      ring
    rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hve : v ^ (3 / ((3 + η') / 2) - 2) ≤ d ^ (-(1 / 20) : ℝ) := by
    calc v ^ (3 / ((3 + η') / 2) - 2) ≤ (d ^ (48 : ℝ)) ^ (3 / ((3 + η') / 2) - 2) :=
          Real.rpow_le_rpow_of_nonpos hd48 hv he0
      _ = d ^ (48 * (3 / ((3 + η') / 2) - 2)) := by rw [← Real.rpow_mul hd0.le]
      _ ≤ d ^ (-(1 / 20) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 he1
  have hH4 : 0 ≤ H ^ 4 := by positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hv0 : 0 < v := hd48.trans_le hv
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hve hC₆)
    (mul_nonneg hC₆ (Real.rpow_nonneg hv0.le _)) (by positivity)
  calc C₁ * H ^ 4 * (z / χ) ≤ C₁ * H ^ 4 * 1 :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ = C₁ * H ^ 4 := mul_one _

end Auxiliary2620
end Z6
