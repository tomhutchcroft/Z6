module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
import Z6.Evolution.MarkResidualAndKernelIdentities
public import Z6.Proofs.DyadicTwoSourceMajorantsAux

/-!
# Dyadic two-source majorants: the block estimates

Real and measure-theoretic steps of the two-source majorant bounds: the smallness of the window
error, the comparison of correlation lengths, the integrating factor, the proportional split of
the block mass, and the summed and scaled norms of the two majorants.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2527

/-- The window error is at most one half for small scales. -/
theorem eps_small {Cw d : ℝ} (hCw : 0 < Cw) (hd0 : 0 < d) (hdw : d ≤ 1 / (16 * Cw ^ 2)) :
    Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
  set r := Real.sqrt d with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hd0
  have hdr : d = r ^ 2 := (Real.sq_sqrt hd0.le).symm
  have hlog : Real.log (1 / d) ≤ 2 / r := by
    rw [hdr, one_div, Real.log_inv, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    rw [Real.log_inv] at h1
    have h2 : -(((2 : ℕ) : ℝ) * Real.log r) = 2 * -Real.log r := by push_cast; ring
    rw [h2, div_eq_mul_inv]
    linarith
  have h4 : 4 * Cw * r ≤ 1 := by
    have h16 : r ^ 2 ≤ 1 / (16 * Cw ^ 2) := hdr ▸ hdw
    rw [le_div_iff₀ (by positivity)] at h16
    nlinarith
  calc Cw * d * Real.log (1 / d) ≤ Cw * d * (2 / r) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 * Cw * r := by rw [hdr]; field_simp
    _ ≤ 1 / 2 := by linarith

/-- Comparison of the squared correlation lengths from the window ratio. -/
theorem xi_compare {Xβ Xb s χ ε : ℝ} (hXβ : 0 ≤ Xβ) (hs : 0 < s) (hχ : 0 < χ)
    (hε : ε ≤ 1 / 2) (h : |Xb / (Xβ * (s / χ)) - 1| ≤ ε) : Xβ ≤ 2 * (χ / s) * Xb := by
  rcases hXβ.eq_or_lt with h0 | hpos
  · rw [← h0]
    have hr := (abs_le.mp (h.trans hε)).1
    rw [← h0, zero_mul, div_zero] at hr
    linarith
  have hden : 0 < Xβ * (s / χ) := by positivity
  have hr := (abs_le.mp (h.trans hε)).1
  have h' : 1 / 2 ≤ Xb / (Xβ * (s / χ)) := by linarith
  rw [le_div_iff₀ hden] at h'
  calc Xβ = 2 * (χ / s) * (1 / 2 * (Xβ * (s / χ))) := by field_simp
    _ ≤ 2 * (χ / s) * Xb := by gcongr

/-- The logarithmic length of the history. -/
theorem gap_le {χ s d k : ℝ} (hχ : 0 < χ) (hd0 : 0 < d) (hs : d ^ k * χ ≤ s) :
    Real.log χ - Real.log s ≤ k * Real.log (1 / d) := by
  have hx0 : 0 < d ^ k * χ := by positivity
  have hs0 : 0 < s := hx0.trans_le hs
  rw [← Real.log_div hχ.ne' hs0.ne']
  calc Real.log (χ / s) ≤ Real.log (χ / (d ^ k * χ)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hχ.le hx0 hs)
    _ = k * Real.log (1 / d) := by
        have hx : χ / (d ^ k * χ) = (d ^ k)⁻¹ := by field_simp
        rw [hx, Real.log_inv, Real.log_rpow hd0, one_div, Real.log_inv]
        ring

/-- The integrating factor is at most two on the history. -/
theorem factor_le_two {f : ℝ → ℝ} {s χ k d : ℝ} (hs : 0 < s) (hsχ : s ≤ χ) (hk : 0 < k)
    (hd0 : 0 < d) (hd14 : d ≤ 1 / 4) (hdk : d ≤ Real.exp (-(6 * k)))
    (hint : IntervalIntegrable f volume s χ)
    (hf : ∀ r ∈ Icc s χ, f r ≤ (Real.log (1 / (2 * d)) ^ 2)⁻¹ / r)
    (hlog : Real.log χ - Real.log s ≤ k * Real.log (1 / d)) :
    Real.exp (∫ r in s..χ, f r) ≤ 2 := by
  set Λ := Real.log (1 / d) with hΛ
  have hΛ6 : 6 * k ≤ Λ := by
    rw [hΛ, one_div, Real.log_inv, le_neg]
    calc Real.log d ≤ Real.log (Real.exp (-(6 * k))) := Real.log_le_log hd0 hdk
      _ = -(6 * k) := Real.log_exp _
  have hΛ0 : 0 < Λ := by linarith
  have h2d : Real.log (1 / (2 * d)) = Λ - Real.log 2 := by
    rw [hΛ, one_div, one_div, mul_inv, Real.log_mul (by norm_num) (by positivity), Real.log_inv,
      Real.log_inv]
    ring
  have hl2 : Real.log 2 < 0.6932 := Real.log_two_lt_d9.trans (by norm_num)
  have hl2' : 0.6931 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hΛ2 : Real.log 2 * 2 ≤ Λ := by
    have : Real.log 4 ≤ Λ := by
      rw [hΛ]
      exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hd0]; linarith)
    calc Real.log 2 * 2 = Real.log 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      _ ≤ Λ := this
  have hhalf : Λ / 2 ≤ Real.log (1 / (2 * d)) := by rw [h2d]; linarith
  have hlpos : 0 < Real.log (1 / (2 * d)) := by linarith
  have hKc : (Real.log (1 / (2 * d)) ^ 2)⁻¹ ≤ 4 / Λ ^ 2 := by
    rw [inv_le_comm₀ (pow_pos hlpos 2) (by positivity), inv_div]
    calc Λ ^ 2 / 4 = (Λ / 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hhalf 2
  set Kc := (Real.log (1 / (2 * d)) ^ 2)⁻¹ with hKcdef
  have hKc0 : 0 ≤ Kc := by positivity
  have hint2 : IntervalIntegrable (fun r => Kc / r) volume s χ := by
    refine (continuousOn_const.div continuousOn_id fun r hr => ?_).intervalIntegrable
    rw [uIcc_of_le hsχ] at hr
    exact (hs.trans_le hr.1).ne'
  have hI : ∫ r in s..χ, f r ≤ Kc * (Real.log χ - Real.log s) := by
    calc ∫ r in s..χ, f r ≤ ∫ r in s..χ, Kc / r :=
          intervalIntegral.integral_mono_on hsχ hint hint2 hf
      _ = Kc * (Real.log χ - Real.log s) := by
          simp_rw [div_eq_mul_inv]
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs (hs.trans_le hsχ),
            Real.log_div (hs.trans_le hsχ).ne' hs.ne']
  have hfin : Kc * (Real.log χ - Real.log s) ≤ Real.log 2 := by
    calc Kc * (Real.log χ - Real.log s) ≤ (4 / Λ ^ 2) * (k * Λ) := by
          have h0 : 0 ≤ Real.log χ - Real.log s := by
            have := Real.log_le_log hs hsχ
            linarith
          exact mul_le_mul hKc hlog h0 (by positivity)
      _ = 4 * k / Λ := by field_simp
      _ ≤ 4 * k / (6 * k) := div_le_div_of_nonneg_left (by positivity) (by positivity) hΛ6
      _ = 2 / 3 := by field_simp; ring
      _ ≤ Real.log 2 := by linarith
  calc Real.exp (∫ r in s..χ, f r) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (hI.trans hfin)
    _ = 2 := Real.exp_log (by norm_num)

/-- The proportional three-way split of the block mass, integrated. -/
theorem conj1 {S : Set ℝ} (hS : MeasurableSet S) {g0 g1 e m : ℝ → ℝ}
    (hm0 : AEMeasurable (fun s => ENNReal.ofReal (m s * g0 s / (g0 s + g1 s + e s)))
      (volume.restrict S))
    (hm1 : AEMeasurable (fun s => ENNReal.ofReal (m s * g1 s / (g0 s + g1 s + e s)))
      (volume.restrict S))
    (hpt : ∀ s ∈ S, 0 ≤ g0 s ∧ 0 ≤ g1 s ∧ 0 ≤ e s ∧ (g0 s + g1 s + e s = 0 → m s ≤ 0)) :
    (∫⁻ s in S, ENNReal.ofReal (m s * g0 s / (g0 s + g1 s + e s))) +
      (∫⁻ s in S, ENNReal.ofReal (m s * g1 s / (g0 s + g1 s + e s))) +
      (∫⁻ s in S, ENNReal.ofReal (m s * e s / (g0 s + g1 s + e s))) =
    ∫⁻ s in S, ENNReal.ofReal (m s) := by
  have e1 := lintegral_add_left' hm0 (fun s => ENNReal.ofReal (m s * g1 s / (g0 s + g1 s + e s)))
  have e2 := lintegral_add_left' (hm0.add hm1)
    (fun s => ENNReal.ofReal (m s * e s / (g0 s + g1 s + e s)))
  beta_reduce at e1 e2
  simp only [Pi.add_apply] at e2
  rw [← e1, ← e2]
  refine setLIntegral_congr_fun hS (fun s hs => ?_)
  obtain ⟨h0, h1, he, hD⟩ := hpt s hs
  exact split3 h0 h1 he hD

/-- The block mass is bounded by its time integral. -/
theorem lint_le {l z χ B : ℝ} (hlz : l ≤ z) (hχ : 0 < χ) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume l z) (hF0 : ∀ s ∈ Icc l z, 0 ≤ F s)
    (hB : ∫ s in l..z, F s ≤ B) :
    ∫⁻ s in Icc l z, ENNReal.ofReal (F s / χ) ≤ ENNReal.ofReal (B / χ) := by
  have hi : IntegrableOn F (Icc l z) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlz).mp hF
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const χ)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => div_nonneg (hF0 s hs) hχ.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlz]
  exact div_le_div_of_nonneg_right hB hχ.le

/-- The pointwise bound of a proportional piece by its majorant. -/
theorem pt3 {f src g0 g1 e χ g : ℝ} (hf0 : 0 < f) (hf2 : f ≤ 2) (hχ : 0 < χ) (hg : 0 ≤ g)
    (hsrc : src ≤ g0 + g1 + e) (hD0 : 0 ≤ g0 + g1 + e) :
    f * src / χ * g / (g0 + g1 + e) ≤ 2 * g / χ := by
  rcases hD0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    positivity
  have hfs : f * src ≤ 2 * (g0 + g1 + e) := by
    rcases le_or_gt 0 src with hs | hs
    · nlinarith
    · nlinarith
  rw [div_le_div_iff₀ hpos hχ]
  calc f * src / χ * g * χ = f * src * g := by field_simp
    _ ≤ 2 * (g0 + g1 + e) * g := mul_le_mul_of_nonneg_right hfs hg
    _ = 2 * g * (g0 + g1 + e) := by ring

/-- A positive multiple of a part of the marked kernel sums to at most the multiple. -/
theorem tsum_ofReal_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) {c : ℝ}
    (hc : 0 ≤ c) {f : (Fin 6 → ℤ) → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ markedKernel L b x) :
    ∑' x, ENNReal.ofReal (c * f x) ≤ ENNReal.ofReal c := by
  obtain ⟨hsum, h1⟩ := Auxiliary75.marked_mass hb
  have hq : ∑' x, ENNReal.ofReal (markedKernel L b x) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => kernel_nonneg L b x) hsum, h1,
      ENNReal.ofReal_one]
  calc ∑' x, ENNReal.ofReal (c * f x) = ENNReal.ofReal c * ∑' x, ENNReal.ofReal (f x) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => ENNReal.ofReal_mul hc
    _ ≤ ENNReal.ofReal c * ∑' x, ENNReal.ofReal (markedKernel L b x) :=
        mul_le_mul_right (tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (hf x).2) _
    _ = _ := by rw [hq, mul_one]

/-- Summing the majorants over the sites. -/
theorem tsum_lint_le {S : Set ℝ} (hS : MeasurableSet S) {G : ℝ → (Fin 6 → ℤ) → ℝ}
    (hGm : ∀ x, AEMeasurable (fun s => ENNReal.ofReal (G s x)) (volume.restrict S)) {M : ℝ}
    (hpt : ∀ s ∈ S, ∑' x, ENNReal.ofReal (G s x) ≤ ENNReal.ofReal M) :
    ∑' x, ∫⁻ s in S, ENNReal.ofReal (G s x) ≤ ENNReal.ofReal M * volume S := by
  rw [← lintegral_tsum hGm]
  calc ∫⁻ s in S, ∑' x, ENNReal.ofReal (G s x) ≤ ∫⁻ _ in S, ENNReal.ofReal M :=
        lintegral_mono_ae ((ae_restrict_mem hS).mono fun s hs => hpt s hs)
    _ = ENNReal.ofReal M * volume S := setLIntegral_const S _

/-- The scaled norm of a majorant is at most the time integral of the scaled norms. -/
theorem scaled_major {L : ℕ} {β : ℝ≥0} {p : ℝ≥0∞} (hp1 : 1 < p.toReal) (hpt : p ≠ ⊤)
    {S : Set ℝ} (hS : MeasurableSet S) {G : ℝ → (Fin 6 → ℤ) → ℝ}
    (hGm : ∀ x, AEMeasurable (fun s => ENNReal.ofReal (G s x)) (volume.restrict S))
    (hfin : ∑' x, ∫⁻ s in S, ENNReal.ofReal (G s x) < ⊤) {M : ℝ}
    (hpt' : ∀ s ∈ S, ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
      (∑' x, ENNReal.ofReal (G s x) ^ p.toReal) ^ (1 / p.toReal) ≤ ENNReal.ofReal M) :
    scaledNorm L β p (fun x => (∫⁻ s in S, ENNReal.ofReal (G s x)).toReal) ≤
      ENNReal.ofReal M * volume S := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hp1
    linarith
  have hpp : 0 < p.toReal := by linarith
  unfold scaledNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
  set c := ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹)))
  have h1 : (∑' x, ‖(∫⁻ s in S, ENNReal.ofReal (G s x)).toReal‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
      (∑' x, (∫⁻ s in S, ENNReal.ofReal (G s x)) ^ p.toReal) ^ (1 / p.toReal) := by
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun x => ?_) (by positivity)
    refine ENNReal.rpow_le_rpow ?_ hpp.le
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have h2 := mink hp1 (μ := volume.restrict S) (fun s x => ENNReal.ofReal (G s x)) hGm hfin
  calc c * (∑' x, ‖(∫⁻ s in S, ENNReal.ofReal (G s x)).toReal‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ c * ∫⁻ s in S, (∑' x, ENNReal.ofReal (G s x) ^ p.toReal) ^ (1 / p.toReal) :=
        mul_le_mul_right (h1.trans h2) _
    _ = ∫⁻ s in S, c * (∑' x, ENNReal.ofReal (G s x) ^ p.toReal) ^ (1 / p.toReal) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal M :=
        lintegral_mono_ae ((ae_restrict_mem hS).mono fun s hs => hpt' s hs)
    _ = ENNReal.ofReal M * volume S := setLIntegral_const S _

/-- The pointwise scaled norm of a multiple of a split part, at the stopped scale. -/
theorem pt_norm {L : ℕ} {β b : ℝ≥0} {p : ℝ≥0∞} (hp0 : 0 < p.toReal) (hpt : p ≠ ⊤)
    {c r A : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hξb : 0 < corrLength L b)
    (hξ : corrLength L β ^ 2 ≤ r * corrLength L b ^ 2) (he : 0 ≤ 6 * (1 - p.toReal⁻¹))
    {f : (Fin 6 → ℤ) → ℝ} (hf : ∀ x, 0 ≤ f x) (hn : scaledNorm L b p f ≤ ENNReal.ofReal A) :
    ENNReal.ofReal (corrLength L β ^ (6 * (1 - p.toReal⁻¹))) *
      (∑' x, ENNReal.ofReal (c * f x) ^ p.toReal) ^ (1 / p.toReal) ≤
    ENNReal.ofReal (c * r ^ (6 * (1 - p.toReal⁻¹) / 2) * A) := by
  set e := 6 * (1 - p.toReal⁻¹) with hedef
  have hp0' : p ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hp0
    exact lt_irrefl _ hp0
  have hnorm : (∑' x, ENNReal.ofReal (c * f x) ^ p.toReal) ^ (1 / p.toReal) =
      ENNReal.ofReal c * eLpNorm f p Measure.count := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0' hpt
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
    have hs : ∑' x, ENNReal.ofReal (c * f x) ^ p.toReal =
        ENNReal.ofReal c ^ p.toReal * ∑' x, ‖f x‖ₑ ^ p.toReal := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        Real.eNorm_eq_ofReal (hf x)]
    rw [hs, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
      ENNReal.rpow_rpow_inv hp0.ne']
  have hξβ : corrLength L β ^ e ≤ r ^ (e / 2) * corrLength L b ^ e := by
    have hβ0 := corrLength_nonneg L β
    have h1 : corrLength L β ^ e = (corrLength L β ^ 2) ^ (e / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0]
      congr 1
      push_cast
      ring
    have h2 : corrLength L b ^ e = (corrLength L b ^ 2) ^ (e / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hξb.le]
      congr 1
      push_cast
      ring
    rw [h1, h2, ← Real.mul_rpow hr (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hξ (by positivity)
  rw [hnorm]
  calc ENNReal.ofReal (corrLength L β ^ e) * (ENNReal.ofReal c * eLpNorm f p Measure.count)
      ≤ ENNReal.ofReal (r ^ (e / 2) * corrLength L b ^ e) *
          (ENNReal.ofReal c * eLpNorm f p Measure.count) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hξβ) _
    _ = ENNReal.ofReal (c * r ^ (e / 2)) * scaledNorm L b p f := by
        show _ = ENNReal.ofReal (c * r ^ (e / 2)) *
          (ENNReal.ofReal (corrLength L b ^ e) * eLpNorm f p Measure.count)
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ (e / 2)), ENNReal.ofReal_mul hc]
        ring
    _ ≤ ENNReal.ofReal (c * r ^ (e / 2)) * ENNReal.ofReal A := mul_le_mul_right hn _
    _ = ENNReal.ofReal (c * r ^ (e / 2) * A) := (ENNReal.ofReal_mul (by positivity)).symm

end Auxiliary2527
end Z6
