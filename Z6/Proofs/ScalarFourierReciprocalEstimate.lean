module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint

/-!
# Scalar comparison for the reciprocal Fourier susceptibility

The initial expansion at the start of the last half-window suffices for every endpoint in it. We
use Cauchy's mean value theorem on an integrating factor to bound the variation-of-constants
remainder.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary438

private theorem comparison {s b B : ℝ} {F E F' E' : ℝ → ℝ}
    (hsb : s ≤ b) (hF : ContinuousOn F (Icc s b))
    (hE : ContinuousOn E (Icc s b)) (hd : ∀ x ∈ Ioo s b,
      HasDerivAt F (F' x) x ∧ HasDerivAt E (E' x) x ∧ E' x ≠ 0 ∧
      |F' x| ≤ |E' x| * B) :
    |F b - F s| ≤ |E b - E s| * B := by
  rcases hsb.eq_or_lt with rfl | h
  · simp
  obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' h hF
    (fun x hx => (hd x hx).1) E E' hE (fun x hx => (hd x hx).2.1)
  obtain ⟨-, -, hn, hle⟩ := hd x hx
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hn)
  rw [← abs_mul, ← he, abs_mul, mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- Differentiate E(q + 1 - a) - (1 - a), where E is the growth to the endpoint.
The remaining derivative is bounded by B times the absolute derivative of E. -/
private theorem transport {s b B : ℝ} {q a t w u : ℝ → ℝ}
    (hsb : s ≤ b) (hB : 0 ≤ B) (ht : MonotoneOn t (Icc s b))
    (hd : ∀ x ∈ Icc s b, 0 < w x ∧ HasDerivAt t (w x) x ∧
      HasDerivAt q ((q x + (1 - a x)) * w x) x ∧ HasDerivAt a (u x * w x) x)
    (hu : ∀ x ∈ Ioo s b, |u x| ≤ B) (p : ℝ) :
    |q b - Real.exp (t b - t s) * p| ≤
      Real.exp (t b - t s) * (B + |q s - p| + |a s - 1|) := by
  let E (x : ℝ) := Real.exp (t b - t x)
  let F (x : ℝ) := E x * (q x + (1 - a x)) - (1 - a x)
  have hE1 (x : ℝ) (hx : x ∈ Icc s b) : 1 ≤ E x :=
    Real.one_le_exp_iff.mpr (sub_nonneg.mpr (ht hx (right_mem_Icc.mpr hsb) hx.2))
  have hE (x : ℝ) (hx : x ∈ Icc s b) : HasDerivAt E (E x * -w x) x :=
    ((hd x hx).2.1.const_sub (t b)).exp
  have hF (x : ℝ) (hx : x ∈ Icc s b) :
      HasDerivAt F ((1 - E x) * u x * w x) x := by
    have ha := (hd x hx).2.2.2.const_sub 1
    convert ((hE x hx).mul ((hd x hx).2.2.1.add ha)).sub ha using 1
    simp only [Pi.add_apply]
    ring
  have hcmp : |F b - F s| ≤ |E b - E s| * B := by
    apply comparison (F' := fun x => (1 - E x) * u x * w x) (E' := fun x => E x * -w x)
      hsb (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hE x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hw := (hd x hx').1
    have he := hE1 x hx'
    have he0 : 0 < E x := Real.exp_pos _
    refine ⟨hF x hx', hE x hx', mul_ne_zero he0.ne' (neg_ne_zero.mpr hw.ne'), ?_⟩
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos he0, abs_of_pos hw,
      abs_of_nonpos (sub_nonpos.mpr he), mul_right_comm (E x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (hu x hx)
      (abs_nonneg _) he0.le) hw.le
  have he := hE1 s (left_mem_Icc.mpr hsb)
  have heb : E b = 1 := by simp [E]
  have hf : F b = q b := by simp [F, heb]
  rw [hf, heb, abs_of_nonpos (sub_nonpos.mpr he)] at hcmp
  change |q b - E s * p| ≤ E s * _
  calc
    _ = |q b - F s + E s * (q s - p) + (1 - E s) * (a s - 1)| := by
      unfold F
      congr 1
      ring
    _ ≤ |q b - F s| + |E s * (q s - p)| + |(1 - E s) * (a s - 1)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ E s * B + E s * |q s - p| + E s * |a s - 1| := by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < E s from Real.exp_pos _),
        abs_of_nonpos (sub_nonpos.mpr he)]
      exact add_le_add (add_le_add (hcmp.trans (mul_le_mul_of_nonneg_right (by linarith) hB))
        le_rfl) (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    _ = _ := by ring

/-- Stop at the first point where the reciprocal error reaches one.
Only interior derivative estimates enter the comparison up to that point. -/
private theorem no_crossing {s b B p : ℝ} {q a t w u : ℝ → ℝ}
    (hsb : s ≤ b) (hB : 0 ≤ B) (ht : MonotoneOn t (Icc s b))
    (hd : ∀ x ∈ Icc s b, 0 < w x ∧ HasDerivAt t (w x) x ∧
      HasDerivAt q ((q x + (1 - a x)) * w x) x ∧ HasDerivAt a (u x * w x) x)
    (hu : ∀ x ∈ Icc s b, (∀ y ∈ Icc s x, |q y - Real.exp (t y - t s) * p| < 1) →
      |u x| ≤ B)
    (hsmall : Real.exp (t b - t s) * (B + |q s - p| + |a s - 1|) < 1) :
    |q b - Real.exp (t b - t s) * p| ≤
      Real.exp (t b - t s) * (B + |q s - p| + |a s - 1|) := by
  let f (x : ℝ) := |q x - Real.exp (t x - t s) * p|
  have hc : ContinuousOn f (Icc s b) := by
    intro x hx
    have h := hd x hx
    exact (h.2.2.1.continuousAt.sub (((h.2.1.continuousAt.sub
      continuousAt_const).rexp).mul continuousAt_const)).abs.continuousWithinAt
  have hnone : ∀ y ∈ Icc s b, f y < 1 := by
    by_contra! h
    obtain ⟨y, hy, hfy⟩ := h
    have hclosed : IsClosed {x ∈ Icc s b | 1 ≤ f x} :=
      isClosed_Icc.isClosed_le continuousOn_const hc
    obtain ⟨z, ⟨hz, hfz⟩, hzmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed
      (fun _ hx => hx.1)).exists_isLeast ⟨y, hy, hfy⟩
    have hsub : Icc s z ⊆ Icc s b := Icc_subset_Icc_right hz.2
    have hbound : ∀ x ∈ Ioo s z, |u x| ≤ B := by
      intro x hx
      apply hu x (hsub (Ioo_subset_Icc_self hx))
      intro v hv
      exact lt_of_not_ge (fun hge => (not_le.mpr (hv.2.trans_lt hx.2))
        (hzmin ⟨hsub ⟨hv.1, (hv.2.trans_lt hx.2).le⟩, hge⟩))
    have hle := transport hz.1 hB (ht.mono hsub) (fun x hx => hd x (hsub hx)) hbound p
    have he := Real.exp_le_exp.mpr (sub_le_sub (ht hz (right_mem_Icc.mpr hsb) hz.2) (le_refl (t s)))
    exact hsmall.not_ge (hfz.trans (hle.trans (mul_le_mul_of_nonneg_right he (by positivity))))
  apply transport hsb hB ht hd _ p
  exact fun x hx => hu x (Ioo_subset_Icc_self hx)
    (fun y hy => hnone y ⟨hy.1, (hy.2.trans_lt hx.2).le⟩)

private theorem small_window (C Ct : ℝ) (hC : 0 < C) (hCt : 0 < Ct) :
    ∃ N : ℕ, ∀ L ≥ N, 0 < entryS0 L ∧ ∀ d : ℝ, 0 < d → entryS0 L ≤ Ct / d →
      d ≤ 1 ∧ ∀ R : ℝ, 1 ≤ R → R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
        C * R ^ 4 * Real.sqrt d < 1 := by
  have hc : ContinuousAt (fun x : ℝ => C * 256 * x ^ (15 / 32 : ℝ)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
  obtain ⟨ε, hε, hlim⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  let m := min 1 (ε / 2)
  have hm : 0 < m := lt_min one_pos (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (Ct / m))
  refine ⟨N, fun L hL => ?_⟩
  have hbig : Ct / m ≤ entryS0 L := by
    rw [entryS0_eq]
    exact (hN L hL).trans (by nlinarith [sq_nonneg (Real.log (rangeCount L) + 1 / 2)])
  have hpos : 0 < entryS0 L := (div_pos hCt hm).trans_le hbig
  refine ⟨hpos, fun d hd hd' => ?_⟩
  have hdm := le_of_mul_le_mul_left (((le_div_iff₀ hd).mp hd').trans
    ((div_le_iff₀ hm).mp hbig)) hpos
  refine ⟨hdm.trans (min_le_left _ _), fun R hR hfreq => ?_⟩
  have hde : d < ε := (hdm.trans (min_le_right _ _)).trans_lt (by linarith)
  have hl := hlim (x := d) (by simpa [Real.dist_eq, abs_of_pos hd] using hde)
  rw [Real.dist_eq, Real.zero_rpow (by norm_num : (15 / 32 : ℝ) ≠ 0), mul_zero,
    sub_zero] at hl
  calc
    _ ≤ C * (4 * d ^ (-(1 / 128 : ℝ))) ^ 4 * Real.sqrt d := by gcongr
    _ = C * 256 * d ^ (15 / 32 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hd.le, Real.sqrt_eq_rpow]
      rw [← mul_assoc C, mul_assoc, ← Real.rpow_add hd]
      norm_num
    _ < 1 := (abs_lt.mp hl).2

private theorem log_bound {d : ℝ} (hd : 0 < d) :
    d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  have ht := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / d) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow, one_div d, Real.sqrt_inv] at ht
  rw [one_div d]
  refine (mul_le_mul_of_nonneg_left ht hd.le).trans_eq ?_
  rw [show d * ((Real.sqrt d)⁻¹ / (1 / 2)) = 2 * (d / Real.sqrt d) by ring, Real.div_sqrt]

private theorem scale_error {L : ℕ} {s b : ℝ≥0} {d D k : ℝ}
    (hd : 0 < d) (hD : 0 < D) (hX : 0 < xiSqReal L b)
    (he : Real.exp (flowTime L s - flowTime L b) = Real.sqrt d)
    (hscale : |xiSqReal L s / xiSqReal L b /
      Real.exp (flowTime L s - flowTime L b) - 1| ≤ D * d * Real.log (1 / d)) :
    |(k * corrLength L s) ^ 2 / 12 - Real.sqrt d * ((k * corrLength L b) ^ 2 / 12)| ≤
      2 * D * d * ((k * corrLength L b) ^ 2 / 12) := by
  rw [he, mul_assoc D] at hscale
  let r := (k * corrLength L b) ^ 2 / 12
  have hr : 0 ≤ r := by unfold r; positivity
  have hs := Real.sqrt_pos.mpr hd
  have hid : (k * corrLength L s) ^ 2 / 12 - Real.sqrt d * r =
      (xiSqReal L s / xiSqReal L b / Real.sqrt d - 1) * (Real.sqrt d * r) := by
    unfold r
    rw [mul_pow, mul_pow, corrLength_sq, corrLength_sq]
    field_simp
  rw [hid, abs_mul, abs_of_nonneg (mul_nonneg hs.le hr)]
  apply (mul_le_mul_of_nonneg_right (hscale.trans (mul_le_mul_of_nonneg_left
    (log_bound hd) hD.le)) (mul_nonneg hs.le hr)).trans_eq
  change D * (2 * Real.sqrt d) * (Real.sqrt d * r) = 2 * D * d * r
  linear_combination 2 * D * r * Real.sq_sqrt hd.le

/-- Here z is the initial Taylor variable, r the terminal one. The scale
comparison lets us transport the initial error relative to √d times r. -/
private theorem initial_bound {A D d R r z q a : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hd : 0 < d) (hd1 : d ≤ 1) (hR : 1 ≤ R)
    (hr : 0 ≤ r) (hrR : r ≤ R ^ 2 / 12) (hz : 0 ≤ z)
    (hscale : |z - Real.sqrt d * r| ≤ 2 * D * d * r)
    (hq : |q - z| ≤ A * z ^ 2) (ha : |a - 1| ≤ A * (d * z + z ^ 2))
    (hsmall : (3 * A + 3 * D) * R ^ 4 * Real.sqrt d < 1) :
    (Real.sqrt d)⁻¹ * (D * R ^ 4 * d + |q - Real.sqrt d * r| + |a - 1|) ≤
      (3 * A + 3 * D) * R ^ 4 * Real.sqrt d := by
  have hs := Real.sqrt_pos.mpr hd
  have hR4 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hr4 : r ≤ R ^ 4 := by linarith [sq_nonneg R]
  have hDsmall : 2 * D * Real.sqrt d ≤ 1 := by
    refine le_trans ?_ hsmall.le
    apply mul_le_mul_of_nonneg_right _ hs.le
    exact (show 2 * D ≤ 3 * A + 3 * D by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
  have hzR : z ≤ R ^ 2 * Real.sqrt d := by
    have he : 2 * D * d * r ≤ Real.sqrt d * r := by
      calc
        _ = 2 * D * Real.sqrt d * (Real.sqrt d * r) := by
          linear_combination -2 * D * r * Real.sq_sqrt hd.le
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hDsmall
    linarith only [(abs_le.mp hscale).2, he, mul_le_mul_of_nonneg_left hrR hs.le,
      mul_nonneg (sq_nonneg R) hs.le]
  have hz2 : z ^ 2 ≤ R ^ 4 * d := by
    refine (pow_le_pow_left₀ hz hzR 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hd.le]
    ring
  have hdz : d * z ≤ R ^ 4 * d := by
    rw [mul_comm]
    gcongr
    exact hzR.trans ((mul_le_of_le_one_right (sq_nonneg R)
      (Real.sqrt_le_one.mpr hd1)).trans hR4)
  have hq' := (abs_sub_le q z (Real.sqrt d * r)).trans (add_le_add hq hscale)
  rw [inv_mul_le_iff₀ hs]
  have hsq : Real.sqrt d * ((3 * A + 3 * D) * R ^ 4 * Real.sqrt d) =
      (3 * A + 3 * D) * R ^ 4 * d := by
    rw [mul_left_comm, Real.mul_self_sqrt hd.le]
  rw [hsq]
  linarith only [hq', ha, mul_le_mul_of_nonneg_left hz2 hA.le,
    mul_le_mul_of_nonneg_left hdz hA.le, mul_le_mul_of_nonneg_left hr4
      (show 0 ≤ 2 * D * d by positivity)]

private theorem threshold {q p R : ℝ} (hp : 0 ≤ p) (hpR : p ≤ R ^ 2 / 12)
    (h : |q - p| < 1) : 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < (q + 1)⁻¹ := by
  have hq : 0 < q + 1 := by linarith [(abs_lt.mp h).1]
  rw [show 2 * (4 * (1 + R ^ 2 / 12))⁻¹ = (2 * (1 + R ^ 2 / 12))⁻¹ by
    field_simp
    ring, inv_lt_inv₀ (by positivity) hq]
  linarith [(abs_lt.mp h).2, sq_nonneg R]

private theorem clock_mono {L : ℕ} {s b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    MonotoneOn (flowTime L) (Icc (s : ℝ) (b : ℝ)) := by
  intro x hx y hy hxy
  have hsub : ENNReal.ofReal y < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hy.2).trans_lt (by simpa using hb)
  exact Real.log_le_log (chiReal_pos (L := L)
    ((ENNReal.ofReal_le_ofReal hxy).trans_lt hsub))
    (ENNReal.toReal_mono (susceptibility_lt_top hsub).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hxy)))

private theorem intensity_deriv {L : ℕ} {x : ℝ} {q a : ℝ → ℝ} (hx : 0 < x)
    (hsub : ENNReal.ofReal x < criticalIntensity L) (hG : 0 < flowG L x)
    (ha : DifferentiableWithinAt ℝ a (Ici 0) x)
    (hq : DifferentiableWithinAt ℝ q (Ici 0) x)
    (he : timeDeriv L q x = q x + (1 - a x)) :
    let w := flowG L x * chiReal L x
    0 < w ∧ HasDerivAt (flowTime L) w x ∧
    HasDerivAt q ((q x + (1 - a x)) * w) x ∧ HasDerivAt a (timeDeriv L a x * w) x := by
  have hw := mul_pos hG (chiReal_pos hsub)
  have ht := derivWithin_flowTime hx.le hsub
  have hv (f : ℝ → ℝ) (hf : DifferentiableWithinAt ℝ f (Ici 0) x) :
      HasDerivAt f (timeDeriv L f x * (flowG L x * chiReal L x)) x := by
    rw [timeDeriv_eq f hx.le hsub, div_mul_cancel₀ _ hw.ne']
    exact hf.hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx)
  refine ⟨hw, ?_, he ▸ hv q hq, hv a ha⟩
  rw [← ht]
  exact (differentiableWithinAt_of_derivWithin_ne_zero
    (ht.trans_ne hw.ne')).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx)

private theorem window_comparison {L : ℕ} {s b : ℝ≥0} {a q : ℝ → ℝ} {d R r B U : ℝ}
    (hsb : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < d) (hr : 0 ≤ r) (hrR : r ≤ R ^ 2 / 12) (hB : 0 ≤ B)
    (he : Real.exp (flowTime L b - flowTime L s) = (Real.sqrt d)⁻¹)
    (hinit : (Real.sqrt d)⁻¹ * (B + |q s - Real.sqrt d * r| + |a s - 1|) ≤ U)
    (hU : U < 1)
    (hflow : ∀ x ∈ Icc s b, 0 < (x : ℝ) ∧ 0 < flowG L x ∧
      DifferentiableWithinAt ℝ a (Ici 0) x ∧ DifferentiableWithinAt ℝ q (Ici 0) x ∧
      timeDeriv L q x = q x + (1 - a x))
    (hbound : ∀ x ∈ Icc s b,
      (∀ y ∈ Icc s x, 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < (q y + 1)⁻¹) →
        |timeDeriv L a x| ≤ B) :
    |q b - r| ≤ U := by
  have ht := clock_mono (s := s) hb
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsub (x : ℝ≥0) (hx : x ∈ Icc s b) : ENNReal.ofReal x < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.coe_le_coe.mpr hx.2).trans_lt hb
  have hcoe (x : ℝ) (hx : x ∈ Icc (s : ℝ) (b : ℝ)) :
      x.toNNReal ∈ Icc s b ∧ (x.toNNReal : ℝ) = x := by
    have h := Real.coe_toNNReal x (s.coe_nonneg.trans hx.1)
    exact ⟨⟨NNReal.coe_le_coe.mp (h.symm ▸ hx.1), NNReal.coe_le_coe.mp (h.symm ▸ hx.2)⟩, h⟩
  have hstart : Real.exp (flowTime L b - flowTime L s) * (Real.sqrt d * r) = r := by
    rw [he, inv_mul_cancel_left₀ hs.ne']
  rw [← he] at hinit
  have hcmp := no_crossing (q := q) (a := a) (u := timeDeriv L a)
    (w := fun x => flowG L x * chiReal L x) (NNReal.coe_le_coe.mpr hsb) hB ht
    (by
      intro x hx
      obtain ⟨hh, hh'⟩ := hcoe x hx
      obtain ⟨hx0, hG, ha, hq, heq⟩ := hflow _ hh
      simpa only [hh'] using intensity_deriv hx0 (hsub _ hh) hG ha hq heq)
    (by
      intro x hx hf
      obtain ⟨hh, hh'⟩ := hcoe x hx
      rw [← hh']
      apply hbound _ hh
      intro y hy
      have hyx : (y : ℝ) ∈ Icc (s : ℝ) x :=
        ⟨NNReal.coe_le_coe.mpr hy.1, (NNReal.coe_le_coe.mpr hy.2).trans_eq hh'⟩
      apply threshold (by positivity) _ (hf y hyx)
      have hyt := ht ⟨hyx.1, hyx.2.trans hx.2⟩ (right_mem_Icc.mpr (NNReal.coe_le_coe.mpr hsb))
        (hyx.2.trans hx.2)
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (sub_le_sub hyt le_rfl)) (mul_nonneg hs.le hr)).trans (hstart.le.trans hrR))
    (hinit.trans_lt hU)
  rw [hstart] at hcmp
  exact hcmp.trans hinit

end Auxiliary438

open Auxiliary438

set_option linter.unusedVariables false in
theorem scalar_fourier_reciprocal_estimate_of_inputs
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
    (h_scalar_ratio_initial_taylor_estimates : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cσ : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let H := Real.log (1 / d)
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    ∀ b y : ℝ≥0, b ≤ β → flowTime L β - H / 2 ≤ flowTime L b →
      y ≤ b → flowTime L y = flowTime L b - H / 2 →
      Summable (fun z => (sigmaLaw L y z : ℂ) • mFourier z θ) ∧
      |(phi L y θ)⁻¹ - 1 - ρ y| ≤ C * ρ y ^ 2 ∧
      |a y - 1| ≤ C * (d * ρ y + ρ y ^ 2) ∧
      |phi L y θ - 1 + ρ y| ≤ C * ρ y ^ 2 ∧
      |ω y - 1 + (2 + uRate L y) * ρ y| ≤ C * ρ y ^ 2 ∧
      torusFreqNorm θ * corrLength L y ≤ C * R * d ^ (1 / 4 : ℝ))
    (h_scalar_ratio_derivative_before_crossing : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let H := Real.log (1 / d)
    let cR := (4 * (1 + R ^ 2 / 12))⁻¹
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    ∀ βs : ℝ≥0, βs ≤ β → flowTime L βs = flowTime L β - H / 2 →
    1 / 2 < phi L βs θ ∧ ∀ b ∈ Set.Icc βs β,
      Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧ flowLambda L b ≤ 2 * d ∧
      |xiSqReal L b / xiSqReal L β / Real.exp (flowTime L b - flowTime L β) - 1| ≤ C * d * H ∧
      ((∀ v ∈ Set.Icc βs b, 2 * cR < phi L v θ) → |timeDeriv L a b| ≤ C * R ^ 4 * d))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cσ : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d := by
  obtain ⟨A, hA, NA, hTaylor⟩ :=
    h_scalar_ratio_initial_taylor_estimates δ M c₀ K K' hδ hc₀ hc₀₁ Cσ
  obtain ⟨D, hD, ND, hDeriv⟩ :=
    h_scalar_ratio_derivative_before_crossing δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, Ct, hCt, _, _, _, _, NW, hWindow⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  have hC : 0 < 3 * A + 3 * D := by positivity
  obtain ⟨N, hN⟩ := small_window _ _ hC hCt
  refine ⟨3 * A + 3 * D, hC, max (max 1 N) (max NA (max ND NW)), ?_⟩
  intro L hL T hhist hσ β hβ h₀ hT θ d R hfreq ρ
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL, hLN⟩, hLA, hLD, hLW⟩ := hL
  obtain ⟨hS, hsmall⟩ := hN L hLN
  obtain ⟨-, hw, haux⟩ := hWindow L hLW T hhist
  have hβaux := haux β hβ (by linarith only [hS, h₀]) hT
  have hβ0 : (0 : ℝ) < β := lt_of_lt_of_le (by norm_num) hβaux.1
  have hβ' : ENNReal.ofReal β < criticalIntensity L := by simpa using hβ
  have hd : 0 < d := flowLambda_pos hL hβ0 hβ'
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨hd1, hu⟩ := hsmall d hd (h₀.trans hβaux.2.2.1)
  have hU := hu R hR hfreq
  have hlog := Real.log_nonneg (one_le_one_div hd hd1)
  obtain ⟨s, hs, hs0, hst⟩ := (hw β hβ h₀ hT).2.2.2.2
  have hst' : flowTime L s = flowTime L β - Real.log (1 / d) / 2 := by
    rw [hst]
    change flowTime L β - 1 / 2 * Real.log (1 / d) = _
    ring
  have he : Real.exp (flowTime L β - flowTime L s) = (Real.sqrt d)⁻¹ := by
    rw [hst', sub_sub_cancel, Real.exp_half, Real.exp_log (by positivity),
      one_div, Real.sqrt_inv]
  have he' : Real.exp (flowTime L s - flowTime L β) = Real.sqrt d := by
    rw [← neg_sub, Real.exp_neg, he, inv_inv]
  let a (x : ℝ) := (∑' z, (sigmaLaw L x z : ℂ) • mFourier z θ).re / phi L x.toNNReal θ ^ 2
  let q (x : ℝ) := (phi L x.toNNReal θ)⁻¹ - 1
  have hq (x : ℝ≥0) : q x = (phi L x θ)⁻¹ - 1 := by simp only [q, Real.toNNReal_coe]
  -- Use the scale ratio from the derivative input at s and Taylor with endpoint β.
  have hdv := (hDeriv L hLD T hhist β hβ h₀ hT θ hfreq s hs hst').2
  obtain ⟨-, hqs, has, -⟩ := hTaylor L hLA T hhist hσ β hβ h₀ hT θ hfreq
    β s le_rfl (by linarith only [hlog]) hs hst'
  have hX : 0 < xiSqReal L β := by
    have hpos := flowS_pos hL hβ0 hβ'
    have hχ := chiReal_pos hβ'
    simpa only [flowS, div_mul_cancel₀ _ hχ.ne'] using mul_pos hpos hχ
  have hscale := scale_error (k := torusFreqNorm θ) hd hD hX he'
    (hdv s (left_mem_Icc.mpr hs)).2.2.1
  have hr : 0 ≤ ρ β := by unfold ρ; positivity
  have hrR : ρ β ≤ R ^ 2 / 12 := by
    have hk : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg hk (corrLength_nonneg L β)) (le_max_right _ _) 2) (by norm_num)
  rw [← hq] at hqs ⊢
  have hi := initial_bound hA hD hd hd1 hR hr hrR (show 0 ≤ ρ s by unfold ρ; positivity)
    hscale hqs has hU
  apply window_comparison (a := a) hs hβ hd hr hrR (by positivity) he hi hU
  · intro x hx
    have hcrit := (ENNReal.coe_le_coe.mpr hx.2).trans_lt hβ
    have hm := clock_mono (s := s) hβ
    have hx' : (x : ℝ) ∈ Icc (s : ℝ) (β : ℝ) :=
      ⟨NNReal.coe_le_coe.mpr hx.1, NNReal.coe_le_coe.mpr hx.2⟩
    have hsb := NNReal.coe_le_coe.mpr hs
    have hauxx := haux x hcrit (hs0.trans (hm (left_mem_Icc.mpr hsb) hx' hx'.1))
      ((hm hx' (right_mem_Icc.mpr hsb) hx'.2).trans hT)
    have hx0 : 0 < (x : ℝ) := lt_of_lt_of_le (by norm_num) hauxx.1
    have hLam := flowLambda_pos (L := L) hL hx0 (by simpa using hcrit)
    have hG : 0 < flowG L x := lt_of_lt_of_le (by positivity) hauxx.2.2.2.1
    obtain ⟨-, -, -, ha, hq', -, heq⟩ := h_fourier_attachment_reciprocal_evolution L hL x hcrit θ
    exact ⟨hx0, hG, ha, hq', heq⟩
  · intro x hx hsafe
    apply (hdv x hx).2.2.2
    intro y hy
    simpa only [hq, sub_add_cancel, inv_inv] using hsafe y hy

end Z6
