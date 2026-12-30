module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux4
import Z6.Proofs.FourierVarianceThresholds
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.TwoPoint

/-!
# Scalar transport on the initial history

The integrating factor controls the reciprocal and the same first crossing controls the variation
of the ratio.
-/

public section

open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary447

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
      Real.exp (t b - t s) * (B + |q s - p| + |a s - 1|) ∧
    |a b - a s| ≤ (t b - t s) * B := by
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
  have hu' : ∀ x ∈ Ioo s b, |u x| ≤ B := fun x hx => hu x (Ioo_subset_Icc_self hx)
    (fun y hy => hnone y ⟨hy.1, (hy.2.trans_lt hx.2).le⟩)
  refine ⟨transport hsb hB ht hd hu' p, ?_⟩
  rw [← abs_of_nonneg (sub_nonneg.mpr (ht (left_mem_Icc.mpr hsb) (right_mem_Icc.mpr hsb) hsb))]
  apply comparison (F' := fun x => u x * w x) (E' := w) hsb
    (fun x hx => (hd x hx).2.2.2.continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt)
  intro x hx
  obtain ⟨hw, htx, -, hax⟩ := hd x (Ioo_subset_Icc_self hx)
  refine ⟨hax, htx, hw.ne', ?_⟩
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hu' x hx) (abs_nonneg _)

theorem scale_error {L : ℕ} {s b : ℝ≥0} {d D k : ℝ}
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
    (Auxiliary383.mul_log_le hd) hD.le)) (mul_nonneg hs.le hr)).trans_eq
  change D * (2 * Real.sqrt d) * (Real.sqrt d * r) = 2 * D * d * r
  linear_combination 2 * D * r * Real.sq_sqrt hd.le

/-- Here z is the initial Taylor variable, r the terminal one. The scale
comparison lets us transport the initial error relative to √d times r. -/
theorem initial_bound {A D d R r z q a : ℝ}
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

theorem window_comparison {L : ℕ} {s b : ℝ≥0} {a q : ℝ → ℝ} {d R r B U : ℝ}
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
    |q b - r| ≤ U ∧ |a b - a s| ≤ (flowTime L b - flowTime L s) * B := by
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
  exact ⟨hcmp.1.trans hinit, hcmp.2⟩

/-- Comparing the two evolution equations by the quotient rule recovers
the contact energy, without a separate transform identity. -/
theorem energy {L : ℕ} {x : ℝ} {φ ω : ℝ → ℝ} {N R g V : ℝ}
    (hx : 0 < x) (hw : derivWithin (flowTime L) (Ici 0) x ≠ 0)
    (hp : 0 < φ x)
    (hdφ : DifferentiableWithinAt ℝ φ (Ici 0) x)
    (hdω : DifferentiableWithinAt ℝ ω (Ici 0) x)
    (hφ : timeDeriv L φ x = ω x - φ x)
    (hω : timeDeriv L ω x = 2 * N - R - (2 + g) * ω x)
    (ha : timeDeriv L (fun y => ω y / φ y ^ 2) x =
      (2 * V - R - g * ω x) / φ x ^ 2) :
    N = V + (ω x / φ x ^ 2) ^ 2 * φ x ^ 3 := by
  unfold timeDeriv at hφ hω ha
  have h := hdω.hasDerivWithinAt.div (hdφ.hasDerivWithinAt.pow 2) (pow_ne_zero 2 hp.ne')
  change derivWithin (ω / φ ^ 2) (Ici 0) x / _ = _ at ha
  rw [h.derivWithin (uniqueDiffOn_Ici (0 : ℝ) x hx.le),
    (div_eq_iff hw).mp hφ, (div_eq_iff hw).mp hω] at ha
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] at ha
  field_simp [hp.ne', hw] at ha
  field_simp [hp.ne']
  linarith only [ha]

theorem positive_of_lambda {L : ℕ} {b : ℝ≥0} (hl : 0 < flowLambda L b) :
    0 < b ∧ 0 < xiSqReal L b := by
  have hξ : 0 < xiSqReal L b := by
    refine lt_of_le_of_ne (xiSqReal_nonneg L b) ?_
    intro h
    simp [flowLambda, flowS, ← h] at hl
  refine ⟨lt_of_le_of_ne zero_le ?_, hξ⟩
  rintro rfl
  -- The zero-intensity law is concentrated on the configuration with no edges.
  have hμ : percolationMeasure L 0 = Measure.dirac (fun _ : Bond => false) := by
    rw [← Measure.infinitePi_dirac (fun _ : Bond => false)]
    unfold percolationMeasure
    congr 1
    funext e
    rw [← ProbabilityTheory.bernoulliMeasure_zero true false]
    congr 1
    apply Subtype.ext
    simp
  have hs : spatialSecondMoment L 0 = 0 := by
    rw [spatialSecondMoment, hμ, lintegral_dirac]
    apply tsum_eq_zero_iff.mpr
    intro z
    have hz (v : Fin 6 → ℤ) (hm : v ∈ cluster (fun _ => false) 0) : v = 0 := by
      change Relation.ReflTransGen _ _ _ at hm
      induction hm with
      | refl => rfl
      | tail _ he _ =>
        obtain ⟨_, he⟩ := he
        cases he
    simp [hz z.val z.property]
  simp [xiSqReal, hs] at hξ

theorem small (C : ℝ) (hC : 0 < C) :
    ∃ j₀ ∈ Ioo (0 : ℝ) 1, ∀ j ∈ Ioo (0 : ℝ) j₀,
      1 ≤ Real.log (1 / j) ∧ C * Real.sqrt j < 1 / 4 ∧
      ∀ R : ℝ, 1 ≤ R → R ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
        C * R ^ 4 * Real.sqrt j < 1 / 4 := by
  have hc : ContinuousAt (fun x : ℝ => C * 256 * x ^ (15 / 32 : ℝ)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
  obtain ⟨ε, hε, hlim⟩ := Metric.continuousAt_iff.mp hc (1 / 4) (by norm_num)
  refine ⟨min ε (Real.exp (-1)), ⟨lt_min hε (Real.exp_pos _),
    (min_le_right _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))⟩, ?_⟩
  intro j hj
  have hd := hj.1
  have hje := hj.2.trans_le (min_le_right _ _)
  have hd1 := hje.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog : 1 ≤ Real.log (1 / j) := by
    rw [one_div, Real.log_inv]
    linarith only [(Real.log_lt_iff_lt_exp hd).mpr hje]
  have hl := hlim (x := j) (by simpa [Real.dist_eq, abs_of_pos hd] using (hj.2.trans_le (min_le_left _ _)))
  rw [Real.dist_eq, Real.zero_rpow (by norm_num : (15 / 32 : ℝ) ≠ 0), mul_zero,
    sub_zero] at hl
  suffices h : ∀ R : ℝ, 1 ≤ R → R ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
        C * R ^ 4 * Real.sqrt j < 1 / 4 by
    have hone := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1.le
      (by norm_num : -(1 / 128 : ℝ) ≤ 0)
    refine ⟨hlog, ?_, h⟩
    simpa using h 1 le_rfl (by linarith)
  intro R hR hfreq
  calc
    _ ≤ C * (4 * j ^ (-(1 / 128 : ℝ))) ^ 4 * Real.sqrt j := by gcongr
    _ = C * 256 * j ^ (15 / 32 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hd.le, Real.sqrt_eq_rpow]
      rw [← mul_assoc C, mul_assoc, ← Real.rpow_add hd]
      norm_num
    _ < 1 / 4 := (abs_lt.mp hl).2

/-- The spatial moment equation in clock time, in logarithmic coordinates. -/
theorem scale_window {L : ℕ} {s b : ℝ≥0} {j H : ℝ}
    (hsb : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hj : 0 < j) (hH : 0 < H)
    (htime : flowTime L b - flowTime L s = Real.log (1 / j))
    (hsmall : H * j * Real.log (1 / j) ≤ 1)
    (hflow : ∀ y ∈ Icc s b, 0 < y ∧ 0 < flowG L y ∧
      0 < xiSqReal L y ∧ |uRate L y| ≤ H * j ∧
      DifferentiableAt ℝ (fun x : ℝ => twoPointMoment L x.toNNReal 2) y ∧
      timeDeriv L (fun x : ℝ => twoPointMoment L x.toNNReal 2) y =
        (1 + uRate L y) * xiSqReal L y ∧
      twoPointMoment L y 2 = xiSqReal L y) :
    (∃ m ∈ Icc s b, flowTime L m = flowTime L b - Real.log (1 / j) / 2) ∧
    ∀ y ∈ Icc s b,
      |xiSqReal L y / xiSqReal L b / Real.exp (flowTime L y - flowTime L b) - 1| ≤
        216 * H * j * Real.log (1 / j) := by
  let T := flowTime L
  let w (x : ℝ) := flowG L x * chiReal L x
  let M (x : ℝ) := twoPointMoment L x.toNNReal 2
  let F (x : ℝ) := Real.log (M x) - T x
  have hd (x : ℝ) (hx : x ∈ Icc (s : ℝ) (b : ℝ)) :
      0 < w x ∧ HasDerivAt T (w x) x ∧
      HasDerivAt F (uRate L x * w x) x ∧ |uRate L x| ≤ H * j := by
    have he := Real.coe_toNNReal x (s.coe_nonneg.trans hx.1)
    have hy : x.toNNReal ∈ Icc s b :=
      ⟨NNReal.coe_le_coe.mp (he.symm ▸ hx.1), NNReal.coe_le_coe.mp (he.symm ▸ hx.2)⟩
    obtain ⟨hy0, hG, hξ, hu, hM, hMt, hM2⟩ := hflow _ hy
    have h0 : 0 < x := he ▸ NNReal.coe_pos.mpr hy0
    have hsub : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr hy.2).trans_lt hb
    rw [he] at hG hξ hu hM hMt hM2
    have hw := mul_pos hG (chiReal_pos hsub)
    have ht := derivWithin_flowTime h0.le hsub
    have ht' : HasDerivAt T (w x) x := by
      unfold w
      rw [← ht]
      exact (differentiableWithinAt_of_derivWithin_ne_zero
        (ht.trans_ne hw.ne')).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds h0)
    have hm : HasDerivAt M ((1 + uRate L x) * M x * w x) x := by
      rw [timeDeriv_eq _ h0.le hsub, derivWithin_of_mem_nhds (Ici_mem_nhds h0)] at hMt
      rw [show M x = _ from hM2, ← (div_eq_iff hw.ne').mp hMt]
      exact hM.hasDerivAt
    refine ⟨hw, ht', ?_, hu⟩
    have hp : M x ≠ 0 := hM2.trans_ne hξ.ne'
    convert (hm.log hp).sub ht' using 1
    field_simp
    ring
  have hm := clock_mono (s := s) hb
  have hsb' := NNReal.coe_le_coe.mpr hsb
  have hmono := hm (left_mem_Icc.mpr hsb') (right_mem_Icc.mpr hsb') hsb'
  have hcont : ContinuousOn T (Icc (s : ℝ) (b : ℝ)) :=
    fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt
  constructor
  · obtain ⟨m, hm', hmt⟩ := intermediate_value_Icc hsb' hcont
      (show T b - Real.log (1 / j) / 2 ∈ Icc (T s) (T b) by
        unfold T; constructor <;> linarith only [htime, hmono])
    have he := Real.coe_toNNReal m (s.coe_nonneg.trans hm'.1)
    exact ⟨m.toNNReal, ⟨NNReal.coe_le_coe.mp (he.symm ▸ hm'.1),
      NNReal.coe_le_coe.mp (he.symm ▸ hm'.2)⟩, by rw [he]; exact hmt⟩
  intro y hy
  have hy' : (y : ℝ) ∈ Icc (s : ℝ) (b : ℝ) :=
    ⟨NNReal.coe_le_coe.mpr hy.1, NNReal.coe_le_coe.mpr hy.2⟩
  have hsub := Icc_subset_Icc_left (b := (b : ℝ)) hy'.1
  have ht₁ := hm (left_mem_Icc.mpr hsb') hy' hy'.1
  have ht₂ := hm hy' (right_mem_Icc.mpr hsb') hy'.2
  have hcmp : |F b - F y| ≤ |T b - T y| * (H * j) := by
    apply comparison (F' := fun x => uRate L x * w x) (E' := w) hy'.2
      (fun x hx => (hd x (hsub hx)).2.2.1.continuousAt.continuousWithinAt) (hcont.mono hsub)
    intro x hx
    obtain ⟨hw, ht, hf, hu⟩ := hd x (hsub (Ioo_subset_Icc_self hx))
    refine ⟨hf, ht, hw.ne', ?_⟩
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [abs_sub_comm (F b), abs_of_nonneg (sub_nonneg.mpr ht₂), mul_comm (T b - T y)] at hcmp
  have hlog := hcmp.trans (mul_le_mul_of_nonneg_left
    (show T b - T y ≤ Real.log (1 / j) by unfold T; linarith only [htime, ht₁]) (by positivity))
  have hex (v : ℝ≥0) (hv : v ∈ Icc s b) : Real.exp (Real.log (M v)) = xiSqReal L v := by
    obtain ⟨-, -, hξ, -, -, -, hv'⟩ := hflow v hv
    simp only [M, Real.toNNReal_coe, hv', Real.exp_log hξ]
  have heq : Real.exp (F y - F b) = xiSqReal L y / xiSqReal L b /
      Real.exp (T y - T b) := by
    rw [show F y - F b = Real.log (M y) - Real.log (M b) - (T y - T b) by unfold F; ring,
      Real.exp_sub, Real.exp_sub, hex y hy, hex b (right_mem_Icc.mpr hsb)]
  rw [← heq]
  apply (Real.abs_exp_sub_one_le (hlog.trans hsmall)).trans
  linarith only [hlog, abs_nonneg (F y - F b)]

theorem profile_bounds {j R H C p r a V N m : ℝ}
    (hj : 0 < j) (hH : 1 ≤ H) (hC : 216 * H ≤ C) (hR : 1 ≤ R)
    (hr : 0 ≤ r) (hrR : r ≤ R ^ 2 / 12)
    (hsm : C * R ^ 4 * Real.sqrt j < 1 / 4)
    (hq : |p⁻¹ - 1 - r| ≤ C * R ^ 4 * Real.sqrt j)
    (ha : |a - 1| ≤ C * R ^ 4 * j * Real.log (1 / j))
    (hV : V ≤ H * j) (he : N = V + a ^ 2 * p ^ 3)
    (hm : m ^ 2 * p ≤ N) :
    1 / (1 + r) / C ≤ p ∧ p ≤ C * (1 / (1 + r)) ∧ m ≤ C * (1 / (1 + r)) := by
  have hC0 : 0 < C := by linarith
  have hR0 : 0 < R := by linarith
  have hp : 0 < p := inv_pos.mp (by linarith [(abs_le.mp hq).1])
  have hp1 : 1 ≤ p * (2 * (1 + r)) := by
    rw [mul_comm, ← div_le_iff₀ hp, one_div]
    linarith [(abs_le.mp hq).2]
  have hp2 : p * (1 + r) ≤ 2 := by
    rw [mul_comm, ← le_div_iff₀ hp, div_eq_mul_inv]
    linarith [(abs_le.mp hq).1]
  have hr2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hinv : 1 ≤ 3 * R ^ 2 * p := by
    have := mul_le_mul_of_nonneg_right (show 2 * (1 + r) ≤ 3 * R ^ 2 by linarith) hp.le
    linarith
  have hV' : V ≤ p ^ 3 := by
    have h1 : 27 * R ^ 6 * (H * j) ≤ 1 := by
      calc
        _ = (27 * H) * R ^ 6 * j := by ring
        _ ≤ C ^ 2 * R ^ 8 * (Real.sqrt j) ^ 2 := by
          rw [Real.sq_sqrt hj.le]
          have hle : 27 * H ≤ C ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul hle (pow_le_pow_right₀ hR
            (show 6 ≤ 8 by decide)) (by positivity) (sq_nonneg _)) hj.le
        _ = (C * R ^ 4 * Real.sqrt j) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    apply hV.trans
    apply le_of_mul_le_mul_left _ (show 0 < 27 * R ^ 6 by positivity)
    exact h1.trans ((one_le_pow₀ (n := 3) hinv).trans_eq (by ring))
  have ha' : |a - 1| ≤ 1 := by
    rw [mul_assoc (C * R ^ 4)] at ha
    have := mul_le_mul_of_nonneg_left (Auxiliary383.mul_log_le hj)
      (show 0 ≤ C * R ^ 4 by positivity)
    linarith
  have h2 : a ^ 2 ≤ 4 := by nlinarith [abs_le.mp ha']
  have hm' : m ≤ 3 * p := by
    have hh : m ^ 2 * p ≤ (3 * p) ^ 2 * p := by
      linarith only [he, hm, hV', mul_le_mul_of_nonneg_right h2 (pow_nonneg hp.le 3),
        pow_nonneg hp.le 3]
    nlinarith [le_of_mul_le_mul_right hh hp]
  rw [mul_one_div, div_div, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by linarith, ?_⟩
  · have := mul_le_mul_of_nonneg_left (show 2 ≤ C by linarith)
      (show 0 ≤ p * (1 + r) by positivity)
    linarith
  · linarith [mul_le_mul_of_nonneg_right hm' (show 0 ≤ 1 + r by positivity)]

theorem variation_bound {j D A a b q R : ℝ}
    (hj : 0 < j) (hlog : 1 ≤ Real.log (1 / j)) (hA : 0 < A) (hD : 0 < D)
    (hi : (Real.sqrt j)⁻¹ * (D * R ^ 4 * j + |q| + |a - 1|) ≤
      (3 * A + 3 * D) * R ^ 4 * Real.sqrt j)
    (hv : |b - a| ≤ Real.log (1 / j) / 2 * (D * R ^ 4 * j)) :
    |b - 1| ≤ 2 * (3 * A + 3 * D) * R ^ 4 * j * Real.log (1 / j) := by
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hj), mul_left_comm (Real.sqrt j),
    Real.mul_self_sqrt hj.le] at hi
  have hh : |a - 1| ≤ (3 * A + 3 * D) * R ^ 4 * j := by
    linarith only [abs_nonneg q, hi, show 0 ≤ D * R ^ 4 * j by positivity]
  apply (abs_sub_le b a 1).trans
  have hl := zero_le_one.trans hlog
  linarith only [hv, hh, le_mul_of_one_le_right (show 0 ≤ (3 * A + 3 * D) * R ^ 4 * j by
    positivity) hlog, show 0 ≤ A * R ^ 4 * j * Real.log (1 / j) by positivity,
    show 0 ≤ D * R ^ 4 * j * Real.log (1 / j) by positivity]

private theorem scalar_ratio_bound {d R φ n : ℝ} (hd : 0 ≤ d) (hR : 1 ≤ R)
    (hφ : 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < φ) (hn : |n| ≤ 24 * d) :
    |n / φ ^ 2| ≤ 216 * R ^ 4 * d := by
  have hq : 0 < 4 * (1 + R ^ 2 / 12) := by positivity
  have hφpos : 0 < φ := (mul_pos (by norm_num) (inv_pos.mpr hq)).trans hφ
  have hR₂ : 1 ≤ R ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hR 2
  have hqle : 4 * (1 + R ^ 2 / 12) ≤ 2 * (3 * R ^ 2) := by linarith
  have hdenom : 1 ≤ 3 * R ^ 2 * φ := by
    have hqφ : 2 < φ * (4 * (1 + R ^ 2 / 12)) :=
      (div_lt_iff₀ hq).mp (by simpa only [div_eq_mul_inv] using hφ)
    have h := mul_le_mul_of_nonneg_left hqle hφpos.le
    linarith
  have hdenom₂ : 1 ≤ (3 * R ^ 2 * φ) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hdenom 2
  rw [abs_div, abs_of_nonneg (sq_nonneg φ), div_le_iff₀ (pow_pos hφpos _)]
  calc
    |n| ≤ 24 * d := hn
    _ ≤ 24 * d * (3 * R ^ 2 * φ) ^ 2 := le_mul_of_one_le_right (by positivity) hdenom₂
    _ = 216 * R ^ 4 * d * φ ^ 2 := by ring

theorem initial_ratio {H j D R c A C z r p w u : ℝ}
    (hH : 1 ≤ H) (hj : 0 < j) (hD : 0 < D) (hR : 1 ≤ R)
    (hc : 1 ≤ c) (hA : A = (12 * c + 8) * H) (hC : C = 2 * (3 * A + 3 * D))
    (hr : 0 ≤ r) (hrR : r ≤ R ^ 2 / 12) (hz : 0 ≤ z)
    (hscale : |z - Real.sqrt j * r| ≤ 2 * D * j * r)
    (hsm : C * R ^ 4 * Real.sqrt j < 1 / 4)
    (hp : |p - 1 + z| ≤ c * z ^ 2)
    (hw : |w - 1 + (2 + u) * z| ≤ c * z ^ 2)
    (hu : |u| ≤ H * j) :
    |p⁻¹ - 1 - z| ≤ A * z ^ 2 ∧ |w / p ^ 2 - 1| ≤ A * (j * z + z ^ 2) := by
  have hAc : 12 * c + 8 ≤ A := hA ▸ le_mul_of_one_le_right (by linarith) hH
  have hR4 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hDsmall : 2 * D * Real.sqrt j ≤ 1 := by
    have hle : 2 * D ≤ C := by linarith
    have hh := hle.trans (le_mul_of_one_le_right (by linarith : 0 ≤ C) (one_le_pow₀
      (n := 4) hR))
    linarith only [hsm, mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg j)]
  have hzR : z ≤ R ^ 4 * Real.sqrt j := by
    have he : 2 * D * j * r ≤ Real.sqrt j * r := by
      calc
        _ = 2 * D * Real.sqrt j * (Real.sqrt j * r) := by
          linear_combination -2 * D * r * Real.sq_sqrt hj.le
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hDsmall
    have h := mul_le_mul_of_nonneg_right (show 2 * r ≤ R ^ 4 by linarith [sq_nonneg R])
      (Real.sqrt_nonneg j)
    linarith only [he, h, (abs_le.mp hscale).2]
  have hcz : c * z ≤ 1 / 4 := by
    rw [mul_assoc C] at hsm
    exact (mul_le_mul (show c ≤ C by linarith) hzR hz (by linarith)).trans hsm.le
  have hz' : z ≤ 1 / 4 := (le_mul_of_one_le_left hz hc).trans hcz
  have hH0 := zero_lt_one.trans_le hH
  obtain ⟨h₁, h₂⟩ := Auxiliary383.arith_core (zero_le_one.trans hc) hz hz' hcz
    (mul_pos hH0 hj).le hp hw (by linarith only [hu, mul_pos hH0 hj])
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hAc (sq_nonneg _)), h₂.trans ?_⟩
  rw [hA]
  linarith only [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg z) hH)
    (show 0 ≤ 12 * c + 8 by linarith)]

theorem derivative_bound {j H R p V E g l w : ℝ}
    (hj : 0 < j) (hH : 0 < H) (hR : 1 ≤ R)
    (hp : 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < p)
    (hV : V ≤ H * j) (hV0 : 0 ≤ V) (hE : E ≤ H * j) (hg : |g| ≤ H * j)
    (hl : |l| ≤ 2 * E - g) (hw : |w| ≤ 1) :
    |(2 * V - l - g * w) / p ^ 2| ≤ 216 * H * R ^ 4 * j := by
  have hnum : |2 * V - l - g * w| ≤ 24 * (H * j) := by
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) le_rfl).trans
    rw [abs_of_nonneg (show 0 ≤ 2 * V by positivity), abs_mul]
    have hgw := mul_le_of_le_one_right (abs_nonneg g) hw
    linarith only [hgw, hl, hg, hV, hE, neg_abs_le g, mul_pos hH hj]
  exact (scalar_ratio_bound (mul_pos hH hj).le hR hp hnum).trans_eq (by ring)

theorem coeff_bounds {L : ℕ} {b : ℝ≥0} {d : ℝ} (hd : 0 ≤ d)
    (h : eta1 L b + eta2 L b + (⨆ k, markVariance L b k) ≤ ENNReal.ofReal d)
    (θ : UnitAddTorus (Fin 6)) :
    (markVariance L b θ).toReal ≤ d ∧ (eta1 L b).toReal ≤ d := by
  have hle {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal d) : x.toReal ≤ d := by
    simpa only [ENNReal.toReal_ofReal hd] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  exact ⟨hle ((le_iSup (fun k => markVariance L b k) θ).trans ((le_add_left le_rfl).trans h)),
    hle ((le_add_right le_rfl).trans ((le_add_right le_rfl).trans h))⟩

end Auxiliary447
end Z6
