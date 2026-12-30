module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.AlternatingSmallSeedScale

/-! # Small-seed scale step on a coarse history: helpers -/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary2837

/-- The flow time is monotone below the critical intensity. -/
theorem hist_time_mono {L : ℕ} {x y : ℝ} (hxy : x ≤ y)
    (hy : ENNReal.ofReal y < criticalIntensity L) : flowTime L x ≤ flowTime L y :=
  Real.log_le_log (chiReal_pos ((ENNReal.ofReal_le_ofReal hxy).trans_lt hy))
    (ENNReal.toReal_mono (susceptibility_lt_top hy).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hxy)))

/-- Intermediate value step with a uniform lower bound `g ≤ G` on the interval: the earlier
point `y` has susceptibility ratio `r` and `(b - y) g χ(y) ≤ 1`. -/
theorem hist_interp {L : ℕ} {a b r g : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < g) (hG : ∀ x ∈ Icc a b, g ≤ flowG L x)
    (hlo : chiReal L a ≤ r * chiReal L b) (hr : r < 1) :
    ∃ y : ℝ≥0, a ≤ (y : ℝ) ∧ (y : ℝ) < b ∧ chiReal L y / chiReal L b = r ∧
      (b - y) * (g * chiReal L y) ≤ 1 := by
  have hχ := chiReal_pos hb
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < chiReal L x :=
    chiReal_pos ((ENNReal.ofReal_le_ofReal hx.2).trans_lt hb)
  have hder (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (chiReal L) (flowG L x * chiReal L x ^ 2) x := by
    have hx₀ : 0 < x := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ha).trans_le hx.1
    have gx : 0 < flowG L x := hg.trans_le (hG x hx)
    have he : deriv (chiReal L) x = flowG L x * chiReal L x ^ 2 := by
      rw [flowG_eq_deriv _ hx₀, div_mul_cancel₀ _ (pow_ne_zero _ (hpos x hx).ne')]
    rw [← he]
    exact (differentiableAt_of_deriv_ne_zero
      (he.trans_ne (mul_pos gx (pow_pos (hpos x hx) _)).ne')).hasDerivAt
  have hlt := mul_lt_of_lt_one_left hχ hr
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hab
    (show ContinuousOn (chiReal L) (Icc a b) from
      fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (show r * chiReal L b ∈ Icc (chiReal L a) (chiReal L b) from ⟨hlo, hlt.le⟩)
  have hyb : y < b := hy.2.lt_of_ne (fun e => (he.trans_lt hlt).ne (congrArg _ e))
  have hy₁ := ha.trans hy.1
  refine ⟨⟨y, (by linarith only [hy₁])⟩, hy.1, hyb, (div_eq_iff hχ.ne').mpr he, ?_⟩
  change (b - y) * (g * chiReal L y) ≤ 1
  have hsub : Icc y b ⊆ Icc a b := Icc_subset_Icc_left hy.1
  have hinv (x : ℝ) (hx : x ∈ Icc y b) :
      HasDerivAt (fun t => (chiReal L t)⁻¹) (-flowG L x) x := by
    have hxχ := hpos x (hsub hx)
    convert (hder x (hsub hx)).fun_inv hxχ.ne' using 1
    field_simp
  obtain ⟨u, hu, hm⟩ := exists_hasDerivAt_eq_slope (fun t => (chiReal L t)⁻¹)
    (fun t => -flowG L t) hyb (fun x hx => (hinv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hinv x (Ioo_subset_Icc_self hx))
  have hΔ := sub_pos.mpr hyb
  have hmean := (eq_div_iff hΔ.ne').mp hm
  have hχy := hpos y hy
  have hgu := hG u (hsub (Ioo_subset_Icc_self hu))
  have hbound : (b - y) * g ≤ 1 / chiReal L y := by
    rw [one_div]
    linarith only [hmean, inv_pos.mpr hχ, mul_le_mul_of_nonneg_left hgu hΔ.le]
  rw [← mul_assoc]
  exact (le_div_iff₀ hχy).mp hbound

/-- The small-seed scale step at a late history point. -/
theorem hist_core {L : ℕ} {a b j γ c₀ C₀ M D : ℝ} {βa β : ℝ≥0}
    (hj : 0 < j) (hj1 : j < 1) (hγ2 : γ ≤ 2)
    (hc₀ : 0 < c₀) (hM : 1 ≤ M)
    (hsmallM : max 1 (1 / c₀) * M * j ^ (γ / 2) < 1)
    (hlow : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L → flowTime L x ∈ Icc a b →
      c₀ ≤ flowG L x ∧ 1 / 2 ≤ (x : ℝ))
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβb : flowTime L β ≤ b)
    (hGβ : flowG L β ≤ C₀) (hBβ : flowB L β ≤ M)
    (hβa : (βa : ℝ≥0∞) < criticalIntensity L) (hta : flowTime L βa = a)
    (hgap : a + 1 * Real.log (1 / j) ≤ flowTime L β)
    (hseed : ∀ βy : ℝ≥0,
      (βy : ℝ≥0∞) < criticalIntensity L ∧ flowTime L βy ∈ Icc a b → βy < β →
      ∀ R : ℝ, 0 ≤ R → ((β : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      volumeBiased L β (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0) ≤
        ENNReal.ofReal D * (susceptibility L βy / susceptibility L β) *
          volumeBiased L βy (fun _ => 1) ^ (1 - 1 / (2 : ℝ))) :
    volumeBiased L β (fun A => if normalizedVolume L β A < j ^ γ then 1 else 0) ≤
      ENNReal.ofReal (max 1 D * max 1 (1 / c₀) * M * j ^ (γ / 2)) := by
  set κ := max 1 (1 / c₀) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hba : ENNReal.ofReal (βa : ℝ) < criticalIntensity L := by simpa using hβa
  have hlog : 0 < Real.log (1 / j) := Real.log_pos ((one_lt_div hj).mpr hj1)
  have hab : a ≤ b := by linarith only [hgap, hβb, hlog]
  have hlt : βa < β := by
    by_contra h
    have := hist_time_mono (L := L) (NNReal.coe_le_coe.mpr (not_lt.mp h)) hba
    linarith only [this, hta, hgap, hlog]
  have hmem (x : ℝ≥0) (hx : (x : ℝ) ∈ Icc (βa : ℝ) β) :
      (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Icc a b := by
    have hxc : (x : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hx.2)).trans_lt hβ
    have hx' : ENNReal.ofReal (x : ℝ) < criticalIntensity L := by simpa using hxc
    exact ⟨hxc, hta ▸ hist_time_mono hx.1 hx', (hist_time_mono hx.2 hb).trans hβb⟩
  have hG (x : ℝ) (hx : x ∈ Icc (βa : ℝ) β) : c₀ ≤ flowG L x := by
    have hx0 : 0 ≤ x := βa.coe_nonneg.trans hx.1
    have hx' : ((x.toNNReal : ℝ≥0) : ℝ) ∈ Icc (βa : ℝ) β := by
      rw [Real.coe_toNNReal _ hx0]; exact hx
    obtain ⟨hxc, hxt⟩ := hmem _ hx'
    have := (hlow _ hxc hxt).1
    rwa [Real.coe_toNNReal _ hx0] at this
  have ha : 1 / 2 ≤ (βa : ℝ) := (hlow βa hβa ⟨hta.ge, hta ▸ hab⟩).2
  have hpow : j ≤ j ^ (γ / 2) := by
    have := Real.rpow_le_rpow_of_exponent_ge hj hj1.le (show γ / 2 ≤ 1 by linarith only [hγ2])
    rwa [Real.rpow_one] at this
  have hjp := Real.rpow_pos_of_pos hj (γ / 2)
  have hjr : j ≤ κ * M * j ^ (γ / 2) := by
    have : 1 ≤ κ * M := one_le_mul_of_one_le_of_one_le hκ1 hM
    nlinarith only [this, hpow, hjp]
  have hlo : chiReal L βa ≤ κ * M * j ^ (γ / 2) * chiReal L β := by
    rw [← exp_flowTime hba, ← exp_flowTime hb, hta]
    have he : Real.exp (a + Real.log (1 / j)) ≤ Real.exp (flowTime L β) :=
      Real.exp_le_exp.mpr (by linarith only [hgap])
    rw [Real.exp_add, Real.exp_log (by positivity)] at he
    calc Real.exp a = j * (Real.exp a * (1 / j)) := by field_simp
      _ ≤ j * Real.exp (flowTime L β) := mul_le_mul_of_nonneg_left he hj.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hjr (Real.exp_pos _).le
  obtain ⟨y, hay, hyb, he, hgy⟩ :=
    hist_interp ha (NNReal.coe_le_coe.mpr hlt.le) hb hc₀ hG hlo hsmallM
  have hyβ : y < β := NNReal.coe_lt_coe.mp hyb
  have hSy := hmem y ⟨hay, hyb.le⟩
  have hχ := chiReal_pos hb
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb)
  have hGβ₀ : 0 < flowG L β := hc₀.trans_le (hlow β hβ ⟨by linarith only [hgap, hlog], hβb⟩).1
  have hR : 0 ≤ j ^ γ * zetaReal L β := (mul_pos (Real.rpow_pos_of_pos hj γ) hz).le
  have hsqrtR : Real.sqrt (j ^ γ * zetaReal L β) =
      j ^ (γ / 2) * (flowB L β * flowG L β * chiReal L β) := by
    have hpow' : Real.sqrt (j ^ γ) = j ^ (γ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hj.le]
      ring_nf
    rw [Real.sqrt_mul (Real.rpow_pos_of_pos hj γ).le, hpow', flowB, flowV,
      Real.sqrt_div hz.le, Real.sqrt_sq hχ.le]
    field_simp
  have hχy : chiReal L y = κ * M * j ^ (γ / 2) * chiReal L β := (div_eq_iff hχ.ne').mp he
  have hB0 : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hGβ₀.le
  have hC₀ : 0 < C₀ := hGβ₀.trans_le hGβ
  have hκM : 0 < κ * M := by positivity
  have hsq : ((β : ℝ) - y) * Real.sqrt (j ^ γ * zetaReal L β) ≤ C₀ := by
    have hkey : ((β : ℝ) - y) * Real.sqrt (j ^ γ * zetaReal L β) * (κ * M) =
        (((β : ℝ) - y) * chiReal L y) * (flowB L β * flowG L β) := by
      rw [hsqrtR, hχy]; ring
    have hP : ((β : ℝ) - y) * chiReal L y ≤ 1 / c₀ := by
      rw [le_div_iff₀ hc₀]; linarith only [hgy]
    have hP0 : 0 ≤ ((β : ℝ) - y) * chiReal L y :=
      mul_nonneg (sub_nonneg.mpr hyb.le)
        (chiReal_pos ((ENNReal.ofReal_le_ofReal hyb.le).trans_lt hb)).le
    have hQ : flowB L β * flowG L β ≤ M * C₀ :=
      mul_le_mul hBβ hGβ hGβ₀.le (zero_le_one.trans hM)
    have h1 : (((β : ℝ) - y) * chiReal L y) * (flowB L β * flowG L β) ≤ 1 / c₀ * (M * C₀) :=
      mul_le_mul hP hQ (mul_nonneg hB0 hGβ₀.le) (by positivity)
    have h2 : 1 / c₀ * (M * C₀) ≤ κ * (M * C₀) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    refine le_of_mul_le_mul_right ?_ hκM
    rw [hkey]
    linarith only [h1, h2]
  have hD : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  refine (seed_prob hβ hyβ hD (le_max_right 1 D)
    (hseed y hSy hyβ _ hR hsq)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [mul_div_assoc, he]
  ring

end Auxiliary2837

end Z6

end
