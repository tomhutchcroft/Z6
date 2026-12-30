module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Assembly.MomentGenerator
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import all Z6.Evolution.StoppedNormalizedVolumeMoments
import all Z6.Proofs.OddFirstPathTail

/-!
# Cluster graph truncation on the history window: the analytic block

The constant block of the proof of `genuine_graph_leaf_sums_and_truncation_of_inputs`, and of
`ctl_analytic`, restated on local hypotheses at one intensity instead of the entry history: the
intensity lies in `[1/2, 2]`, the flow time is at least one, the flow ratio `B` is bounded, and
the normalized volume moments are bounded up to a fixed order. The threshold `x` is an arbitrary
real at least `8 M`.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2701

open Auxiliary1205

theorem hist_margin {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : 1 ≤ flowTime L β) (hb0 : 1/2 ≤ (β:ℝ)) : 1/2 + 1/8 ≤ (β:ℝ) := by
  have hb' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have ht : 8/3 < chiReal L β := by
    have h := Real.exp_le_exp.mpr hs
    rw [flowTime,Real.exp_log (chiReal_pos hb')] at h
    linarith [Real.exp_one_gt_d9]
  have hhalf := Auxiliary269.chiReal_half_le hL
  have hh : 1/2 < (β:ℝ) := hb0.lt_of_ne (by intro he; rw [← he] at ht; linarith)
  have der (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) β) :
      HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L x) x ∧ flowG L x ≤ 1 := by
    have hx0 : 0 < x := by linarith [hx.1]
    have hxc : ENNReal.ofReal x < criticalIntensity L := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb'
    let b : ℝ≥0 := ⟨x,hx0.le⟩
    have hbc : (b:ℝ≥0∞) < criticalIntensity L := by rw [← ENNReal.ofReal_coe_nnreal]; exact hxc
    have hm := (moment_generator hL hbc).2.1
    have hg := Auxiliary49.flowG_pos_of_mean_one hbc hm
    exact ⟨Auxiliary1007.reciprocal_chi_deriv hx0 hxc hg,Auxiliary103.flowG_le_one hL hbc hg hm⟩
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ hh (fun x hx => (der x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (der x (Ioo_subset_Icc_self hx)).1)
  have h1 := one_div_le_one_div_of_le (chiReal_pos ((ENNReal.ofReal_le_ofReal hb0).trans_lt hb')) hhalf
  have h2 := one_div_le_one_div_of_le (by norm_num) ht.le
  rw [one_div] at h1
  rw [one_div,one_div] at h2
  have he' := (eq_div_iff (sub_pos.mpr hh).ne').mp he
  change -flowG L x * ((β:ℝ) - 1/2) = (chiReal L β)⁻¹ - (chiReal L (1/2))⁻¹ at he'
  norm_num at h1 h2
  linarith [mul_le_mul_of_nonneg_right (der x (Ioo_subset_Icc_self hx)).2 (sub_nonneg.mpr hb0)]

theorem hist_earlier {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : 1 ≤ flowTime L β) (hb0 : 1/2 ≤ (β:ℝ)) (hg : 0 < flowG L β)
    {M x : ℝ} (hM : 2 ≤ M) (hx : 8*M ≤ x) (hB : flowB L β ≤ M) :
    zetaReal L β ≤ (M * (flowG L β * chiReal L β)) ^ 2 ∧
    ∃ y : ℝ≥0, 1/2 ≤ (y:ℝ) ∧ y < β ∧ (β:ℝ)-y = x⁻¹/(flowG L β * chiReal L β) ∧
      ((β:ℝ)-y) * Real.sqrt (x*zetaReal L β) ≤ M := by
  have hh : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hh
  have hz := one_le_zetaReal hh
  have hx1 : 1 ≤ x := by linarith
  unfold flowB flowV at hB
  rw [Real.sqrt_div (by linarith), Real.sqrt_sq hc.le,div_le_iff₀ hg,div_le_iff₀ hc,mul_assoc] at hB
  have hm := Real.one_le_sqrt.mpr hz
  have hgc := mul_pos hg hc
  refine ⟨(Real.sqrt_le_iff.mp hB).2,?_⟩
  let d := x⁻¹ / (flowG L β * chiReal L β)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/8 := by
    rw [show d = 1/(x*(flowG L β * chiReal L β)) by unfold d; field_simp]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [mul_le_mul_of_nonneg_right hx hgc.le])
  have hy : 1/2 ≤ (β:ℝ) - d := by linarith [hist_margin hL hb hs hb0]
  refine ⟨⟨(β:ℝ)-d,by linarith⟩,hy,show (β:ℝ)-d < β from sub_lt_self _ hd,
    sub_sub_cancel _ _,?_⟩
  change ((β:ℝ)-((β:ℝ)-d)) * _ ≤ _
  rw [sub_sub_cancel,Real.sqrt_mul (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
  unfold d; field_simp
  nlinarith [Real.sqrt_le_self_iff.mpr (.inr hx1)]

/-- The normalized volume moments as biased averages, as in
`Z6.Evolution.StoppedNormalizedVolumeMoments`. -/
theorem hist_moment {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) {B : ℝ} (i : ℕ)
    (h : (volumeMoment L β (i + 1)).toReal / (chiReal L β * zetaReal L β ^ (i + 1 - 1)) ≤ B) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ i) ≤ ENNReal.ofReal B := by
  rw [volumeBiased_normalizedVolume_pow hb i]
  exact ENNReal.ofReal_le_ofReal (by simpa using h)

theorem hist_setup (p n : ℕ) (hj : 1 ≤ p + n) {M B : ℝ} (hM : 2 ≤ M) (hB : 0 < B) :
    ∃ W > (0 : ℝ), ∃ R > (0 : ℝ), ∃ S > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {x : ℝ}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) → (β:ℝ) ≤ 2 → 1 ≤ flowTime L β →
      flowB L β ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ 4 * (p + n) + 5 →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B) →
      8 * M ≤ x →
      (∀ i ≤ 4 * (p + n) + 4,
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ i) ≤
          ENNReal.ofReal B) ∧
      pair L β (tail L β x n) ≤ ENNReal.ofReal (chiReal L β ^ 2 * (W / (flowG L β * x ^ p))) ∧
      avg L β (fun A => ENNReal.ofReal (Z L β A) ^ (2 * (p + n))) ≤
        susceptibility L β * ENNReal.ofReal B ∧
      avg L β (exc L β x (p + n)) ≤
        susceptibility L β * ENNReal.ofReal ((B + (S + S) + (R + B)) / flowG L β) ∧
      W = B + (R + B) + 2 * (B + (S + S) + (R + B)) := by
  let j := p + n
  obtain ⟨K₁, hK₁, hscore⟩ := pair_score j hj
  obtain ⟨Cs, hCs, hseed⟩ := seed_est M
  let R := K₁ * B * M ^ (2 * j)
  let S := Cs * (1 + (8 ^ j) ^ 2 * B)
  let W := B + (R + B) + 2 * (B + (S + S) + (R + B))
  have hM0 : 0 < M := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hS : 0 < S := by unfold S; positivity
  have hW : 0 < W := by unfold W; positivity
  refine ⟨W, hW, R, hR, S, hS, fun {L β x} hL hb hb12 hb2 hft hBflow hmom hx => ?_⟩
  have hh : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hg := Auxiliary49.flowG_pos_of_mean_one hb (moment_generator hL hb).2.1
  have hg1 := Auxiliary103.flowG_le_one hL hb hg (moment_generator hL hb).2.1
  obtain ⟨hscale, y, hy, hyb, hdiff, hgap⟩ := hist_earlier hL hb hft hb12 hg hM hx hBflow
  have hx2 : 2 ≤ x := by linarith only [hx, hM]
  have hx0 : 0 < x := by linarith only [hx2]
  have hv (i : ℕ) (hi : i ≤ 4 * j + 4) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ i) ≤
        ENNReal.ofReal B :=
    hist_moment hb i (hmom (i + 1) (by omega) (by omega))
  have rate := rate_moment hL hb hg hM0 hK₁ hB hscale j (hscore hL hb12 hb)
    (by simpa using hmom (j + 1) (by omega) (by omega))
  have hse (m : ℕ) (hm' : m = 1 ∨ m = 2) :
      ENNReal.ofReal (x ^ j) * avg L β (big L y β x m) ≤
        susceptibility L β * ENNReal.ofReal S := by
    refine hseed hL hb hy hyb hb2 hx0 hgap j m hj (by omega) ?_ hB
      (hv _ (by rcases hm' with rfl | rfl <;> omega))
    intro A ha
    have hz := zero_lt_one.trans_le (one_le_zetaReal hh)
    have hc := chiReal_pos hh
    have hgc := mul_pos hg hc
    exact (Auxiliary1007.F_bounds L hb hyb.le m hm' _ _ _ x x⁻¹ _ hz hgc
      hdiff.symm (by positivity) (by field_simp; linarith only [hx2]) hx0.le
      (by field_simp; exact le_rfl) A ha).1
  have hv2 := avg_vol hb (hv (2 * j) (by omega))
  have htail := tail_bound hL hb hg hg1 hyb.le hx2 hdiff hj (show p + n = j from rfl) hB hR
    hS hv2 rate hse
  exact ⟨hv, htail, hv2,
    Aux5Split.ptl_exc hL hb hg hg1 hyb.le hx2 hdiff hj hB hR hS hv2 rate hse, rfl⟩

end Auxiliary2701
end Z6
