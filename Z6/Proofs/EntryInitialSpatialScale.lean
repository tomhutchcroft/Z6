module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Bridge.Critical
import Z6.Model.Monotonicity
import Z6.Bridge.Law
import PercLib.Percolation.Bond.Intensity

/-!
# The initial spatial scale

The first merger loss controls the termwise derivatives. At a slightly larger subcritical
intensity the positive kernel still has finite second moment, so dominated convergence applies to
slopes, including right slopes at zero. The weighted dyadic input bounds the loss convolution and
the fourth moment and gives a positive lower bound for G. The walk initial bounds give the
derivative of susceptibility, the comparison of 1-G with the triangle, and the reciprocal estimate
used in the logarithmic derivative bound.

We compare the error in S to a multiple of the square of one plus flow time by a right derivative
estimate. The direct bond lower bound then absorbs the error uniformly in the range for
intensities at least one half.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary519

open Set DiscreteConvolution

abbrev Site := Fin 6 → ℤ

noncomputable def w (x : Site) := ENNReal.ofReal (‖latticeEuclid x‖ ^ 2)
noncomputable def M (f : Site → ℝ≥0∞) := ∑' x, w x * f x
noncomputable def J (L : ℕ) (x : Site) := ENNReal.ofReal (interaction L x)
noncomputable def K (L : ℕ) (b : ℝ≥0) := J L ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b)

theorem conv_eq_tsum (f g : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) x = ∑' y, f y * g (-y + x) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber x :=
    { toFun := fun y => ⟨(y, -y + x), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, hab⟩ := ab
        have h : a + b = x := DiscreteConvolution.mem_addFiber.1 hab
        subst h
        simp }
  exact (e.tsum_eq fun ab => f ab.1.1 * g ab.1.2).symm

theorem conv_assoc (f g h : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    ((f ⋆ᵣ₊ g) ⋆ᵣ₊ h) x = (f ⋆ᵣ₊ (g ⋆ᵣ₊ h)) x := by
  simp only [conv_eq_tsum]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [Equiv.coe_addLeft, neg_add_cancel_left, neg_add_rev, add_assoc, mul_assoc]

theorem conv_sum (f g W : Site → ℝ≥0∞) :
    (∑' z, W z * (f ⋆ᵣ₊ g) z) = ∑' x, ∑' y, W (x+y) * (f x * g y) := by
  simp only [conv_eq_tsum, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [← (Equiv.addLeft x).tsum_eq]
  simp

theorem mass_conv (f g : Site → ℝ≥0∞) :
    (∑' z, (f ⋆ᵣ₊ g) z) = (∑' x, f x) * ∑' y, g y := by
  simpa only [one_mul, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right] using
    conv_sum f g (fun _ => 1)

theorem wsq (x : Site) : ‖latticeEuclid x‖ ^ 2 = ∑ i, (x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [latticeEuclid, Real.norm_eq_abs]

theorem w_add (x y : Site) : w (x+y) + w (-x+y) = (w x + w y) + (w x + w y) := by
  simp only [w, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [wsq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg]
  ring

theorem moment_conv (f g : Site → ℝ≥0∞) (hf : ∀ x, f (-x) = f x) :
    M (f ⋆ᵣ₊ g) = M f * (∑' y, g y) + (∑' x, f x) * M g := by
  have e : M (f ⋆ᵣ₊ g) = ∑' x, ∑' y, w (-x+y) * (f x * g y) := by
    rw [M, conv_sum, ← (Equiv.neg Site).tsum_eq]
    simp only [Equiv.neg_apply, hf]
  apply (ENNReal.mul_right_inj (a := 2) (by norm_num) (by norm_num)).mp
  rw [two_mul, two_mul]
  conv_lhs =>
    rhs
    rw [e]
  rw [M, conv_sum, ← tsum_add]
  have h (x y : Site) :
      w (x+y) * (f x * g y) + w (-x+y) * (f x * g y) =
      (w x * f x * g y + f x * (w y * g y)) +
      (w x * f x * g y + f x * (w y * g y)) := by
    rw [← add_mul, w_add]
    ring
  simp_rw [← tsum_add, h]
  simp only [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, M]

theorem tau2_even (L : ℕ) (b : ℝ≥0) (x : Site) :
    (twoPoint L b ⋆ᵣ₊ twoPoint L b) (-x) = (twoPoint L b ⋆ᵣ₊ twoPoint L b) x := by
  rw [conv_eq_tsum, conv_eq_tsum,
    ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.neg_apply, twoPoint_neg, neg_neg, show y + -x = -(-y+x) by abel]

theorem spatial_moment_series (L : ℕ) (b : ℝ≥0) :
    spatialSecondMoment L b =
      ∑' z : Site, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L b z := by
  classical
  rw [spatialSecondMoment]
  simp_rw [← wsq]
  have hreindex (ω : Bond → Bool) :
      (∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid (x : Site)‖ ^ 2)) =
        ∑' z : Site, {η : Bond → Bool | z ∈ cluster η 0}.indicator
          (fun _ => ENNReal.ofReal (‖latticeEuclid z‖ ^ 2)) ω := by
    rw [tsum_subtype (cluster ω 0) (fun z : Site => ENNReal.ofReal (‖latticeEuclid z‖ ^ 2))]
    rfl
  simp_rw [hreindex]
  rw [lintegral_tsum fun z => (measurable_const.indicator
    (measurableSet_mem_cluster z)).aemeasurable]
  simp_rw [lintegral_indicator_const (measurableSet_mem_cluster _), twoPoint]

theorem spatial_moment_real (L : ℕ) (b : ℝ≥0) :
    (spatialSecondMoment L b).toReal =
      ∑' z : Site, ‖latticeEuclid z‖ ^ 2 * (twoPoint L b z).toReal := by
  rw [spatial_moment_series, ENNReal.tsum_toReal_eq
    (fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (twoPoint_ne_top L b z))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem twoPoint_mono_intensity (L : ℕ) {b c : ℝ≥0} (h : b ≤ c) (z : Site) :
    twoPoint L b z ≤ twoPoint L c z := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem z)) ?_
  intro A B hAB
  by_cases hz : z ∈ A
  · simp [hz, hAB hz]
  · simp [Set.indicator_apply, hz]

theorem qpos {L : ℕ} (hL : 1 ≤ L) : 0 < entryQJ L := by
  rw [entryQJ_eq]
  have := entryJ_pos hL
  have : 0 < L := hL
  positivity

theorem Jmass {L : ℕ} (hL : 1 ≤ L) : ∑' x, J L x = 1 := by
  unfold J
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
    PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]

theorem Jmoment (L : ℕ) : M (J L) = ENNReal.ofReal (entryQJ L) := by
  rw [entryQJ, ENNReal.ofReal_tsum_of_nonneg (fun z =>
    mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Bridge.interaction_nonneg L z))]
  · exact tsum_congr fun z => by
      rw [w, wsq, J, ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  · exact summable_of_ne_finset_zero (s := Finset.Icc (fun _ : Fin 6 => -(L : ℤ))
      (fun _ => (L : ℤ))) fun z hz => by
        rw [Bridge.interaction_eq_zero_of_notMem L z hz, mul_zero]

noncomputable def s (L : ℕ) (x : ℝ) := (spatialSecondMoment L x.toNNReal).toReal

variable {L : ℕ} {b : ℝ≥0}

theorem M_tau (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    M (twoPoint L b) = ENNReal.ofReal (s L b) := by
  rw [s, Real.toNNReal_coe, ENNReal.ofReal_toReal (spatialSecondMoment_lt_top hb).ne]
  exact (spatial_moment_series L b).symm

theorem mass_tau (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' x, twoPoint L b x) = ENNReal.ofReal (chiReal L b) := by
  rw [tsum_twoPoint, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]

theorem M_tau2 (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    M (twoPoint L b ⋆ᵣ₊ twoPoint L b) = ENNReal.ofReal (2 * s L b * chiReal L b) := by
  have hs : 0 ≤ s L b := ENNReal.toReal_nonneg
  rw [moment_conv _ _ (twoPoint_neg L b), M_tau hb, mass_tau hb,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

theorem M_K (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    M (K L b) = ENNReal.ofReal (entryQJ L * chiReal L b ^ 2 + 2 * s L b * chiReal L b) := by
  have hs : 0 ≤ s L b := ENNReal.toReal_nonneg
  have hc : 0 ≤ chiReal L b := ENNReal.toReal_nonneg
  have hq := qpos hL
  rw [K, moment_conv _ _ (fun x => by simp only [J, Bridge.interaction_neg]), Jmoment,
    Jmass hL, one_mul, mass_conv, mass_tau hb, M_tau2 hb, ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul hq.le, ENNReal.ofReal_pow hc, sq]

noncomputable def upper (L : ℕ) (b : ℝ≥0) :=
  (twoPoint L b ⋆ᵣ₊ twoPoint L b) ⋆ᵣ₊ (fun z => twoPoint L b z * K L b z)

theorem M_upper (hb : (b : ℝ≥0∞) < criticalIntensity L) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : (J L ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) 0 ≤ ENNReal.ofReal A)
    (hb' : (∑' z, w z * twoPoint L b z * K L b z) ≤ ENNReal.ofReal B) :
    M (upper L b) ≤ ENNReal.ofReal
      (2 * s L b * chiReal L b * A + chiReal L b ^ 2 * B) := by
  have hs : 0 ≤ s L b := ENNReal.toReal_nonneg
  have hc : 0 ≤ chiReal L b := ENNReal.toReal_nonneg
  rw [upper, moment_conv _ _ (tau2_even L b), M_tau2 hb, mass_conv, mass_tau hb,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := A) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hc, sq]
  refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
  · rw [addRingConvolution_comm (twoPoint L b) (twoPoint L b ⋆ᵣ₊ twoPoint L b),
      ← conv_assoc, conv_eq_tsum] at ha
    simpa only [add_zero, twoPoint_neg, K, mul_comm] using ha
  · simpa only [M, mul_assoc] using hb'

theorem deriv_series {f : Site → ℝ → ℝ} {d : Site → ℝ → ℝ} {u : Site → ℝ}
    {x c : ℝ} (hx : 0 ≤ x) (hxc : x < c) (hu : Summable u)
    (hf : ∀ y ∈ Icc 0 c, Summable fun z => f z y)
    (hd : ∀ z y, y ∈ Icc 0 c → HasDerivWithinAt (f z) (d z y) (Ici 0) y)
    (hle : ∀ z y, y ∈ Icc 0 c → ‖d z y‖ ≤ u z) :
    HasDerivWithinAt (fun y => ∑' z, f z y) (∑' z, d z x) (Ici 0) x ∧
      Summable (fun z => d z x) := by
  have hx' : x ∈ Icc 0 c := ⟨hx, hxc.le⟩
  refine ⟨hasDerivWithinAt_iff_tendsto_slope.mpr ?_, hu.of_norm_bounded fun z => hle z x hx'⟩
  have he : ∀ᶠ y in 𝓝[Ici 0 \ {x}] x, y ∈ Icc 0 c ∧ y ≠ x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxc)]
      with y hy hyc using ⟨⟨hy.1, le_of_lt hyc⟩, hy.2⟩
  have H := tendsto_tsum_of_dominated_convergence
    (f := fun y z => slope (f z) x y) (g := fun z => d z x) hu
    (fun z => hasDerivWithinAt_iff_tendsto_slope.mp (hd z x hx')) (by
      filter_upwards [he] with y hy z
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))]
      exact (convex_Icc 0 c).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hd z t ht).mono Icc_subset_Ici_self) (hle z) hx' hy.1)
  apply H.congr'
  filter_upwards [he] with y hy
  simp only [slope_def_field, tsum_div_const, (hf y hy.1).tsum_sub (hf x hx')]

theorem Kmono {c : ℝ≥0} (hbc : b ≤ c) (L : ℕ) (z : Site) : K L b z ≤ K L c z := by
  simp only [K, conv_eq_tsum]
  exact tsum_le_tsum fun x => mul_le_mul_right (tsum_le_tsum fun y =>
    mul_le_mul' (twoPoint_mono_intensity L hbc _) (twoPoint_mono_intensity L hbc _)) _

noncomputable def D (L : ℕ) (x : ℝ) (z : Site) :=
  derivWithin (fun t : ℝ => (twoPoint L t.toNNReal z).toReal) (Ici 0) x

theorem real_M {f : Site → ℝ≥0∞} (hf : M f ≠ ⊤) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * (f z).toReal) ∧
    (∑' z, ‖latticeEuclid z‖ ^ 2 * (f z).toReal) = (M f).toReal := by
  have hs := ENNReal.summable_toReal (f := fun z => w z * f z) hf
  have ht (z : Site) : w z * f z ≠ ⊤ :=
    ne_top_of_le_ne_top hf (le_tsum (fun z => w z * f z) z)
  rw [M, ENNReal.tsum_toReal_eq ht]
  simp only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hs ⊢
  exact ⟨hs, trivial⟩

theorem D_nonneg (L : ℕ) (x : ℝ) (z : Site) : 0 ≤ D L x z := by
  apply MonotoneOn.derivWithin_nonneg
  exact fun a _ b _ h => ENNReal.toReal_mono (twoPoint_ne_top L b.toNNReal z)
    (twoPoint_mono_intensity L (Real.toNNReal_le_toNNReal h) z)

structure Loss (L : ℕ) (b : ℝ≥0) : Prop where
  diff : ∀ z, DifferentiableWithinAt ℝ (fun t : ℝ => (twoPoint L t.toNNReal z).toReal) (Ici 0) b
  fin : ∀ z, K L b z < ⊤
  leK : ∀ z, 0 ≤ (K L b z).toReal - D L b z
  leU : ∀ z, (K L b z).toReal - D L b z ≤ (upper L b z).toReal

theorem s_deriv (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hl : ∀ a : ℝ≥0, (a : ℝ≥0∞) < criticalIntensity L → Loss L a) :
    HasDerivWithinAt (s L) (∑' z, ‖latticeEuclid z‖ ^ 2 * D L b z) (Ici 0) b ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * D L b z) := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbc' : (b : ℝ) < c := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hbc)
  have hu := (real_M (f := K L c) (by rw [M_K hL hc]; exact ENNReal.ofReal_ne_top)).1
  have hsub (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c) :
      (x.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hx.2)).trans_lt hc
  rw [show s L = fun t : ℝ => ∑' z, ‖latticeEuclid z‖ ^ 2 * (twoPoint L t.toNNReal z).toReal
    from funext fun t => spatial_moment_real L _]
  refine deriv_series (d := fun z x => ‖latticeEuclid z‖ ^ 2 * D L x z)
    (f := fun z t => ‖latticeEuclid z‖ ^ 2 * (twoPoint L t.toNNReal z).toReal)
    b.coe_nonneg hbc' hu ?_ ?_ ?_
  · exact fun x hx => (real_M (f := twoPoint L x.toNNReal)
      (by rw [M_tau (hsub x hx)]; exact ENNReal.ofReal_ne_top)).1
  · intro z x hx
    have hd := (hl _ (hsub x hx)).diff z
    rw [Real.coe_toNNReal _ hx.1] at hd
    exact hd.hasDerivWithinAt.const_mul _
  · intro z x hx
    have h := (hl _ (hsub x hx)).leK z
    rw [Real.coe_toNNReal _ hx.1] at h
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (D_nonneg L x z))]
    exact mul_le_mul_of_nonneg_left ((sub_nonneg.mp h).trans
      (ENNReal.toReal_mono ((hl c hc).fin z).ne
        (Kmono (Real.toNNReal_le_iff_le_coe.mpr hx.2) L z))) (sq_nonneg _)

theorem s_estimate (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hl : ∀ a : ℝ≥0, (a : ℝ≥0∞) < criticalIntensity L → Loss L a)
    {R : ℝ} (hR : 0 ≤ R) (hU : M (upper L b) ≤ ENNReal.ofReal R) :
    ∃ d, HasDerivWithinAt (s L) d (Ici 0) b ∧
      |entryQJ L * chiReal L b ^ 2 + 2 * s L b * chiReal L b - d| ≤ R := by
  obtain ⟨hd, hds⟩ := s_deriv hL hb hl
  obtain ⟨hk, he⟩ := real_M (f := K L b) (by rw [M_K hL hb]; exact ENNReal.ofReal_ne_top)
  obtain ⟨hu, hu'⟩ := real_M (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU)
  have := qpos hL
  have hs : 0 ≤ s L b := ENNReal.toReal_nonneg
  have hc : 0 ≤ chiReal L b := ENNReal.toReal_nonneg
  rw [M_K hL hb, ENNReal.toReal_ofReal (by positivity)] at he
  refine ⟨_, hd, ?_⟩
  rw [← he, ← hk.tsum_sub hds, abs_of_nonneg]
  · refine ((hk.sub hds).tsum_le_tsum (fun z => ?_) hu).trans
      (hu'.le.trans (ENNReal.toReal_le_of_le_ofReal hR hU))
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((hl _ hb).leU z) (sq_nonneg _)
  · exact tsum_nonneg fun z => by
      rw [← mul_sub]
      exact mul_nonneg (sq_nonneg _) ((hl _ hb).leK z)

theorem s_bound (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {C : ℝ} (hm : Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z))
    (hm' : twoPointMoment L b 4 ≤ C * (entryQJ L * chiReal L b) ^ 2) :
    s L b ≤ (1+C) * entryQJ L * chiReal L b ^ 2 := by
  let a := entryQJ L * chiReal L b
  have hc : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have ha : 0 < a := mul_pos (qpos hL) hc
  have h2 := (real_M (f := twoPoint L b)
    (by rw [M_tau hb]; exact ENNReal.ofReal_ne_top)).1
  have h2' : Summable fun z => ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L b z := by
    simpa only [normalizedTwoPoint, ← mul_div_assoc] using h2.div_const (chiReal L b)
  have h : a * (s L b / chiReal L b) ≤ a ^ 2 + twoPointMoment L b 4 := by
    have hh := (h2'.mul_left a).tsum_le_tsum (fun z => ?_)
      (((summable_normalizedTwoPoint hb).mul_left (a^2)).add hm)
    · rw [Summable.tsum_add ((summable_normalizedTwoPoint hb).mul_left (a^2)) hm,
        tsum_mul_left, tsum_mul_left, tsum_normalizedTwoPoint hb, mul_one] at hh
      simp only [normalizedTwoPoint, ← mul_div_assoc, tsum_div_const,
        ← spatial_moment_real] at hh
      simpa only [s, Real.toNNReal_coe, twoPointMoment, normalizedTwoPoint,
        ← mul_div_assoc, tsum_div_const] using hh
    · rw [← mul_assoc, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (normalizedTwoPoint_nonneg L b z)
      nlinarith only [sq_nonneg (a - ‖latticeEuclid z‖ ^ 2), sq_nonneg a,
        sq_nonneg (‖latticeEuclid z‖ ^ 2)]
  have h' : s L b / chiReal L b ≤ (1+C)*a := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ ≤ a^2 + C*a^2 := h.trans (add_le_add le_rfl hm')
      _ = _ := by ring
  exact (div_le_iff₀ hc).mp h' |>.trans_eq (by unfold a; ring)

theorem scalar_bound {d s χ G j q t C c : ℝ}
    (hχ : 0 < χ) (hc : 0 < c) (hC : 0 < C) (hj : 0 < j) (hq : 0 < q) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hs' : s ≤ (1+C)*q*χ^2) (hG : c ≤ G)
    (hg : 0 ≤ 1-G) (hg' : 1-G ≤ C*j*(1+t))
    (hd : |q * χ ^ 2 + 2*s*χ - d| ≤ 2*s*χ*(C*j*(1+t)) + χ^2*(C*j*q*χ)) :
    |(d - 2*s*G*χ) / χ^2 - q| ≤
      ((4*(1+C)*C+C)/c) * j * q * (1+t) * (G*χ) := by
  have hg0 := hc.trans_le hG
  have H : |d - 2*s*G*χ - q*χ^2| ≤ (4*(1+C)*C+C)*j*q*(1+t)*χ^3 := by
    rw [show d - 2*s*G*χ - q*χ^2 =
        2*s*χ*(1-G) - (q*χ^2+2*s*χ-d) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ 2*s*χ*(1-G) by positivity)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hg' (by positivity)) hd).trans ?_
    calc
      _ = 4*s*χ*(C*j*(1+t)) + C*j*q*χ^3 := by ring
      _ ≤ 4*((1+C)*q*χ^2)*χ*(C*j*(1+t)) + C*j*q*χ^3*(1+t) := by
        refine add_le_add (by gcongr) ?_
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  rw [div_sub' (by positivity), mul_comm (χ^2) q, abs_div, abs_of_pos (by positivity : 0 < χ^2)]
  refine (div_le_iff₀ (by positivity)).mpr (H.trans ?_)
  calc
    _ = ((4*(1+C)*C+C)/c)*j*q*(1+t)*(c*χ)*χ^2 := by field_simp
    _ ≤ _ := by gcongr

structure Point (L : ℕ) (x c E : ℝ) : Prop where
  sub : ENNReal.ofReal x < criticalIntensity L
  g : c ≤ flowG L x
  time : HasDerivWithinAt (flowTime L) (flowG L x * chiReal L x) (Ici 0) x
  diff : DifferentiableWithinAt ℝ (flowS L) (Ici 0) x
  bound : |derivWithin (flowS L) (Ici 0) x - entryQJ L| ≤
    E * entryJ L * entryQJ L * (1 + flowTime L x) * (flowG L x * chiReal L x)

theorem S_eq (L : ℕ) : flowS L = fun x => s L x / chiReal L x ^ 2 := by
  ext x
  rw [flowS, xiSqReal, div_div, sq]
  rfl

theorem point {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hl : ∀ a : ℝ≥0, (a : ℝ≥0∞) < criticalIntensity L → Loss L a)
    (hG : c ≤ flowG L b) (hd : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b)
    (hg : 0 ≤ 1 - flowG L b)
    (hgt : 1 - flowG L b ≤ ((J L ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) 0).toReal)
    (hm : Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z))
    (hm' : twoPointMoment L b 4 ≤ C * (entryQJ L * chiReal L b) ^ 2)
    (ha : (J L ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) 0 ≤
      ENNReal.ofReal (C * entryJ L * (1 + flowTime L b)))
    (hw : (∑' z, w z * twoPoint L b z * K L b z) ≤
      ENNReal.ofReal (C * entryJ L * entryQJ L * chiReal L b)) :
    Point L b c ((4*(1+C)*C+C)/c) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have ht := flowTime_nonneg hb'
  have hj := entryJ_pos hL
  have hq := qpos hL
  have hs : 0 ≤ s L b := ENNReal.toReal_nonneg
  have hgu := hgt.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ha)
  have hU := M_upper hb (by positivity) (by positivity) ha hw
  obtain ⟨d, hsd, hde⟩ := s_estimate hL hb hl (by positivity) hU
  have hS : HasDerivWithinAt (flowS L)
      ((d - 2*s L b*flowG L b*chiReal L b) / chiReal L b ^ 2) (Ici 0) b := by
    rw [S_eq]
    convert hsd.div (hd.hasDerivWithinAt.pow 2) (pow_ne_zero 2 hχ.ne') using 1
    simp only [flowG, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  refine ⟨hb', hG, ?_, hS.differentiableWithinAt, ?_⟩
  · rw [← derivWithin_flowTime b.coe_nonneg hb']
    exact (hd.log hχ.ne').hasDerivWithinAt
  · rw [hS.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)]
    exact scalar_bound hχ hc hC hj hq ht hs (s_bound hL hb hm hm') hG hg hgu hde

theorem S_zero (L : ℕ) : flowS L 0 = 0 := by
  have hm : (∑' z, twoPoint L 0 z) = 1 := by
    rw [tsum_twoPoint, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  have h0 : twoPoint L 0 0 = 1 := by
    simp [twoPoint, show {ω : Bond → Bool | (0 : Site) ∈ cluster ω 0} = univ from
      Set.eq_univ_of_forall fun _ => Relation.ReflTransGen.refl]
  have hs : spatialSecondMoment L 0 = 0 := by
    rw [spatial_moment_series]
    apply tsum_eq_zero_iff.mpr
    intro z
    by_cases hz : z = 0
    · simp [hz, wsq]
    have h := sum_le_tsum (f := twoPoint L 0) ({0,z} : Finset Site)
    rw [Finset.sum_pair (Ne.symm hz), hm, h0] at h
    have h' := (ENNReal.add_le_add_iff_left (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp
      (show 1 + twoPoint L 0 z ≤ 1 + 0 by simpa using h)
    rw [nonpos_iff_eq_zero.mp h', mul_zero]
  simp [flowS, xiSqReal, hs]

theorem integrated {x c E : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) (hE : 0 < E)
    (h : ∀ y ∈ Icc 0 x, Point L y c E) :
    |flowS L x - entryQJ L * x| ≤ E * entryJ L * entryQJ L * (1 + flowTime L x) ^ 2 := by
  let f := fun y => flowS L y - entryQJ L * y
  let B := fun y => E * entryJ L * entryQJ L * (1 + flowTime L y) ^ 2
  have hj := entryJ_pos hL
  have hq := qpos hL
  have hf (y) (hy : y ∈ Icc 0 x) : HasDerivWithinAt f
      (derivWithin (flowS L) (Ici 0) y - entryQJ L) (Ici 0) y := by
    simpa only [mul_one] using! (h y hy).diff.hasDerivWithinAt.sub
      ((hasDerivWithinAt_id y (Ici 0)).const_mul (entryQJ L))
  have hB (y) (hy : y ∈ Icc 0 x) : HasDerivWithinAt B
      (2 * (E * entryJ L * entryQJ L * (1 + flowTime L y) * (flowG L y * chiReal L y)))
        (Ici 0) y := by
    convert (((h y hy).time.const_add 1).pow 2).const_mul
      (E * entryJ L * entryQJ L) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [← Real.norm_eq_abs]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (B := B)
    (f' := fun y => derivWithin (flowS L) (Ici 0) y - entryQJ L)
    (B' := fun y => 2 * (E * entryJ L * entryQJ L * (1 + flowTime L y) *
      (flowG L y * chiReal L y)))
    (fun y hy => ((hf y hy).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun y hy => (hf y (Ico_subset_Icc_self hy)).mono (Ici_subset_Ici.mpr hy.1)) ?_
    (fun y hy => ((hB y hy).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun y hy => (hB y (Ico_subset_Icc_self hy)).mono (Ici_subset_Ici.mpr hy.1)) ?_ (right_mem_Icc.mpr hx)
  · simp only [f, S_zero, mul_zero, sub_zero, norm_zero, B]
    positivity
  · intro y hy
    rw [Real.norm_eq_abs]
    have H := (h y (Ico_subset_Icc_self hy)).bound
    exact H.trans (le_mul_of_one_le_left ((abs_nonneg _).trans H) (by norm_num))

-- A single open bond gives a uniform lower bound even when the integrated
-- error is too large to discard directly.
theorem direct (hL : 1 ≤ L) (hb : 1/2 ≤ (b : ℝ)) (z : Site) :
    interaction L z ≤ 4 * (twoPoint L b z).toReal := by
  by_cases hz : z = 0
  · simp only [hz, interaction_eq_ite, ne_eq, not_true_eq_false, false_and, ite_false]
    positivity
  let e : Bond := ⟨s(0,z), Sym2.mk_isDiag_iff.not.mpr (Ne.symm hz)⟩
  have hp : 1 - Real.exp (-((b : ℝ) * interaction L z)) ≤ (twoPoint L b z).toReal := by
    have h : percolationMeasure L b {ω | ω e = true} ≤ twoPoint L b z :=
      measure_mono fun ω hω => Relation.ReflTransGen.single ⟨Ne.symm hz, hω⟩
    have ht := ENNReal.toReal_mono (twoPoint_ne_top L b z) h
    have hmeas : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
    have he : {ω : Bond → Bool | ω e = true} = (fun ω => ω e) ⁻¹' {true} := rfl
    rw [he, ← Measure.map_apply (measurable_pi_apply e) hmeas, percolationMeasure,
      Measure.infinitePi_map_eval, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        hmeas rfl (by simp), ENNReal.coe_toReal, unitInterval.coe_toNNReal] at ht
    change 1 - Real.exp (-((b : ℝ) * interaction L (z-0))) ≤ _ at ht
    rwa [sub_zero] at ht
  have hj := Bridge.interaction_nonneg L z
  have hj' : interaction L z ≤ 1 := by
    have h := le_tsum (J L) z
    rw [Jmass hL, J, ENNReal.ofReal_le_one] at h
    exact h
  have he : interaction L z / 2 + 1 ≤ Real.exp ((b : ℝ) * interaction L z) :=
    le_trans (by nlinarith) (Real.add_one_le_exp _)
  rw [Real.exp_neg] at hp
  have hu := one_div_le_one_div_of_le (by positivity) he
  rw [one_div, one_div] at hu
  have hv : (interaction L z / 2 + 1)⁻¹ ≤ 1 - interaction L z / 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith

theorem s_lower (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (h : 1/2 ≤ (b : ℝ)) : entryQJ L ≤ 4 * s L b := by
  have hs : 0 ≤ s L b := ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * s L b)).mp
  rw [← Jmoment, ENNReal.ofReal_mul (by norm_num), ← M_tau hb, M, M, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  rw [mul_left_comm]
  apply mul_le_mul_right
  have hh := ENNReal.ofReal_le_ofReal (direct hL h z)
  rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (twoPoint_ne_top L b z)] at hh

theorem walk_cap (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (h : b ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal)
    (hl : 1/2 ≤ (b : ℝ)) (hi : 1 - (b : ℝ) ≤ (chiReal L b)⁻¹) :
    entryJ L * (1 + flowTime L b)^2 * chiReal L b ^ 2 ≤ 1 := by
  have hsub : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hj := entryJ_pos hL
  have hc := chiReal_pos hsub
  have hc' := one_le_chiReal hsub
  have ht := flowTime_nonneg hsub
  have ht' : 1 + flowTime L b ≤ chiReal L b := by
    unfold flowTime
    linarith [Real.log_le_sub_one_of_pos hc]
  have hroot : entryJ L ^ (1/100 : ℝ) ≤ (chiReal L b)⁻¹ := by
    have h' := NNReal.coe_le_coe.mpr h
    rw [Real.coe_toNNReal'] at h'
    rcases le_max_iff.mp h' with h'|h' <;> linarith
  have hj' : entryJ L ≤ (chiReal L b ^ 100)⁻¹ := by
    have hh := pow_le_pow_left₀ (by positivity) hroot 100
    rw [← Real.rpow_mul_natCast hj.le, inv_pow] at hh
    norm_num at hh
    exact hh
  calc
    _ ≤ entryJ L * chiReal L b ^ 2 * chiReal L b ^ 2 := by gcongr
    _ = entryJ L * chiReal L b ^ 4 := by ring
    _ ≤ (chiReal L b ^ 100)⁻¹ * chiReal L b ^ 100 := by
      exact mul_le_mul hj' (pow_le_pow_right₀ hc' (by norm_num)) (by positivity) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem S_lower (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (h : b ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal)
    (hl : 1/2 ≤ (b : ℝ)) (hi : 1 - (b : ℝ) ≤ (chiReal L b)⁻¹)
    {E : ℝ} (hE : 0 < E) (he : |flowS L b - entryQJ L * b| ≤
      E * entryJ L * entryQJ L * (1 + flowTime L b) ^ 2) :
    entryQJ L ≤ (2 + 8*E) * flowS L b := by
  have hc : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hj := entryJ_pos hL
  have hq := qpos hL
  have hs : 0 ≤ s L b := ENNReal.toReal_nonneg
  have ht := walk_cap hL hb h hl hi
  have hu : E * entryJ L * entryQJ L * (1 + flowTime L b) ^ 2 ≤ 4*E*flowS L b := by
    rw [S_eq, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ = E * entryQJ L * (entryJ L * (1 + flowTime L b)^2 * chiReal L b ^ 2) := by ring
      _ ≤ E * (4 * s L b) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
        (s_lower hL hb hl) hE.le) ht (by positivity) (by positivity)
      _ = _ := by ring
  linarith [(abs_le.mp (he.trans hu)).1, mul_le_mul_of_nonneg_left hl hq.le]

theorem time_bound {c E : ℝ} (hc : 0 < c) (hp : Point L b c E) :
    |timeDeriv L (flowS L) b - entryQJ L / (flowG L b * chiReal L b)| ≤
      E * entryJ L * entryQJ L * (1 + flowTime L b) := by
  have ht := mul_pos (hc.trans_le hp.g) (chiReal_pos hp.sub)
  rw [timeDeriv, hp.time.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg), ← sub_div,
    abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact hp.bound

theorem u_bound {c E : ℝ} (hL : 1 ≤ L) (hc : 0 < c) (hE : 0 < E)
    (hp : Point L b c E) (hS : 0 < flowS L b) (hq' : entryQJ L ≤ (2+8*E)*flowS L b) :
    |uRate L b| ≤ ((E + c⁻¹)*(2+8*E)) * ((chiReal L b)⁻¹ + entryJ L * (1 + flowTime L b)) := by
  have hq := qpos hL
  have hj := entryJ_pos hL
  have ht := flowTime_nonneg hp.sub
  have hχ := chiReal_pos hp.sub
  have hG := hc.trans_le hp.g
  have hu : uRate L b = timeDeriv L (flowS L) b / flowS L b := by
    rw [uRate, timeDeriv, timeDeriv, (hp.diff.hasDerivWithinAt.log hS.ne').derivWithin
      (uniqueDiffOn_Ici 0 _ b.coe_nonneg), div_right_comm]
  rw [hu, abs_div, abs_of_pos hS, div_le_iff₀ hS]
  calc
    _ ≤ |timeDeriv L (flowS L) b - entryQJ L / (flowG L b * chiReal L b)| +
        |entryQJ L / (flowG L b * chiReal L b)| := by
      simpa only [sub_add_cancel] using abs_add_le
        (timeDeriv L (flowS L) b - entryQJ L / (flowG L b * chiReal L b))
        (entryQJ L / (flowG L b * chiReal L b))
    _ ≤ E * entryJ L * entryQJ L * (1 + flowTime L b) + entryQJ L / (c * chiReal L b) := by
      rw [abs_of_pos (by positivity : 0 < entryQJ L / (flowG L b * chiReal L b))]
      exact add_le_add (time_bound hc hp) (by gcongr; exact hp.g)
    _ = entryQJ L * (c⁻¹ * (chiReal L b)⁻¹ + E * (entryJ L * (1 + flowTime L b))) := by
      rw [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ ((2+8*E)*flowS L b) * ((E+c⁻¹) * (chiReal L b)⁻¹ +
        (E+c⁻¹) * (entryJ L * (1 + flowTime L b))) := by
      have hi : 0 < c⁻¹ := by positivity
      gcongr <;> linarith
    _ = _ := by ring

end Auxiliary519

open Auxiliary519

/-- The cutoff at one half is for the logarithmic derivative u. -/
theorem entry_initial_spatial_scale_of_inputs
    (h_entry_walk_weighted_dyadic_bound :
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let χ := chiReal L β
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K1 := J ⋆ᵣ₊ τ
          let K2 := J ⋆ᵣ₊ τ2
          let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
          (β : ℝ≥0∞) < criticalIntensity L ∧
          c ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2 ∧
          (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * K2 z) ≤
            ENNReal.ofReal (C * entryJ L * entryQJ L * χ) ∧
          (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C * entryJ L) ∧
          (⨆ z, K3 z) ≤ ENNReal.ofReal (C * entryJ L * (1 + Real.log χ)) ∧
          (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
            ENNReal.ofReal (C * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
          (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C * entryJ L ^ 2 * χ) ∧
          (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C * entryJ L ^ 2 * χ ^ 2)) ∧
      (∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
        ∃ C' : ℝ, 0 < C' ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let χ := chiReal L β
          let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
          let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
            | 0 => atom
            | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
          (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
            (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
              (if a = 0 then atom z else 0) +
                ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
            ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
              let Y := (2 : ℝ) ^ n
              (∑' z, pieces n z) ≤ ENNReal.ofReal (C' * Y ^ r) ∧
              (⨆ z, pieces n z) ≤ ENNReal.ofReal (C' * entryJ L * Y ^ r / Y ^ 3) ∧
              ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
                (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
                  ENNReal.ofReal (C' * Y ^ r * (entryQJ L * Y) ^ m')) ∧
          (3 < r + s + m →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
              (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
                ENNReal.ofReal (C' * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3)))))
    (h_entry_first_merger_loss : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let K2 := J ⋆ᵣ₊ τ2
      let upper := τ2 ⋆ᵣ₊ (fun z => τ z * K2 z)
      ∀ z, let f := fun b : ℝ => (twoPoint L b.toNNReal z).toReal
        let loss := (K2 z).toReal - derivWithin f (Set.Ici 0) β
        DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧ K2 z < ⊤ ∧ upper z < ⊤ ∧
          0 ≤ loss ∧ loss ≤ (upper z).toReal)
    (h_entry_walk_initial_bounds :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let χ := chiReal L β
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
          let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
          (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
          DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
          1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
          C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
          0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
          (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
          (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let t := flowTime L β
        let χ := chiReal L β
        let q := entryQJ L
        (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < flowG L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowS L) (Set.Ici 0) β ∧
        |timeDeriv L (flowS L) β - q / (flowG L β * χ)| ≤ C * entryJ L * q * (1 + t) ∧
        |flowS L β - q * β| ≤ C * entryJ L * q * (1 + t) ^ 2 ∧
        (1 / 2 ≤ (β : ℝ) →
          0 < flowS L β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          |uRate L β| ≤ C * (χ⁻¹ + entryJ L * (1 + t))) := by
  obtain ⟨c, C, hc, hC, hw, _⟩ := h_entry_walk_weighted_dyadic_bound
  obtain ⟨_, _, hi⟩ := h_entry_walk_initial_bounds
  let E := (4*(1+C)*C+C)/c
  have hE : 0 < E := by unfold E; positivity
  let U := (E + c⁻¹)*(2+8*E)
  refine ⟨max E U, lt_of_lt_of_le hE (le_max_left _ _), ?_⟩
  intro L hL βe β hβ
  have hl (a : ℝ≥0) (ha : (a : ℝ≥0∞) < criticalIntensity L) : Loss L a := by
    have h := h_entry_first_merger_loss L a ha
    exact ⟨fun z => (h z).1, fun z => (h z).2.1, fun z => (h z).2.2.2.1,
      fun z => (h z).2.2.2.2⟩
  have p (a : ℝ≥0) (ha : a ≤ βe) : Point L a c E := by
    obtain ⟨hs, hg, hm, hm', _, hwt, _, ht, _⟩ := hw L hL a ha
    obtain ⟨_, _, hd, _, _, _, _, hg', _, hgt, _⟩ := hi L hL a ha
    exact point hc hC hL hs hl hg hd hg' hgt hm hm' ((le_iSup _ 0).trans ht) hwt
  have hp := p β hβ
  have hs : (β : ℝ≥0∞) < criticalIntensity L := by simpa using hp.sub
  have hg := hc.trans_le hp.g
  have hq := qpos hL
  have hj := entryJ_pos hL
  have ht := flowTime_nonneg hp.sub
  have he := integrated (c := c) β.coe_nonneg hL hE (by
    intro y hy
    have h := p y.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hy.2).trans hβ)
    rwa [Real.coe_toNNReal _ hy.1] at h)
  refine ⟨hs, hg, hp.time.differentiableWithinAt, hp.diff, (time_bound hc hp).trans ?_,
    he.trans ?_, ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_left _ _
  · intro hhalf
    have hS := flowS_pos hL (by linarith : 0 < (β : ℝ)) hp.sub
    have hrec := (hi L hL β hβ).2.2.2.1
    have hlow := S_lower hL hs hβ hhalf hrec hE he
    have hχ := chiReal_pos hp.sub
    exact ⟨hS, hp.diff.log hS.ne', (u_bound hL hc hE hp hS hlow).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end Z6
