module

public import Mathlib

/-!
# Auxiliary analysis for the stopped Fourier envelope

A Gronwall-type lower bound with an integrable (not continuous) damping coefficient, proved
through absolute continuity and the Lebesgue differentiation theorem.
-/

public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace Z6
namespace Auxiliary616

/-- A function with an everywhere derivative bounded below by an integrable function is
absolutely continuous. -/
theorem ac_of_hasDerivAt_ge {a b : ℝ} (hab : a ≤ b) {f f' g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hg : IntervalIntegrable g volume a b) (hge : ∀ x ∈ Icc a b, g x ≤ f' x) :
    AbsolutelyContinuousOnInterval f a b := by
  have hcont : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hgI : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable g volume x y := fun x hx y hy =>
    hg.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]))
  have hmono : MonotoneOn (fun x => f x - ∫ v in a..x, g v) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    have hxy' : ∫ v in x..y, g v ≤ f y - f x := by
      refine integral_le_sub_of_hasDeriv_right_of_le hxy
        (hcont.mono (Icc_subset_Icc hx.1 hy.2))
        (fun z hz => (hf z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩).hasDerivWithinAt)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).1 (hgI x hx y hy))
        (fun z hz => hge z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩)
    have h2 := integral_interval_sub_left (hgI a ⟨le_rfl, hab⟩ y hy) (hgI a ⟨le_rfl, hab⟩ x hx)
    simp only
    linarith
  have hFint := hmono.intervalIntegrable_deriv
  have hae : ∀ᵐ x, x ∈ uIcc a b → deriv (fun x => f x - ∫ v in a..x, g v) x = f' x - g x := by
    filter_upwards [hg.ae_hasDerivAt_integral] with x hx hxm
    have hxI : x ∈ Icc a b := by rwa [uIcc_of_le hab] at hxm
    exact ((hf x hxI).sub (hx hxm a (by simp [hab]))).deriv
  have hf'int : IntervalIntegrable f' volume a b := by
    refine (hFint.add hg).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with x hx hxm
    have := hx (uIoc_subset_uIcc hxm)
    show deriv _ x + g x = f' x
    linarith
  have hrep : ∀ x ∈ Icc a b, f x = f a + ∫ v in a..x, f' v := by
    intro x hx
    have h := integral_eq_sub_of_hasDerivAt (a := a) (b := x) (f := f) (f' := f')
      (fun y hy => hf y (by
        rw [uIcc_of_le hx.1] at hy
        exact ⟨hy.1, hy.2.trans hx.2⟩))
      (hf'int.mono_set (uIcc_subset_uIcc (by simp [hab])
        (by rwa [uIcc_of_le hab])))
    linarith
  have hac := (hf'int.absolutelyContinuousOnInterval_intervalIntegral (c := a)
    (by simp [hab])).add
    ((LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval
      (a := a) (b := b))
  refine hac.congr ?_
  intro x hx
  rw [uIcc_of_le hab] at hx
  show (∫ v in a..x, f' v) + f a = f x
  linarith [hrep x hx]

/-- The exponential of an absolutely continuous function is absolutely continuous. -/
theorem ac_exp {s : ℝ → ℝ} {a b : ℝ} (hs : AbsolutelyContinuousOnInterval s a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (s x)) a b := by
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn (s := Icc (-B) B)
    |>.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (g := s)
    (fun x hx => abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (hB x hx))) hs

/-- Gronwall-type lower bound with integrable damping `p`:
if `z' ≥ (q - p) z - q` with `t' = q ≥ 0` and `p ≥ 0` integrable, then
`exp(t b - t a - ∫ p) * (z a - exp(∫ p)) ≤ z b`. -/
theorem gronwall_lower {a b : ℝ} (hab : a ≤ b) {z z' t q p : ℝ → ℝ}
    (hz : ∀ x ∈ Icc a b, HasDerivAt z (z' x) x)
    (ht : ∀ x ∈ Icc a b, HasDerivAt t (q x) x)
    (hq : ∀ x ∈ Icc a b, 0 ≤ q x)
    (hp : ∀ x ∈ Icc a b, 0 ≤ p x) (hpi : IntervalIntegrable p volume a b)
    (hode : ∀ x ∈ Icc a b, q x * z x - p x * z x - q x ≤ z' x) :
    Real.exp (t b - t a - ∫ v in a..b, p v) * (z a - Real.exp (∫ v in a..b, p v)) ≤ z b := by
  have hzc : ContinuousOn z (Icc a b) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have htc : ContinuousOn t (Icc a b) := fun x hx => (ht x hx).continuousAt.continuousWithinAt
  have hqi : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (integrableOn_deriv_of_nonneg htc (fun x hx => ht x (Ioo_subset_Icc_self hx))
        (fun x hx => hq x (Ioo_subset_Icc_self hx)))
  have hqz : IntervalIntegrable (fun x => q x * z x) volume a b :=
    hqi.mul_continuousOn (by rwa [uIcc_of_le hab])
  have hpz : IntervalIntegrable (fun x => p x * z x) volume a b :=
    hpi.mul_continuousOn (by rwa [uIcc_of_le hab])
  have hacz : AbsolutelyContinuousOnInterval z a b :=
    ac_of_hasDerivAt_ge hab hz ((hqz.sub hpz).sub hqi) hode
  have hact : AbsolutelyContinuousOnInterval t a b :=
    ac_of_hasDerivAt_ge hab ht (g := fun _ => 0) intervalIntegrable_const hq
  set A := ∫ v in a..b, p v with hA
  set P : ℝ → ℝ := fun x => ∫ v in a..x, p v with hP
  have hacP : AbsolutelyContinuousOnInterval P a b :=
    hpi.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp [hab])
  have hactau : AbsolutelyContinuousOnInterval (fun x => -(t x - t a)) a b :=
    (hact.sub (LipschitzWith.const (t a)).lipschitzOnWith.absolutelyContinuousOnInterval).neg
  have hacs : AbsolutelyContinuousOnInterval (fun x => -(t x - t a) + P x) a b :=
    hactau.add hacP
  set K : ℝ → ℝ := fun x => z x * Real.exp (-(t x - t a) + P x)
    - Real.exp A * Real.exp (-(t x - t a)) with hK
  have hacK : AbsolutelyContinuousOnInterval K a b :=
    (hacz.mul (ac_exp hacs)).sub (((ac_exp hactau).const_mul (Real.exp A)))
  have hPmono : ∀ x ∈ Icc a b, P x ≤ A := by
    intro x hx
    have h1 : IntervalIntegrable p volume a x := hpi.mono_set
      (uIcc_subset_uIcc (by simp [hab]) (by rw [uIcc_of_le hab]; exact hx))
    have h2 : IntervalIntegrable p volume x b := hpi.mono_set
      (uIcc_subset_uIcc (by rw [uIcc_of_le hab]; exact hx) (by simp [hab]))
    have h3 := integral_add_adjacent_intervals h1 h2
    have h4 : 0 ≤ ∫ v in x..b, p v :=
      integral_nonneg hx.2 (fun u hu => hp u ⟨hx.1.trans hu.1, hu.2⟩)
    simp only [hP, hA]
    linarith
  have hnn : ∀ᵐ x, x ∈ uIcc a b → 0 ≤ deriv K x := by
    filter_upwards [hpi.ae_hasDerivAt_integral] with x hx hxm
    have hxI : x ∈ Icc a b := by rwa [uIcc_of_le hab] at hxm
    have hPd : HasDerivAt P (p x) x := hx hxm a (by simp [hab])
    have hτ : HasDerivAt (fun x => -(t x - t a)) (-(q x)) x :=
      ((ht x hxI).sub_const (t a)).neg
    have hs' : HasDerivAt (fun x => -(t x - t a) + P x) (-(q x) + p x) x := hτ.add hPd
    have hd : HasDerivAt K (z' x * Real.exp (-(t x - t a) + P x) +
        z x * (Real.exp (-(t x - t a) + P x) * (-(q x) + p x)) -
        Real.exp A * (Real.exp (-(t x - t a)) * (-(q x)))) x :=
      ((hz x hxI).mul hs'.exp).sub (hτ.exp.const_mul (Real.exp A))
    rw [hd.deriv]
    have he : Real.exp (-(t x - t a) + P x) = Real.exp (-(t x - t a)) * Real.exp (P x) :=
      Real.exp_add _ _
    have hexp : Real.exp (P x) ≤ Real.exp A := Real.exp_le_exp.2 (hPmono x hxI)
    have h1 := hode x hxI
    have hpos : 0 < Real.exp (-(t x - t a) + P x) := Real.exp_pos _
    have hpos2 : 0 < Real.exp (-(t x - t a)) := Real.exp_pos _
    have hq0 := hq x hxI
    have key : 0 ≤ Real.exp (-(t x - t a) + P x) * (z' x - (q x * z x - p x * z x - q x)) := by
      exact mul_nonneg hpos.le (by linarith)
    have key2 : 0 ≤ Real.exp (-(t x - t a)) * q x * (Real.exp A - Real.exp (P x)) :=
      mul_nonneg (mul_nonneg hpos2.le hq0) (by linarith)
    rw [he] at key ⊢
    nlinarith [key, key2]
  have hint := hacK.integral_deriv_eq_sub
  have hnn' : 0 ≤ ∫ x in a..b, deriv K x :=
    integral_nonneg_of_ae_restrict hab ((ae_restrict_iff' measurableSet_Icc).2 (by
      filter_upwards [hnn] with x hx hxm using hx (by rwa [uIcc_of_le hab])))
  have hKab : K a ≤ K b := by linarith
  have hKa : K a = z a - Real.exp A := by simp [hK, hP]
  have hKb : K b = z b * Real.exp (-(t b - t a) + A) - Real.exp A * Real.exp (-(t b - t a)) := by
    simp only [hK, hP, hA]
  have hw : Real.exp (t b - t a - A) * Real.exp (-(t b - t a) + A) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 : z a - Real.exp A ≤ z b * Real.exp (-(t b - t a) + A) := by
    have : 0 ≤ Real.exp A * Real.exp (-(t b - t a)) := by positivity
    linarith
  calc Real.exp (t b - t a - A) * (z a - Real.exp A)
      ≤ Real.exp (t b - t a - A) * (z b * Real.exp (-(t b - t a) + A)) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = z b := by rw [← mul_assoc, mul_comm _ (z b), mul_assoc, hw, mul_one]

end Auxiliary616
end Z6

end
