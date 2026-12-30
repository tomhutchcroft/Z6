module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Filtered coupling identity for the clock boundary kernels

The kernel identity is proved directly by differentiation under the integral sign and one
integration by parts, so the two input premises are not needed in the argument.
-/

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

namespace Auxiliary707

/-- The parametric integral of a weight against an inverse power of `1 + z r`. -/
private noncomputable def G (w : ℝ → ℝ) (p : ℕ) (z : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, w r * ((1 + z * r) ^ p)⁻¹

private theorem pos {z r : ℝ} (hz : -1 < z) (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + z * r := by
  rcases le_total 0 z with h | h
  · nlinarith [mul_nonneg h hr.1]
  · nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hr.2)]

private theorem lb {a x r : ℝ} (hx : a < x) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    min 1 (1 + a) ≤ 1 + x * r := by
  rcases le_total 0 x with h | h
  · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg h hr.1])
  · exact (min_le_right _ _).trans (by nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hr.2)])

private theorem hasDerivAt_G {w : ℝ → ℝ} (hw : Continuous w) (p : ℕ) {z : ℝ} (hz : -1 < z) :
    HasDerivAt (G w p) (G (fun r => w r * (-(p : ℝ) * r)) (p + 1) z) z := by
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ℝ, -1 < a ∧ a < z := ⟨(z - 1) / 2, by linarith, by linarith⟩
  have hcpos : 0 < min 1 (1 + a) := lt_min one_pos (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t => w t * (-(p : ℝ) * t)) (by fun_prop : Continuous fun t : ℝ => w t * (-(p : ℝ) * t)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hmeas : ∀ x : ℝ, Measurable fun t : ℝ => w t * ((1 + x * t) ^ p)⁻¹ := fun x =>
    hw.measurable.mul ((measurable_const.add (measurable_const.mul measurable_id)).pow_const p).inv
  have hmeas' : Measurable fun t : ℝ => w t * (-(p : ℝ) * t) * ((1 + z * t) ^ (p + 1))⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ => w t * (-(p : ℝ) * t)).measurable.mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const (p + 1)).inv
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (s := Set.Ioi a) (x₀ := z)
    (F := fun x t => w t * ((1 + x * t) ^ p)⁻¹)
    (F' := fun x t => w t * (-(p : ℝ) * t) * ((1 + x * t) ^ (p + 1))⁻¹)
    (bound := fun _ => M * ((min 1 (1 + a)) ^ (p + 1))⁻¹)
    (Ioi_mem_nhds ha2) (Filter.Eventually.of_forall fun x => (hmeas x).aestronglyMeasurable)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul hw.continuousOn (ContinuousOn.inv₀ (by fun_prop) ?_)
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact (pow_pos (pos hz ht) _).ne')
    hmeas'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      have h1 := lb hx ht'
      have h2 : 0 < 1 + x * t := by linarith
      rw [norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg h2.le]
      refine mul_le_mul (hM t (by rw [Set.uIcc_of_le zero_le_one]; exact ht')) ?_
        (inv_nonneg.2 (pow_nonneg h2.le _)) hM0
      exact inv_anti₀ (pow_pos hcpos _) (pow_le_pow_left₀ hcpos.le h1 _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht x hx => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      have h2 : 0 < 1 + x * t := lt_of_lt_of_le hcpos (lb hx ht')
      have hd : HasDerivAt (fun x : ℝ => 1 + x * t) t x := by
        simpa using ((hasDerivAt_id x).mul_const t).const_add 1
      have hp := ((hd.pow p).inv (pow_ne_zero p h2.ne')).const_mul (w t)
      refine hp.congr_deriv ?_
      rcases p with _ | q
      · simp
      · have hs := h2.ne'
        simp only [Pi.pow_apply, Nat.add_sub_cancel]
        field_simp
        ring)
  exact this.2

private theorem iter_G {w : ℝ → ℝ} (hw : Continuous w) (p n : ℕ) (x : ℝ) (hx : -1 < x) :
    iteratedDeriv n (G w p) =ᶠ[nhds x]
      G (fun r => w r * ((-r) ^ n * (p.ascFactorial n : ℝ))) (p + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 : iteratedDeriv (n + 1) (G w p) =ᶠ[nhds x]
        deriv (G (fun r => w r * ((-r) ^ n * (p.ascFactorial n : ℝ))) (p + n)) := by
      rw [iteratedDeriv_succ]
      exact (ih x hx).deriv
    refine h1.trans ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : -1 < y := hy
    rw [(hasDerivAt_G (by fun_prop : Continuous fun r : ℝ =>
      w r * ((-r) ^ n * (p.ascFactorial n : ℝ))) (p + n) hy').deriv]
    have e : (fun r : ℝ => w r * ((-r) ^ n * (p.ascFactorial n : ℝ)) * (-((p + n : ℕ) : ℝ) * r)) =
        fun r => w r * ((-r) ^ (n + 1) * (p.ascFactorial (n + 1) : ℝ)) := by
      funext r
      rw [Nat.ascFactorial_succ]
      push_cast
      ring
    rw [e]
    rfl

private theorem contDiffOn_G {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (p : ℕ) :
    ContDiffOn ℝ ∞ (G w p) (Set.Ioi (-1)) := by
  have hf : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => w x.2 * ((1 + x.1 * x.2) ^ p)⁻¹)
      (Set.Ioi (-1) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine (hw.comp contDiff_snd).contDiffOn.mul (ContDiffOn.inv ?_ ?_)
    · exact (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 + x.1 * x.2) ^ p).contDiffOn
    · rintro ⟨z, r⟩ ⟨hz, hr⟩
      rw [Set.uIcc_of_le zero_le_one] at hr
      exact pow_ne_zero _ (pos hz hr).ne'
  exact ContDiffOn.parametric_intervalIntegral isOpen_Ioi hf

private theorem ident {z : ℝ} (hz : -1 < z) :
    (∫ r in (0 : ℝ)..1, (1 - r) * (-r) * ((1 + z * r) ^ 2)⁻¹) +
      (∫ r in (0 : ℝ)..1, (1 - r) * (1 + z * r)⁻¹) + (∫ r in (0 : ℝ)..1, r * (1 + z * r)⁻¹) =
    ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * (1 + z * r)⁻¹ := by
  have hne : ∀ r ∈ Set.uIcc (0 : ℝ) 1, 1 + z * r ≠ 0 := fun r hr => by
    rw [Set.uIcc_of_le zero_le_one] at hr
    exact (pos hz hr).ne'
  have hc : ∀ n : ℕ, ContinuousOn (fun r : ℝ => ((1 + z * r) ^ n)⁻¹) (Set.uIcc 0 1) := fun n =>
    ContinuousOn.inv₀ (by fun_prop) (fun r hr => pow_ne_zero _ (hne r hr))
  have hc1 : ContinuousOn (fun r : ℝ => (1 + z * r)⁻¹) (Set.uIcc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) hne
  have hΦ : ∫ r in (0 : ℝ)..1, ((r - 2 * r ^ 2) * (1 + z * r)⁻¹ +
      r * (1 - r) * ((1 + z * r) ^ 2)⁻¹) = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => r ^ 2 * (1 - r) * (1 + z * r)⁻¹)
      (f' := fun r => (r - 2 * r ^ 2) * (1 + z * r)⁻¹ + r * (1 - r) * ((1 + z * r) ^ 2)⁻¹)
      (a := 0) (b := 1)
      (fun r hr => by
        have h0 := hne r hr
        have hd : HasDerivAt (fun r : ℝ => 1 + z * r) z r := by
          simpa using ((hasDerivAt_id r).const_mul z).const_add 1
        have h2 := ((hasDerivAt_pow 2 r).mul ((hasDerivAt_id r).const_sub 1)).mul (hd.inv h0)
        convert h2 using 1
        · funext y
          simp only [Pi.mul_apply, Pi.inv_apply, id]
        · simp only [Pi.mul_apply, Pi.inv_apply, id]
          field_simp
          ring)
      (by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.add
          ((by fun_prop : ContinuousOn (fun r : ℝ => r - 2 * r ^ 2) (Set.uIcc 0 1)).mul hc1)
          ((by fun_prop : ContinuousOn (fun r : ℝ => r * (1 - r)) (Set.uIcc 0 1)).mul (hc 2))))
    simpa using this
  have hA : IntervalIntegrable (fun r : ℝ => (1 - r) * (-r) * ((1 + z * r) ^ 2)⁻¹) volume 0 1 :=
    ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn (fun r : ℝ => (1 - r) * (-r))
      (Set.uIcc 0 1)).mul (hc 2))
  have hB : IntervalIntegrable (fun r : ℝ => (1 - r) * (1 + z * r)⁻¹) volume 0 1 :=
    ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn (fun r : ℝ => 1 - r)
      (Set.uIcc 0 1)).mul hc1)
  have hC : IntervalIntegrable (fun r : ℝ => r * (1 + z * r)⁻¹) volume 0 1 :=
    ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn (fun r : ℝ => r)
      (Set.uIcc 0 1)).mul hc1)
  have hD : IntervalIntegrable (fun r : ℝ => (r - 2 * r ^ 2) * (1 + z * r)⁻¹ +
      r * (1 - r) * ((1 + z * r) ^ 2)⁻¹) volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.add
      ((by fun_prop : ContinuousOn (fun r : ℝ => r - 2 * r ^ 2) (Set.uIcc 0 1)).mul hc1)
      ((by fun_prop : ContinuousOn (fun r : ℝ => r * (1 - r)) (Set.uIcc 0 1)).mul (hc 2)))
  rw [← intervalIntegral.integral_add hA hB, ← intervalIntegral.integral_add (hA.add hB) hC]
  have := intervalIntegral.integral_add ((hA.add hB).add hC) hD
  rw [hΦ, add_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun r hr => ?_
  have h0 := hne r hr
  generalize 1 + z * r = s at h0 ⊢
  field_simp
  ring

private theorem ii_inv {z : ℝ} (hz : -1 < z) {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun r : ℝ => w r * (1 + z * r)⁻¹) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable (hw.continuousOn.mul (ContinuousOn.inv₀ (by fun_prop) ?_))
  intro r hr
  rw [Set.uIcc_of_le zero_le_one] at hr
  exact (pos hz hr).ne'

private theorem filterKernel_cont (m : ℕ) :
    ContinuousOn (clockFilterKernel m) (Set.uIcc 0 1) := by
  unfold clockFilterKernel
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_
  rw [Set.uIcc_of_le zero_le_one] at hr
  exact pow_ne_zero _ (by linarith [hr.1])

private theorem filterKernel_nonneg (m : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ clockFilterKernel m r := by
  unfold clockFilterKernel
  exact div_nonneg (pow_nonneg (by linarith [hr.1]) _) (pow_nonneg (by linarith [hr.1]) _)

/-- Conditional form of the clock boundary kernel identity. -/
theorem clock_boundary_kernels_filtered_coupling_identity_of_inputs
    (h_clock_normalized_homogeneous_boundary_kernels :
      let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
      let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
      let normalized (a : ℝ) (F : ℝ → ℝ) :=
        F 0 = 1 ∧ ContinuousWithinAt F (Set.Ici 0) 0 ∧
        ∀ z > 0, HasDerivAt F ((2 * (F 0 - F z) / z - a * F z) / (1 + z)) z
      normalized 1 K₁ ∧ normalized 2 K₂ ∧
      (∀ z ≥ 0,
        IntervalIntegrable (fun r => (1 - r) * clockRadialKernel z r) volume 0 1 ∧
        IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1) ∧
      (∀ z > 0,
        K₁ z = 2 * ((1 + z) * Real.log (1 + z) - z) / z ^ 2 ∧
        K₂ z = 2 * (z - Real.log (1 + z)) / z ^ 2) ∧
      (∀ F, normalized 1 F → Set.EqOn F K₁ (Set.Ici 0)) ∧
      (∀ F, normalized 2 F → Set.EqOn F K₂ (Set.Ici 0)))
    (h_clock_filter_radial_product_identities :
      ∀ (m : ℕ), 1 ≤ m →
        ∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
          let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
          let g (z : ℝ) := clockRadialKernel z r ^ k
          ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
          clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
          clockFilter m g =
            ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
              ((1 + r / 4) ^ (k - 1))⁻¹)
    (m : ℕ) (hm : 1 ≤ m) :
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let βm := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * clockFilterKernel m r
    (∀ z : ℝ, -1 < z →
      DifferentiableAt ℝ K₁ z ∧
      IntervalIntegrable (fun r => (1 - r) * (1 + 2 * r) * clockRadialKernel z r) volume 0 1 ∧
      deriv K₁ z + K₁ z + K₂ z =
        2 * ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * clockRadialKernel z r) ∧
    ContDiffAt ℝ (m : ℕ) (fun z => K₁ z + deriv K₁ z) (1 / 4) ∧
    IntervalIntegrable (fun r => (1 - r) * (1 + 2 * r) * clockFilterKernel m r) volume 0 1 ∧
    clockFilter m (fun z => K₁ z + deriv K₁ z) = -clockFilterKappa m + βm ∧
    0 ≤ βm ∧ βm ≤ 3 * clockFilterAlpha m := by
  have _ := h_clock_normalized_homogeneous_boundary_kernels
  have _ := h_clock_filter_radial_product_identities
  have _ := hm
  intro K₁ K₂ βm
  have hker : ∀ z r : ℝ, clockRadialKernel z r = (1 + z * r)⁻¹ := by
    intro z r
    simp [clockRadialKernel]
  have hd : ∀ z : ℝ, -1 < z → HasDerivAt K₁
      (2 * ∫ r in (0 : ℝ)..1, (1 - r) * (-r) * ((1 + z * r) ^ 2)⁻¹) z := by
    intro z hz
    have h := (hasDerivAt_G (w := fun r => 1 - r) (by fun_prop) 1 hz).const_mul 2
    have e : K₁ = fun z => 2 * G (fun r => 1 - r) 1 z := by
      funext z
      simp only [K₁, G, hker, pow_one]
    rw [e]
    convert h using 2
    simp only [G, Nat.cast_one, neg_mul, one_mul]
  have hid : ∀ z : ℝ, -1 < z → deriv K₁ z + K₁ z + K₂ z =
      2 * ∫ r in (0 : ℝ)..1, (1 - r) * (1 + 2 * r) * clockRadialKernel z r := by
    intro z hz
    rw [(hd z hz).deriv]
    simp only [K₁, K₂, hker]
    linarith [ident hz]
  have hI : ∀ z : ℝ, -1 < z →
      IntervalIntegrable (fun r => (1 - r) * (1 + 2 * r) * clockRadialKernel z r) volume 0 1 := by
    intro z hz
    simp only [hker]
    exact ii_inv hz (by fun_prop)
  have hG : ∀ z : ℝ, -1 < z → K₁ z + deriv K₁ z = G (fun r => 2 * (1 - 2 * r ^ 2)) 1 z := by
    intro z hz
    have h1 := hid z hz
    have hi := hI z hz
    have hr : IntervalIntegrable (fun r : ℝ => r * clockRadialKernel z r) volume 0 1 := by
      simp only [hker]
      exact ii_inv hz (by fun_prop)
    have h2 : ∫ r in (0 : ℝ)..1, ((1 - r) * (1 + 2 * r) * clockRadialKernel z r -
        r * clockRadialKernel z r) = ∫ r in (0 : ℝ)..1, (1 - 2 * r ^ 2) * (1 + z * r)⁻¹ := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hker]
      ring
    rw [intervalIntegral.integral_sub hi hr] at h2
    have h3 : G (fun r => 2 * (1 - 2 * r ^ 2)) 1 z =
        2 * ∫ r in (0 : ℝ)..1, (1 - 2 * r ^ 2) * (1 + z * r)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [pow_one]
      ring
    rw [h3, ← h2]
    simp only [K₂] at h1
    linarith
  have hu : ContDiff ℝ ∞ (fun r : ℝ => 2 * (1 - 2 * r ^ 2)) := by fun_prop
  have hev : (fun z => K₁ z + deriv K₁ z) =ᶠ[nhds (1 / 4 : ℝ)]
      G (fun r => 2 * (1 - 2 * r ^ 2)) 1 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1 / 4)] with z hz using hG z hz
  have hFc := filterKernel_cont m
  have hI2 : IntervalIntegrable (fun r => (1 - r) * (1 + 2 * r) * clockFilterKernel m r)
      volume 0 1 :=
    ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn
      (fun r : ℝ => (1 - r) * (1 + 2 * r)) (Set.uIcc 0 1)).mul hFc)
  have hI3 : IntervalIntegrable (fun r => r * clockFilterKernel m r) volume 0 1 :=
    ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn (fun r : ℝ => r)
      (Set.uIcc 0 1)).mul hFc)
  have hI4 : IntervalIntegrable (fun r => (1 - r) * clockFilterKernel m r) volume 0 1 :=
    ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn (fun r : ℝ => 1 - r)
      (Set.uIcc 0 1)).mul hFc)
  refine ⟨fun z hz => ⟨(hd z hz).differentiableAt, hI z hz, hid z hz⟩, ?_, hI2, ?_, ?_, ?_⟩
  · have hc := (contDiffOn_G hu 1).contDiffAt
      (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1 / 4))
    exact (hc.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).congr_of_eventuallyEq hev
  · have e1 : iteratedDeriv m (fun z => K₁ z + deriv K₁ z) (1 / 4) =
        iteratedDeriv m (G (fun r => 2 * (1 - 2 * r ^ 2)) 1) (1 / 4) := hev.iteratedDeriv_eq m
    have e2 := (iter_G (by fun_prop : Continuous fun r : ℝ => 2 * (1 - 2 * r ^ 2)) 1 m (1 / 4)
      (by norm_num)).eq_of_nhds
    have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have e3 : clockFilter m (fun z => K₁ z + deriv K₁ z) =
        ∫ r in (0 : ℝ)..1, 2 * (1 - 2 * r ^ 2) * clockFilterKernel m r := by
      unfold clockFilter
      rw [e1, e2, smul_eq_mul]
      simp only [G, Nat.one_ascFactorial]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [clockFilterKernel]
      rw [show 1 + m = m + 1 by ring, show 1 + 1 / 4 * r = 1 + r / 4 by ring, div_pow, div_pow]
      field_simp
      have h : ((-1 : ℝ) ^ m) * ((-1) ^ m) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [neg_pow r m, show (-1 : ℝ) ^ m * (1 - 2 * r ^ 2) * ((-1) ^ m * r ^ m) =
        ((-1) ^ m * (-1) ^ m) * ((1 - 2 * r ^ 2) * r ^ m) by ring, h, one_mul]
    rw [e3]
    have e4 : ∫ r in (0 : ℝ)..1, 2 * (1 - 2 * r ^ 2) * clockFilterKernel m r =
        ∫ r in (0 : ℝ)..1, (2 * ((1 - r) * (1 + 2 * r) * clockFilterKernel m r) -
          2 * (r * clockFilterKernel m r)) := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      ring
    rw [e4, intervalIntegral.integral_sub (hI2.const_mul 2) (hI3.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [clockFilterKappa, βm]
    ring
  · exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun r hr =>
      mul_nonneg (mul_nonneg (by linarith [hr.2]) (by linarith [hr.1])) (filterKernel_nonneg m hr))
  · simp only [clockFilterAlpha, βm]
    have := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hI2 (hI4.const_mul 3)
      (fun r hr => by
        have h0 := filterKernel_nonneg m hr
        have h1 : 0 ≤ (1 - r) * clockFilterKernel m r := mul_nonneg (by linarith [hr.2]) h0
        nlinarith [mul_nonneg h1 (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r)])
    rw [intervalIntegral.integral_const_mul] at this
    linarith
