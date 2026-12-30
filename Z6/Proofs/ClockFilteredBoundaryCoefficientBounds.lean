module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Filtered boundary coefficients of the clock kernels

clk:filter-coefficients
-/

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

namespace Auxiliary674

/-- Candidate for the n-th derivative of the parametric integral. -/
private noncomputable def G (w : ℝ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, w t * ((-t) ^ n * (n.factorial : ℝ) * ((1 + z * t) ^ (n + 1))⁻¹)

private theorem hasDerivAt_term (w : ℝ → ℝ) (n : ℕ) (t z : ℝ) (h : 1 + z * t ≠ 0) :
    HasDerivAt (fun x : ℝ => w t * ((-t) ^ n * (n.factorial : ℝ) * ((1 + x * t) ^ (n + 1))⁻¹))
      (w t * ((-t) ^ (n + 1) * ((n + 1).factorial : ℝ) * ((1 + z * t) ^ (n + 1 + 1))⁻¹)) z := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x * t) t z := by
    simpa using ((hasDerivAt_id z).mul_const t).const_add 1
  have h2 := (h1.pow (n + 1)).inv (pow_ne_zero _ h)
  have h3 := (h2.const_mul ((-t) ^ n * (n.factorial : ℝ))).const_mul (w t)
  simp only [Pi.inv_apply, Pi.pow_apply, Nat.add_sub_cancel] at h3
  refine h3.congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  simp only [pow_succ]
  have hc : (1 + z * t) ^ n ≠ 0 := pow_ne_zero _ h
  generalize (1 + z * t) ^ n = c at *
  field_simp

private theorem hpos (x : ℝ) (hx : -1 < x) (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    0 < 1 + x * t := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  rcases le_total 0 x with h0 | h0
  · nlinarith [mul_nonneg h0 ht.1]
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 ht.2)]

private theorem hasDerivAt_G (w : ℝ → ℝ) (hw : ∀ k : ℕ, ContDiff ℝ k w) (n : ℕ) (z : ℝ)
    (hz : -1 < z) : HasDerivAt (G w n) (G w (n + 1) z) z := by
  have hu : Set.Ioi (-1 : ℝ) ∈ 𝓝 z := Ioi_mem_nhds hz
  have hcd : ContDiffOn ℝ 1 (Function.uncurry fun (x t : ℝ) =>
      w t * ((-t) ^ n * (n.factorial : ℝ) * ((1 + x * t) ^ (n + 1))⁻¹))
      (Set.Ioi (-1 : ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hw1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => w p.2) := (hw 1).comp contDiff_snd
    have hq : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ((1 + p.1 * p.2) ^ (n + 1))⁻¹)
        (Set.Ioi (-1 : ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
      apply ContDiffOn.inv (by fun_prop)
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact pow_ne_zero _ (hpos x hx t ht).ne'
    have hc : ContDiff ℝ 1 (fun p : ℝ × ℝ => (-p.2) ^ n * (n.factorial : ℝ)) := by fun_prop
    exact hw1.contDiffOn.mul (hc.contDiffOn.mul hq)
  have hF := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun (x t : ℝ) => w t * ((-t) ^ n * (n.factorial : ℝ) * ((1 + x * t) ^ (n + 1))⁻¹))
    hu hcd
  refine hF.hasDerivAt.congr_deriv ?_
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      fderiv ℝ (fun x : ℝ => w t * ((-t) ^ n * (n.factorial : ℝ) * ((1 + x * t) ^ (n + 1))⁻¹)) z
        = (w t * ((-t) ^ (n + 1) * ((n + 1).factorial : ℝ) * ((1 + z * t) ^ (n + 1 + 1))⁻¹)) •
          (ContinuousLinearMap.id ℝ ℝ) := by
    intro t ht
    rw [(hasDerivAt_term w n t z (hpos z hz t ht).ne').hasFDerivAt.fderiv]
    ext
    simp
  have hcont : ContinuousOn (fun t : ℝ => (w t * ((-t) ^ (n + 1) * ((n + 1).factorial : ℝ) *
      ((1 + z * t) ^ (n + 1 + 1))⁻¹)) • (ContinuousLinearMap.id ℝ ℝ)) (Set.uIcc (0 : ℝ) 1) := by
    have hp : Continuous (fun t : ℝ => (-t) ^ (n + 1) * ((n + 1).factorial : ℝ)) := by fun_prop
    have hl : Continuous (fun t : ℝ => (1 + z * t) ^ (n + 1 + 1)) := by fun_prop
    have hw0 : Continuous w := (hw 0).continuous
    have hv : ContinuousOn (fun t : ℝ => w t * ((-t) ^ (n + 1) * ((n + 1).factorial : ℝ) *
        ((1 + z * t) ^ (n + 1 + 1))⁻¹)) (Set.uIcc (0 : ℝ) 1) := by
      refine hw0.continuousOn.mul (ContinuousOn.mul hp.continuousOn
        (ContinuousOn.inv₀ hl.continuousOn ?_))
      intro t ht
      exact pow_ne_zero _ (hpos z hz t ht).ne'
    exact hv.smul continuousOn_const
  have hint : IntervalIntegrable
      (fun t : ℝ => fderiv ℝ (fun x : ℝ => w t * ((-t) ^ n * (n.factorial : ℝ) *
        ((1 + x * t) ^ (n + 1))⁻¹)) z) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact hcont.congr (fun t ht => hder t ht)
  rw [ContinuousLinearMap.intervalIntegral_apply hint]
  unfold G
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [hder t ht]
  simp

private theorem iteratedDeriv_G (w : ℝ → ℝ) (hw : ∀ k : ℕ, ContDiff ℝ k w)
    (K : ℝ → ℝ) (hK : ∀ z, K z = G w 0 z) (n : ℕ) :
    ∀ z : ℝ, -1 < z → iteratedDeriv n K z = G w n z := by
  induction n with
  | zero => intro z _; simp [hK]
  | succ n ih =>
    intro z hz
    have hev : iteratedDeriv n K =ᶠ[𝓝 z] G w n := by
      filter_upwards [Ioi_mem_nhds hz] with x hx using ih x hx
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_G w hw n z hz).deriv

private theorem core (w : ℝ → ℝ) (hw : ∀ k : ℕ, ContDiff ℝ k w) (m : ℕ) :
    ContDiffAt ℝ (m : ℕ) (fun z : ℝ => ∫ t in (0 : ℝ)..1, w t * (1 + z * t)⁻¹) (1 / 4) ∧
    iteratedDeriv m (fun z : ℝ => ∫ t in (0 : ℝ)..1, w t * (1 + z * t)⁻¹) (1 / 4) =
      G w m (1 / 4) := by
  constructor
  · have hcd : ContDiffOn ℝ (m : ℕ∞) (Function.uncurry fun (x t : ℝ) => w t * (1 + x * t)⁻¹)
        (Set.Ioi (-1 : ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
      have hw1 : ContDiff ℝ (m : ℕ∞) (fun p : ℝ × ℝ => w p.2) := (hw m).comp contDiff_snd
      have hq : ContDiffOn ℝ (m : ℕ∞) (fun p : ℝ × ℝ => (1 + p.1 * p.2)⁻¹)
          (Set.Ioi (-1 : ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
        apply ContDiffOn.inv (by fun_prop)
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        exact (hpos x hx t ht).ne'
      exact hw1.contDiffOn.mul hq
    exact (ContDiffOn.parametric_intervalIntegral (μ := volume) isOpen_Ioi hcd).contDiffAt
      (Ioi_mem_nhds (by norm_num))
  · apply iteratedDeriv_G w hw _ _ m _ (by norm_num)
    intro z
    unfold G
    apply intervalIntegral.integral_congr
    intro t _
    simp

private theorem filter_eq (w : ℝ → ℝ) (hw : ∀ k : ℕ, ContDiff ℝ k w) (m : ℕ) :
    clockFilter m (fun z : ℝ => ∫ t in (0 : ℝ)..1, w t * (1 + z * t)⁻¹) =
      ∫ t in (0 : ℝ)..1, w t * clockFilterKernel m t := by
  unfold clockFilter
  rw [(core w hw m).2]
  unfold G
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [clockFilterKernel]
  have hm0 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (1 + t / 4) ≠ 0 := by
    rcases Set.mem_uIcc.1 ‹t ∈ Set.uIcc 0 1› with h | h <;> linarith [h.1, h.2]
  have h2 : (1 + 1 / 4 * t) = 1 + t / 4 := by ring
  have e : (-1 / 4 : ℝ) ^ m * (-t) ^ m = (t / 4) ^ m := by
    rw [← mul_pow]; congr 1; ring
  rw [h2]
  have : (-1 / 4 : ℝ) ^ m / (m.factorial : ℝ) *
      (w t * ((-t) ^ m * (m.factorial : ℝ) * ((1 + t / 4) ^ (m + 1))⁻¹)) =
      w t * ((-1 / 4 : ℝ) ^ m * (-t) ^ m) / (1 + t / 4) ^ (m + 1) := by
    field_simp
  rw [this, e]
  ring

private theorem int_A (m : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ m * (1 - y) = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have : (fun y : ℝ => y ^ m * (1 - y)) = fun y => y ^ m - y ^ (m + 1) := by
    funext y; ring
  rw [this, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
  push_cast
  field_simp
  ring

private theorem int_B (m : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ (m + 1) = 1 / ((m : ℝ) + 2) := by
  rw [integral_pow]
  push_cast
  field_simp
  ring

/-- Two-sided bounds for the integral of a nonnegative monomial-type weight against (5-y)^-2. -/
private theorem bounds (p : ℝ → ℝ) (hp : Continuous p) (hp0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p y)
    (hi : IntervalIntegrable (fun y : ℝ => p y / (5 - y) ^ 2) volume 0 1) :
    (∫ y in (0 : ℝ)..1, p y) / 25 ≤ ∫ y in (0 : ℝ)..1, p y / (5 - y) ^ 2 ∧
    ∫ y in (0 : ℝ)..1, p y / (5 - y) ^ 2 ≤ (∫ y in (0 : ℝ)..1, p y) / 16 := by
  have hpi : IntervalIntegrable p volume 0 1 := hp.intervalIntegrable _ _
  have hlo : IntervalIntegrable (fun y : ℝ => p y / 25) volume 0 1 := hpi.div_const 25
  have hhi : IntervalIntegrable (fun y : ℝ => p y / 16) volume 0 1 := hpi.div_const 16
  constructor
  · rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on zero_le_one hlo hi
    intro y hy
    have h1 : 0 < 5 - y := by linarith [hy.2]
    apply div_le_div_of_nonneg_left (hp0 y hy) (by positivity)
    nlinarith [hy.1, hy.2]
  · rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on zero_le_one hi hhi
    intro y hy
    apply div_le_div_of_nonneg_left (hp0 y hy) (by norm_num)
    nlinarith [hy.1, hy.2]

end Auxiliary674

theorem clock_filtered_boundary_coefficient_bounds_of_inputs
    (h_clock_filter_radial_change_of_variables : ∀ (m j : ℕ), 1 ≤ m → j ≤ m →
    let toY (r : ℝ) := 5 * r / (4 + r)
    let toR (y : ℝ) := 4 * y / (5 - y)
    let F := clockFilterKernel m 1
    let A (y : ℝ) := y ^ m * (1 - y) / (5 - y) ^ 2
    let B (y : ℝ) := y ^ (m + 1) / (5 - y) ^ 2
    let D (y : ℝ) := y ^ (m - j) * (1 - y) ^ 2 * (5 - y) ^ ((j : ℤ) - 3)
    let weight (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      toY r ∈ Set.Icc 0 1 ∧ toR (toY r) = r ∧
      clockFilterKernel m r = (1 / 5) ^ (m + 1) * (5 - toY r) * (toY r) ^ m) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1,
      toR y ∈ Set.Icc 0 1 ∧ toY (toR y) = y ∧
      HasDerivAt toR (20 / (5 - y) ^ 2) y) ∧
    IntervalIntegrable A volume 0 1 ∧ IntervalIntegrable B volume 0 1 ∧
    IntervalIntegrable D volume 0 1 ∧ Integrable weight clockRadialMeasure ∧
    clockFilterAlpha m / F = 50 * (∫ y in (0 : ℝ)..1, A y) ∧
    clockFilterKappa m / F = 40 * (∫ y in (0 : ℝ)..1, B y) ∧
    (∫ r, weight r ∂clockRadialMeasure) / F =
      (375 / (4 : ℝ) ^ j) * (∫ y in (0 : ℝ)..1, D y))
    (m : ℕ) (hm : 1 ≤ m) :
    let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let F := clockFilterKernel m 1
    let α := clockFilterAlpha m
    let κ := clockFilterKappa m
    ContDiffAt ℝ (m : ℕ) K₁ (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) K₂ (1 / 4) ∧
    α = clockFilter m K₁ ∧ κ = clockFilter m K₂ ∧
    2 * F / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ α ∧
    α ≤ 25 * F / (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) ∧
    8 * F / (5 * ((m : ℝ) + 2)) ≤ κ ∧
    κ ≤ 5 * F / (2 * ((m : ℝ) + 2)) ∧ α / κ ≤ 2 / ((m : ℝ) + 1) := by
  intro K₁ K₂ F α κ
  obtain ⟨-, -, hAi, hBi, -, -, hα, hκ, -⟩ :=
    h_clock_filter_radial_change_of_variables m 0 hm (Nat.zero_le m)
  have hAi' : IntervalIntegrable (fun y : ℝ => y ^ m * (1 - y) / (5 - y) ^ 2) volume 0 1 := hAi
  have hBi' : IntervalIntegrable (fun y : ℝ => y ^ (m + 1) / (5 - y) ^ 2) volume 0 1 := hBi
  have hα' : α / F = 50 * ∫ y in (0 : ℝ)..1, y ^ m * (1 - y) / (5 - y) ^ 2 := hα
  have hκ' : κ / F = 40 * ∫ y in (0 : ℝ)..1, y ^ (m + 1) / (5 - y) ^ 2 := hκ
  have hF : 0 < F := by
    show 0 < clockFilterKernel m 1
    rw [clockFilterKernel_one]; positivity
  have hK₁ : K₁ = fun z : ℝ => ∫ t in (0 : ℝ)..1, (2 * (1 - t)) * (1 + z * t)⁻¹ := by
    funext z
    simp only [K₁, clockRadialKernel]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [mul_assoc, RCLike.ofReal_real_eq_id, id]
  have hK₂ : K₂ = fun z : ℝ => ∫ t in (0 : ℝ)..1, (2 * t) * (1 + z * t)⁻¹ := by
    funext z
    simp only [K₂, clockRadialKernel]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [mul_assoc, RCLike.ofReal_real_eq_id, id]
  have hw₁ : ∀ k : ℕ, ContDiff ℝ k (fun t : ℝ => 2 * (1 - t)) := fun k => by fun_prop
  have hw₂ : ∀ k : ℕ, ContDiff ℝ k (fun t : ℝ => 2 * t) := fun k => by fun_prop
  have hαeq : α = clockFilter m K₁ := by
    rw [hK₁, Auxiliary674.filter_eq _ hw₁ m]
    show 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockFilterKernel m r = _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [mul_assoc]
  have hκeq : κ = clockFilter m K₂ := by
    rw [hK₂, Auxiliary674.filter_eq _ hw₂ m]
    show 2 * ∫ r in (0 : ℝ)..1, r * clockFilterKernel m r = _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [mul_assoc]
  have hcA : Continuous (fun y : ℝ => y ^ m * (1 - y)) := by fun_prop
  have hcB : Continuous (fun y : ℝ => y ^ (m + 1)) := by fun_prop
  obtain ⟨hAlo, hAhi⟩ := Auxiliary674.bounds (fun y => y ^ m * (1 - y)) hcA
    (fun y hy => mul_nonneg (pow_nonneg hy.1 _) (by linarith [hy.2])) hAi'
  obtain ⟨hBlo, hBhi⟩ := Auxiliary674.bounds (fun y => y ^ (m + 1)) hcB
    (fun y hy => pow_nonneg hy.1 _) hBi'
  rw [Auxiliary674.int_A] at hAlo hAhi
  rw [Auxiliary674.int_B] at hBlo hBhi
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  set IA := ∫ y in (0 : ℝ)..1, y ^ m * (1 - y) / (5 - y) ^ 2 with hIA
  set IB := ∫ y in (0 : ℝ)..1, y ^ (m + 1) / (5 - y) ^ 2 with hIB
  have hαF : α = 50 * F * IA := by
    field_simp at hα'; linarith
  have hκF : κ = 40 * F * IB := by
    field_simp at hκ'; linarith
  have hκpos : 0 < κ := by
    rw [hκF]
    have : 0 < IB := lt_of_lt_of_le (by positivity) hBlo
    positivity
  refine ⟨?_, ?_, hαeq, hκeq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK₁]; exact (Auxiliary674.core _ hw₁ m).1
  · rw [hK₂]; exact (Auxiliary674.core _ hw₂ m).1
  · rw [hαF]
    have : 1 / (25 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ IA := by
      refine le_trans (le_of_eq ?_) hAlo
      field_simp
    calc 2 * F / (((m : ℝ) + 1) * ((m : ℝ) + 2))
        = 50 * F * (1 / (25 * ((m : ℝ) + 1) * ((m : ℝ) + 2))) := by field_simp; ring
      _ ≤ 50 * F * IA := by gcongr
  · rw [hαF]
    calc 50 * F * IA ≤ 50 * F * (1 / (16 * (((m : ℝ) + 1) * ((m : ℝ) + 2)))) := by
          gcongr; refine hAhi.trans (le_of_eq ?_); field_simp
      _ = 25 * F / (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by field_simp; ring
  · rw [hκF]
    calc 8 * F / (5 * ((m : ℝ) + 2)) = 40 * F * (1 / (25 * ((m : ℝ) + 2))) := by
          field_simp; ring
      _ ≤ 40 * F * IB := by
          gcongr; refine le_trans (le_of_eq ?_) hBlo; field_simp
  · rw [hκF]
    calc 40 * F * IB ≤ 40 * F * (1 / (16 * ((m : ℝ) + 2))) := by
          gcongr; refine hBhi.trans (le_of_eq ?_); field_simp
      _ = 5 * F / (2 * ((m : ℝ) + 2)) := by field_simp; ring
  · have hIBlo : 1 / (25 * ((m : ℝ) + 2)) ≤ IB := by
      refine le_trans (le_of_eq ?_) hBlo; field_simp
    have hIAhi : IA ≤ 1 / (16 * (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
      refine hAhi.trans (le_of_eq ?_); field_simp
    rw [div_le_div_iff₀ hκpos hm1, hαF, hκF]
    have hIBpos : 0 < IB := lt_of_lt_of_le (by positivity) hIBlo
    have e1 : IA * (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ 1 / 16 := by
      calc IA * (((m : ℝ) + 1) * ((m : ℝ) + 2))
          ≤ 1 / (16 * (((m : ℝ) + 1) * ((m : ℝ) + 2))) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
            gcongr
        _ = 1 / 16 := by field_simp
    have e2 : 1 / 25 ≤ IB * ((m : ℝ) + 2) := by
      calc (1 : ℝ) / 25 = 1 / (25 * ((m : ℝ) + 2)) * ((m : ℝ) + 2) := by field_simp
        _ ≤ IB * ((m : ℝ) + 2) := by gcongr
    have hA0 : 0 ≤ IA := by
      have : 0 ≤ ∫ y in (0 : ℝ)..1, y ^ m * (1 - y) / (5 - y) ^ 2 := hIA ▸ le_trans (by positivity) hAlo
      exact this
    nlinarith [mul_pos hF hIBpos, mul_nonneg hF.le hA0, mul_nonneg hF.le (mul_nonneg hA0 hm2.le)]

end Z6
