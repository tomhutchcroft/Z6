module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockGeometricFiniteCut

/-! clk:filtered-moments#scalar-mass

* `iteratedDeriv_ofReal`: a complex function that is real on the reals has real iterated
  derivatives there, equal to the real iterated derivatives.
* `iteratedDeriv_integral`: the iterated derivative of a parametric integral of a uniformly
dominated holomorphic family is the integral of the iterated derivatives (Cauchy estimates and the
Taylor series). -/

@[expose] public section

open MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal Nat

namespace Z6

namespace Auxiliary2575

/-- A complex function, holomorphic on an open set and real on the reals there, has the real
iterated derivatives on the reals. -/
theorem iteratedDeriv_ofReal {E : ℂ → ℂ} {e : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hE : DifferentiableOn ℂ E U) (he : ∀ x : ℝ, (x : ℂ) ∈ U → E x = e x) (k : ℕ) :
    ∀ x : ℝ, (x : ℂ) ∈ U → iteratedDeriv k E x = ((iteratedDeriv k e x : ℝ) : ℂ) := by
  have hA : AnalyticOnNhd ℂ E U := hE.analyticOnNhd hU
  induction k with
  | zero => intro x hx; simpa using he x hx
  | succ k ih =>
    intro x hx
    have hk : DifferentiableAt ℂ (iteratedDeriv k E) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hA.iterated_deriv k) x hx).differentiableAt
    have h1 := hk.hasDerivAt.comp_ofReal
    have hev : (fun y : ℝ => iteratedDeriv k E (y : ℂ)) =ᶠ[𝓝 x]
        fun y => ((iteratedDeriv k e y : ℝ) : ℂ) := by
      have hmem : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ U :=
        Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
      filter_upwards [hmem] with y hy using ih y hy
    have h2 := h1.congr_of_eventuallyEq hev.symm
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h2
    simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_re,
      Complex.ofReal_im] at hre him
    have him0 : (deriv (iteratedDeriv k E) (x : ℂ)).im = 0 := him.unique (hasDerivAt_const x 0)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hre.deriv]
    apply Complex.ext <;> simp [him0]

/-- Differentiation under the integral sign for a dominated holomorphic family: the integral is
analytic at the centre, the iterated derivatives are integrable, and they commute with the
integral. -/
theorem iteratedDeriv_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℂ → α → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {B : α → ℝ} (hB : Integrable B μ)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => g z x) (ball c R))
    (hb : ∀ x, ∀ z ∈ ball c R, ‖g z x‖ ≤ B x)
    (hm : ∀ z ∈ ball c R, AEStronglyMeasurable (g z) μ) (m : ℕ) :
    AnalyticAt ℂ (fun z => ∫ x, g z x ∂μ) c ∧
    Integrable (fun x => iteratedDeriv m (fun z => g z x) c) μ ∧
    iteratedDeriv m (fun z => ∫ x, g z x ∂μ) c =
      ∫ x, iteratedDeriv m (fun z => g z x) c ∂μ := by
  have hdiffn : ∀ x n, ∀ z ∈ ball c R,
      DifferentiableAt ℂ (iteratedDeriv n (fun w => g w x)) z := fun x n z hz => by
    rw [iteratedDeriv_eq_iterate]
    exact (((hd x).analyticOnNhd isOpen_ball).iterated_deriv n z hz).differentiableAt
  -- measurability of the iterated derivatives
  have hA : ∀ n, ∀ z ∈ ball c R,
      AEStronglyMeasurable (fun x => iteratedDeriv n (fun w => g w x) z) μ := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hm z hz
    | succ n ih =>
      intro z hz
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
      let t : ℕ → ℂ := fun j => ((δ / 2 / j : ℝ) : ℂ)
      have htn : ∀ j, z + t j ∈ ball c R := by
        intro j
        apply hsub
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        simp only [t, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
        have hj : δ / 2 / j ≤ δ / 2 := by
          rcases Nat.eq_zero_or_pos j with h | h
          · simp [h]; positivity
          · exact div_le_self (by positivity) (by exact_mod_cast h)
        linarith
      have htend : Tendsto t atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have := (tendsto_const_div_atTop_nhds_zero_nat (δ / 2))
          have h0 := (Complex.continuous_ofReal.tendsto 0).comp this
          rw [Complex.ofReal_zero] at h0
          exact h0
        · filter_upwards [eventually_ge_atTop 1] with j hj
          simp only [t, Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
          have : (0 : ℝ) < j := by exact_mod_cast hj
          positivity
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun j x => (t j)⁻¹ • (iteratedDeriv n (fun w => g w x) (z + t j) -
          iteratedDeriv n (fun w => g w x) z)) (fun j => ?_) ?_
      · have h1 := ih _ (htn j)
        have h2 := ih z hz
        fun_prop
      · refine ae_of_all _ fun x => ?_
        rw [iteratedDeriv_succ]
        exact (hasDerivAt_iff_tendsto_slope_zero.mp (hdiffn x n z hz).hasDerivAt).comp htend
  -- Cauchy estimates on the circle of radius R/2
  have hr : 0 < R / 2 := by positivity
  have hsubB : closedBall c (R / 2) ⊆ ball c R := closedBall_subset_ball (by linarith)
  have hcauchy : ∀ x n, ‖iteratedDeriv n (fun z => g z x) c‖ ≤ n ! * B x / (R / 2) ^ n := by
    intro x n
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr ?_ ?_
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c hr.ne']
      exact (hd x).mono hsubB
    · intro z hz
      exact hb x z (hsubB (sphere_subset_closedBall hz))
  have hB0 : ∀ x, 0 ≤ B x := fun x => (norm_nonneg _).trans (hb x c (mem_ball_self hR))
  set a : ℕ → α → ℂ := fun n x => ((n ! : ℂ))⁻¹ * iteratedDeriv n (fun z => g z x) c with ha_def
  have ha_bound : ∀ n x, ‖a n x‖ ≤ B x / (R / 2) ^ n := by
    intro n x
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    simp only [a, norm_mul, norm_inv, Complex.norm_natCast]
    calc (n ! : ℝ)⁻¹ * ‖iteratedDeriv n (fun z => g z x) c‖
        ≤ (n ! : ℝ)⁻¹ * (n ! * B x / (R / 2) ^ n) :=
          mul_le_mul_of_nonneg_left (hcauchy x n) (by positivity)
      _ = B x / (R / 2) ^ n := by field_simp
  have ha_meas : ∀ n, AEStronglyMeasurable (a n) μ := fun n =>
    (hA n c (mem_ball_self hR)).const_mul _
  have ha_int : ∀ n, Integrable (a n) μ := fun n =>
    Integrable.mono' (hB.div_const _) (ha_meas n) (ae_of_all _ (ha_bound n))
  set b : ℕ → ℂ := fun n => ∫ x, a n x ∂μ with hb_def
  have hIB : 0 ≤ ∫ x, B x ∂μ := integral_nonneg hB0
  have hb_bound : ∀ n, ‖b n‖ ≤ (∫ x, B x ∂μ) / (R / 2) ^ n := by
    intro n
    rw [← integral_div]
    exact norm_integral_le_of_norm_le (hB.div_const _) (ae_of_all _ (ha_bound n))
  have hsum : ∀ y : ℂ, ‖y‖ < R / 4 →
      HasSum (fun n => b n * y ^ n) (∫ x, g (c + y) x ∂μ) := by
    intro y hy
    have hT : ∀ x, HasSum (fun n => a n x * y ^ n) (g (c + y) x) := by
      intro x
      have hz : c + y ∈ ball c R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
      have := Complex.hasSum_taylorSeries_on_ball (hd x) hz
      simp only [add_sub_cancel_left, smul_eq_mul] at this
      convert this using 2 with n
      simp only [a]
      ring
    have hF_int : ∀ n, Integrable (fun x => a n x * y ^ n) μ := fun n => (ha_int n).mul_const _
    have hF_sum : Summable fun n => ∫ x, ‖a n x * y ^ n‖ ∂μ := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (summable_geometric_two.mul_left (∫ x, B x ∂μ))
      have hq : ‖y‖ / (R / 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ hr]; linarith
      calc ∫ x, ‖a n x * y ^ n‖ ∂μ ≤ ∫ x, B x * (‖y‖ / (R / 2)) ^ n ∂μ := by
            refine integral_mono (hF_int n).norm (hB.mul_const _) fun x => ?_
            simp only [norm_mul, norm_pow]
            calc ‖a n x‖ * ‖y‖ ^ n ≤ B x / (R / 2) ^ n * ‖y‖ ^ n :=
                  mul_le_mul_of_nonneg_right (ha_bound n x) (by positivity)
              _ = B x * (‖y‖ / (R / 2)) ^ n := by
                rw [div_pow ‖y‖, div_mul_eq_mul_div, mul_div_assoc]
        _ = (∫ x, B x ∂μ) * (‖y‖ / (R / 2)) ^ n := integral_mul_const _ _
        _ ≤ (∫ x, B x ∂μ) * (1 / 2) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n) hIB
    have h := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    convert h using 1
    · funext n
      simp only [b]
      rw [integral_mul_const]
    · congr 1
      funext x
      exact (hT x).tsum_eq.symm
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b
  let ρ : ℝ≥0 := ⟨R / 4, by positivity⟩
  have hps : HasFPowerSeriesOnBall (fun z => ∫ x, g z x ∂μ) p c ρ := by
    refine ⟨?_, ?_, ?_⟩
    · refine p.le_radius_of_bound (∫ x, B x ∂μ) fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      have h4 : (R / 4) ^ n ≤ (R / 2) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      calc ‖b n‖ * ((ρ : ℝ)) ^ n ≤ (∫ x, B x ∂μ) / (R / 2) ^ n * (R / 2) ^ n := by
            refine mul_le_mul (hb_bound n) ?_ (by positivity) (by positivity)
            exact h4
        _ = ∫ x, B x ∂μ := by field_simp
    · exact ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (show (0 : ℝ) < R / 4 by positivity))
    · intro y hy
      have hy' : ‖y‖ < R / 4 := by
        have := hy
        rw [Metric.mem_eball, edist_zero_right] at this
        have h2 : (‖y‖₊ : ℝ) < (ρ : ℝ) := by exact_mod_cast this
        exact h2
      convert hsum y hy' using 2 with n
      simp [p, smul_eq_mul, mul_comm]
  have hint : Integrable (fun x => iteratedDeriv m (fun z => g z x) c) μ := by
    have := (ha_int m).const_mul (m ! : ℂ)
    refine this.congr (ae_of_all _ fun x => ?_)
    have hf : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    simp only [a]
    field_simp
  refine ⟨hps.analyticAt, hint, ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hps.factorial_smul 1 m]
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, b]
  rw [← integral_const_mul]
  congr 1
  funext x
  have hf : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  simp only [a]
  field_simp

/-- The filter of a complex function that is real on the reals near `1/4` is real. -/
theorem clockFilter_ofReal {E : ℂ → ℂ} {e : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (h14 : ((1 / 4 : ℝ) : ℂ) ∈ U) (hE : DifferentiableOn ℂ E U)
    (he : ∀ x : ℝ, (x : ℂ) ∈ U → E x = e x) (m : ℕ) :
    clockFilter m E = ((clockFilter m e : ℝ) : ℂ) := by
  have h := iteratedDeriv_ofReal hU hE he m (1 / 4) h14
  unfold clockFilter
  push_cast at h ⊢
  rw [h, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The number of unchosen indices below `N` with exactly `h` chosen indices before them
(the gap of `clock_geometric_finite_cut`). -/
def gapCard (N : ℕ) (S : Finset ℕ) (h : ℕ) : ℕ :=
  ((Finset.range N).filter fun i => i ∉ S ∧ (S.filter fun j => j < i).card = h).card

theorem contDiff_clockTest_real (n : ℝ) (G k : ℕ) :
    ContDiff ℝ k (fun z : ℝ => clockTest n z G) := by
  unfold clockTest
  fun_prop

/-- The filter kills the polynomial part of the finite cut. -/
theorem filter_clockTest_cut (n : ℝ) (hn : 1 ≤ n) (m q N h : ℕ) (hq : 1 ≤ q) (hh : h ≤ q)
    (hqm : q < m) :
    clockFilter m (fun z : ℝ => clockTest n z N) =
      ∑ S ∈ (Finset.range N).powersetCard q, (n ^ q)⁻¹ *
        clockFilter m (fun z : ℝ => (-z) ^ q * clockTest n z (gapCard N S h)) := by
  set P : ℝ → ℝ := fun z => ∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)
    with hP
  set Q : Finset ℕ → ℝ → ℝ := fun S z =>
    (n ^ q)⁻¹ * ((-z) ^ q * clockTest n z (gapCard N S h)) with hQ
  have hev : (fun z : ℝ => clockTest n z N) =ᶠ[𝓝 (1 / 4)] fun z =>
      P z + ∑ S ∈ (Finset.range N).powersetCard q, Q S z := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : (1 / 4 : ℝ) < n)]
      with z hz
    obtain ⟨h1, -⟩ := clock_geometric_finite_cut n z (by linarith) hz N q h hq hh
    rw [h1]
    congr 1
    simp only [Q, gapCard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  have hpoly : ∀ i ∈ Finset.range q,
      iteratedDeriv m (fun z : ℝ => (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) (1 / 4) = 0 := by
    intro i hi
    have hi' : i < m := lt_trans (Finset.mem_range.mp hi) hqm
    have hf : (fun z : ℝ => (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) =
        fun z => ((-1) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) * z ^ i := by
      funext z; rw [neg_pow]; ring
    rw [hf, iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr hi']
    simp
  have hPc : ContDiffAt ℝ m P (1 / 4) := by
    simp only [P]
    exact ContDiffAt.sum fun i _ => by fun_prop
  have hQc : ∀ S, ContDiffAt ℝ m (Q S) (1 / 4) := by
    intro S
    have := contDiff_clockTest_real n (gapCard N S h) m
    simp only [Q]
    fun_prop
  have hP0 : iteratedDeriv m P (1 / 4) = 0 := by
    simp only [P]
    rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop), Finset.sum_eq_zero hpoly]
  have hQd : ∀ S, iteratedDeriv m (Q S) (1 / 4) = (n ^ q)⁻¹ *
      iteratedDeriv m (fun z : ℝ => (-z) ^ q * clockTest n z (gapCard N S h)) (1 / 4) := by
    intro S
    simp only [Q]
    exact iteratedDeriv_const_mul_field _ _
  unfold clockFilter
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_add hPc (ContDiffAt.sum fun S _ => hQc S),
    iteratedDeriv_fun_sum (fun S _ => hQc S), hP0, zero_add]
  simp only [hQd, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- On the transfer disk the clock base has modulus at most one. -/
theorem norm_one_sub_div_le {n : ℝ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ closedBall (1 / 4 : ℂ) (1 / 8)) : ‖1 - z / (n : ℂ)‖ ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : 1 - z / (n : ℂ) = ((n : ℂ) - 1 / 4 - (z - 1 / 4)) / (n : ℂ) := by
    field_simp; ring
  rw [h1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0, div_le_one hn0]
  have h2 : ‖(n : ℂ) - 1 / 4‖ = n - 1 / 4 := by
    rw [show (n : ℂ) - 1 / 4 = ((n - 1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  calc ‖(n : ℂ) - 1 / 4 - (z - 1 / 4)‖ ≤ ‖(n : ℂ) - 1 / 4‖ + ‖z - 1 / 4‖ := norm_sub_le _ _
    _ ≤ n := by rw [h2]; linarith

/-- On the transfer disk the clock variable has modulus at most `3/8`. -/
theorem norm_le_of_mem_disk {z : ℂ} (hz : z ∈ closedBall (1 / 4 : ℂ) (1 / 8)) :
    ‖z‖ ≤ 3 / 8 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  calc ‖z‖ = ‖(z - 1 / 4) + 1 / 4‖ := by ring_nf
    _ ≤ ‖z - 1 / 4‖ + ‖(1 / 4 : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 / 8 := by
      have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [this]; linarith

/-- The radial kernel has modulus at most one in the right half plane. -/
theorem norm_clockRadialKernel_le {z : ℂ} (hz : 0 ≤ z.re) {r : ℝ} (hr : 0 ≤ r) :
    ‖clockRadialKernel z r‖ ≤ 1 := by
  unfold clockRadialKernel
  have hre : 1 ≤ (1 + z * (r : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  have hn : 1 ≤ ‖1 + z * (r : ℂ)‖ := hre.trans (Complex.re_le_norm _)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hn

theorem clockRadialKernel_ne {z : ℂ} (hz : 0 ≤ z.re) {r : ℝ} (hr : 0 ≤ r) :
    1 + z * (r : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at this
  nlinarith

end Auxiliary2575

end Z6
