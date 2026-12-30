module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Foundations.TwoPoint
import Z6.Foundations.ContinuumIntegrals
import Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux
import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux

/-! # Filtered finite coefficients: filtering the model through the continuum integral -/

public section

open Classical MeasureTheory Filter Set
open scoped Topology

namespace Z6

namespace Auxiliary2574

/-- Cauchy constant for the radius `1/16`. -/
private noncomputable def Dn (n : ℕ) : ℝ := n.factorial / (1 / 16 : ℝ) ^ n

/-- Iterated derivatives exist on `I` with Cauchy bounds `Dn n * B`. -/
private def Regular (I : Set ℝ) (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ I, DifferentiableAt ℝ (iteratedDeriv n f) x ∧
    ‖iteratedDeriv n f x‖ ≤ Dn n * B

private theorem regular_lift {I : Set ℝ} {f : ℝ → ℝ} (F : ℂ → ℂ) {M : ℝ}
    (he : ∀ y : ℝ, f y = (F y).re)
    (hd : ∀ x ∈ I, ∀ z ∈ Metric.closedBall (x : ℂ) (1 / 16),
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ M) : Regular I f M := by
  intro n x hx
  have ha : DifferentiableOn ℂ F (Metric.closedBall (x : ℂ) (1 / 16)) :=
    fun z hz => (hd x hx z hz).1.differentiableWithinAt
  have hf := ha.analyticAt (Metric.closedBall_mem_nhds (x : ℂ) (by norm_num))
  constructor
  · have hc : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) f x :=
      hf.contDiffAt.real_of_complex.congr_of_eventuallyEq (Eventually.of_forall he)
    have hh := (contDiffWithinAt_univ.mpr hc).differentiableWithinAt_iteratedDerivWithin
      (m := n) (by exact_mod_cast Nat.lt_succ_self n) (by simp)
    simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using hh
  · rw [Auxiliary706.real_iter he hf]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (by norm_num : (0 : ℝ) < 1 / 16) (by
        apply DifferentiableOn.diffContOnCl
        rwa [closure_ball _ (by norm_num)])
      (fun z hz => (hd x hx z (Metric.sphere_subset_closedBall hz)).2)
    refine h.trans (le_of_eq ?_)
    unfold Dn
    ring

private theorem Regular.smooth {I : Set ℝ} {f : ℝ → ℝ} {B x : ℝ}
    (h : Regular I f B) (ho : IsOpen I) (hx : x ∈ I) (n : ℕ) :
    ContDiffAt ℝ n f x := by
  suffices ContDiffOn ℝ (n : ℕ∞) f I from this.contDiffAt (ho.mem_nhds hx)
  apply contDiffOn_of_differentiableOn_deriv
  intro k _
  exact (show DifferentiableOn ℝ (iteratedDeriv k f) I from
    fun y hy => (h k y hy).1.differentiableWithinAt).congr (iteratedDerivWithin_of_isOpen ho)

private theorem integral_regular {α : Type} [MeasurableSpace α] {μ : Measure α}
    {I : Set ℝ} (ho : IsOpen I) (F : α → ℝ → ℝ) {B : α → ℝ}
    (hB : Integrable B μ) (h : ∀ᵐ a ∂μ, Regular I (F a) (B a))
    (hm : ∀ x ∈ I, AEStronglyMeasurable (fun a => F a x) μ) :
    Regular I (fun x => ∫ a, F a x ∂μ) (∫ a, B a ∂μ) ∧
    ∀ n : ℕ, ∀ x ∈ I, Integrable (fun a => iteratedDeriv n (F a) x) μ ∧
      iteratedDeriv n (fun x => ∫ a, F a x ∂μ) x = ∫ a, iteratedDeriv n (F a) x ∂μ := by
  let G := fun (n : ℕ) x a => iteratedDeriv n (F a) x
  have meas (n : ℕ) (x : ℝ) (hx : x ∈ I) : AEStronglyMeasurable (G n x) μ := by
    induction n generalizing x with
    | zero => simpa [G] using hm x hx
    | succ n ih =>
      let U (y : ℝ) := if y ∈ I then G n y else G n x
      have hu (y : ℝ) : AEStronglyMeasurable (U y) μ := by
        unfold U
        split
        · exact ih _ (by assumption)
        · exact ih _ hx
      refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] x)
        (f := fun y a => (y - x)⁻¹ * (U y a - G n x a))
        (fun y => ((hu y).sub (ih x hx)).const_mul _) ?_
      filter_upwards [h] with a ha
      simp only [G, iteratedDeriv_succ]
      apply (ha n x hx).1.hasDerivAt.tendsto_slope.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
      simp only [slope_def_field, U, ite_eq_left hy, G, div_eq_inv_mul]
  have bd (n : ℕ) : ∀ᵐ a ∂μ, ∀ x ∈ I, ‖G n x a‖ ≤ Dn n * B a :=
    h.mono fun _ ha x hx => (ha n x hx).2
  have hi (n : ℕ) x hx : Integrable (G n x) μ :=
    (hB.const_mul _).mono' (meas n x hx) ((bd n).mono fun _ ha => ha x hx)
  have hd (n : ℕ) x (hx : x ∈ I) : HasDerivAt (fun y => ∫ a, G n y a ∂μ)
      (∫ a, G (n+1) x a ∂μ) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G n) (F' := G (n+1))
      (ho.mem_nhds hx) (Filter.eventually_of_mem (ho.mem_nhds hx) (meas n))
      (hi n x hx) (meas _ x hx) (bd _) (hB.const_mul _) ?_).2
    filter_upwards [h] with a ha
    intro y hy
    simpa only [G, iteratedDeriv_succ] using (ha n y hy).1.hasDerivAt
  have eqn (n : ℕ) : EqOn (iteratedDeriv n (fun y => ∫ a, F a y ∂μ))
      (fun y => ∫ a, G n y a ∂μ) I := by
    induction n with
    | zero => simp [G, EqOn]
    | succ n ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      exact ((hd n x hx).congr_of_eventuallyEq (ih.eventuallyEq_of_mem (ho.mem_nhds hx))).deriv
  refine ⟨?_, fun n x hx => ⟨hi n x hx, eqn n hx⟩⟩
  intro n x hx
  refine ⟨((hd n x hx).congr_of_eventuallyEq
    ((eqn n).eventuallyEq_of_mem (ho.mem_nhds hx))).differentiableAt, ?_⟩
  rw [eqn n hx, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hB.const_mul _) ((bd n).mono fun _ ha => ha x hx)

theorem profilePsi_pos (w : EuclideanSpace ℝ (Fin 6)) : 0 < profilePsi w := by
  unfold profilePsi
  positivity

theorem profilePsi_le_one (w : EuclideanSpace ℝ (Fin 6)) : profilePsi w ≤ 1 := by
  unfold profilePsi
  rw [div_le_one (by positivity)]
  have : 0 ≤ ‖w‖ ^ 2 / 12 := by positivity
  linarith

theorem continuous_profilePsi : Continuous profilePsi := by
  unfold profilePsi
  exact continuous_const.div (by fun_prop) fun w => by positivity

theorem integrable_profilePsi_pow (N : ℕ) (hN : 3 < N) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 6) => profilePsi w ^ N) omegaMeasure := by
  have := (continuum_integrals.1 (N : ℝ) (by exact_mod_cast hN)).1
  simp only [Real.rpow_natCast] at this
  exact this.smul_measure ENNReal.ofReal_ne_top

/-- The radial kernel has modulus at most one for clock parameters with nonnegative real part
and nonnegative radius. -/
theorem clockRadialKernel_bound {z : ℂ} (hz : 0 ≤ z.re) {r : ℝ} (hr : 0 ≤ r) :
    1 + z * (r : ℂ) ≠ 0 ∧ ‖clockRadialKernel z r‖ ≤ 1 := by
  have hre : 1 ≤ (1 + z * (r : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  have hn : 1 ≤ ‖1 + z * (r : ℂ)‖ := hre.trans (Complex.re_le_norm _)
  refine ⟨fun h0 => by rw [h0, norm_zero] at hn; linarith, ?_⟩
  rw [clockRadialKernel, norm_inv]
  exact inv_le_one_of_one_le₀ hn

/-- Filtering the model through the continuum integral: if every continuum model coefficient agrees
near one quarter with a polynomial of degree below `m` plus the real part of a finite combination
of cycle densities of rank at least four, with polynomial coefficients bounded on the disk, then
the integrated filtered model is the filter of the integrated densities, which is smooth at one
quarter. -/
theorem model_filter_swap {t : ℕ} (k d : Fin t → ℕ) (hk : ∀ j, 2 ≤ k j)
    (W : Fin t → ℝ → ℝ) (hWc : ∀ j, Continuous (W j)) {M : ℝ}
    (hW : ∀ j, ∀ r ∈ Set.Icc (0 : ℝ) 1, |W j r| ≤ M)
    (P : Fin t → Polynomial ℂ) {B : ℝ}
    (hP : ∀ j z, z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8) → ‖(P j).eval z‖ ≤ B)
    (m : ℕ) (mod : EuclideanSpace ℝ (Fin 6) → ℝ → ℝ)
    (Qm : EuclideanSpace ℝ (Fin 6) → Polynomial ℝ) (hQm : ∀ w, (Qm w).natDegree < m)
    (hmod : ∀ w, ∀ x ∈ Set.Ioo (3 / 16 : ℝ) (5 / 16), mod w x = (Qm w).eval x +
      (∑ j, (P j).eval (x : ℂ) * (((profilePsi w ^ (2 * k j) * W j (profilePsi w) : ℝ) : ℂ) *
        clockRadialKernel (x : ℂ) (profilePsi w) ^ d j)).re) :
    ContDiffAt ℝ m (fun x : ℝ => (∑ j, (P j).eval (x : ℂ) *
      ∫ w, ((profilePsi w ^ (2 * k j) * W j (profilePsi w) : ℝ) : ℂ) *
        clockRadialKernel (x : ℂ) (profilePsi w) ^ d j ∂omegaMeasure).re) (1 / 4) ∧
    ∫ w, clockFilter m (mod w) ∂omegaMeasure = clockFilter m (fun x : ℝ =>
      (∑ j, (P j).eval (x : ℂ) *
        ∫ w, ((profilePsi w ^ (2 * k j) * W j (profilePsi w) : ℝ) : ℂ) *
          clockRadialKernel (x : ℂ) (profilePsi w) ^ d j ∂omegaMeasure).re) := by
  set J := Set.Ioo (3 / 16 : ℝ) (5 / 16) with hJ
  have hJo : IsOpen J := isOpen_Ioo
  have hq : (1 / 4 : ℝ) ∈ J := by rw [hJ]; constructor <;> norm_num
  set dens : Fin t → ℂ → EuclideanSpace ℝ (Fin 6) → ℂ := fun j z w =>
    ((profilePsi w ^ (2 * k j) * W j (profilePsi w) : ℝ) : ℂ) *
      clockRadialKernel z (profilePsi w) ^ d j with hdens
  set Fw : EuclideanSpace ℝ (Fin 6) → ℂ → ℂ := fun w z => ∑ j, (P j).eval z * dens j z w
    with hFw
  set f : EuclideanSpace ℝ (Fin 6) → ℝ → ℝ := fun w x => (Fw w x).re with hf
  set K0 : ℝ := ∑ _j : Fin t, |B| * |M| with hK0
  have hdensb : ∀ j (z : ℂ), 0 ≤ z.re → ∀ w, ‖dens j z w‖ ≤ |M| * profilePsi w ^ 4 := by
    intro j z hz w
    have hψ0 := profilePsi_pos w
    have hψ1 := profilePsi_le_one w
    have h1 : |profilePsi w ^ (2 * k j) * W j (profilePsi w)| ≤ profilePsi w ^ 4 * |M| := by
      rw [abs_mul, abs_pow, abs_of_pos hψ0]
      exact mul_le_mul (pow_le_pow_of_le_one hψ0.le hψ1 (by have := hk j; omega))
        ((hW j _ ⟨hψ0.le, hψ1⟩).trans (le_abs_self M)) (abs_nonneg _) (by positivity)
    have h2 : ‖clockRadialKernel z (profilePsi w)‖ ^ d j ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (clockRadialKernel_bound hz hψ0.le).2
    simp only [hdens]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (profilePsi w ^ 4 * |M|) * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hFwb : ∀ w (z : ℂ), 0 ≤ z.re → z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8) →
      ‖Fw w z‖ ≤ K0 * profilePsi w ^ 4 := by
    intro w z hz hzD
    simp only [hFw, hK0, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    calc ‖(P j).eval z‖ * ‖dens j z w‖ ≤ |B| * (|M| * profilePsi w ^ 4) :=
          mul_le_mul ((hP j z hzD).trans (le_abs_self B)) (hdensb j z hz w) (norm_nonneg _)
            (abs_nonneg _)
      _ = _ := by ring
  have hdiff : ∀ w (z : ℂ), 0 ≤ z.re → DifferentiableAt ℂ (Fw w) z := by
    intro w z hz
    have hne := (clockRadialKernel_bound hz (profilePsi_pos w).le).1
    simp only [hFw, hdens, clockRadialKernel]
    fun_prop (disch := exact hne)
  have hball : ∀ x ∈ J, ∀ z ∈ Metric.closedBall (x : ℂ) (1 / 16),
      0 ≤ z.re ∧ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8) := by
    intro x hx z hz
    rw [hJ, Set.mem_Ioo] at hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre := (Complex.abs_re_le_norm (z - x)).trans hz
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    refine ⟨by linarith [(abs_le.1 hre).1], ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hx4 : ‖((x : ℂ) - 1 / 4)‖ ≤ 1 / 16 := by
      rw [show ((x : ℂ) - 1 / 4) = ((x - 1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    calc ‖z - 1 / 4‖ = ‖(z - x) + ((x : ℂ) - 1 / 4)‖ := by ring_nf
      _ ≤ ‖z - x‖ + ‖((x : ℂ) - 1 / 4)‖ := norm_add_le _ _
      _ ≤ 1 / 16 + 1 / 16 := add_le_add hz hx4
      _ = 1 / 8 := by norm_num
  have hRegw : ∀ w, Regular J (f w) (K0 * profilePsi w ^ 4) := by
    intro w
    refine regular_lift (Fw w) (fun y => rfl) fun x hx z hz => ?_
    obtain ⟨hz0, hzD⟩ := hball x hx z hz
    exact ⟨hdiff w z hz0, hFwb w z hz0 hzD⟩
  have hcont : ∀ j (x : ℝ), 0 ≤ x → Continuous (dens j (x : ℂ)) := by
    intro j x hx
    have hne : ∀ w : EuclideanSpace ℝ (Fin 6), 1 + (x : ℂ) * ((profilePsi w : ℝ) : ℂ) ≠ 0 :=
      fun w => (clockRadialKernel_bound (by simpa using hx) (profilePsi_pos w).le).1
    have hψ := continuous_profilePsi
    have hWj := (hWc j).comp hψ
    simp only [hdens, clockRadialKernel]
    refine Continuous.mul (Complex.continuous_ofReal.comp ((hψ.pow _).mul hWj)) ?_
    exact ((continuous_const.add (continuous_const.mul
      (Complex.continuous_ofReal.comp hψ))).inv₀ hne).pow _
  have hdensi : ∀ j (x : ℝ), x ∈ J → Integrable (dens j (x : ℂ)) omegaMeasure := by
    intro j x hx
    rw [hJ, Set.mem_Ioo] at hx
    refine ((integrable_profilePsi_pow 4 (by norm_num)).const_mul |M|).mono'
      (hcont j x (by linarith)).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    exact hdensb j _ (by simp; linarith) w
  have hFwi : ∀ x ∈ J, Integrable (fun w => Fw w x) omegaMeasure := by
    intro x hx
    simp only [hFw]
    exact integrable_finsetSum _ fun j _ => (hdensi j x hx).const_mul _
  have hm : ∀ x ∈ J, AEStronglyMeasurable (fun w => f w x) omegaMeasure :=
    fun x hx => (hFwi x hx).aestronglyMeasurable.re
  obtain ⟨hreg, hder⟩ := integral_regular hJo f
    ((integrable_profilePsi_pow 4 (by norm_num)).const_mul K0)
    (Eventually.of_forall hRegw) hm
  set G0 : ℝ → ℝ := fun x => ∫ w, f w x ∂omegaMeasure with hG0
  have hG0c : ContDiffAt ℝ m G0 (1 / 4) := hreg.smooth hJo hq m
  have hfw : ∀ w, ContDiffAt ℝ m (f w) (1 / 4) := fun w => (hRegw w).smooth hJo hq m
  have hfilt : ∀ w, clockFilter m (mod w) = clockFilter m (f w) := by
    intro w
    have hev : mod w =ᶠ[𝓝 (1 / 4 : ℝ)] fun x => (Qm w).eval x + f w x :=
      Filter.eventually_of_mem (hJo.mem_nhds hq) fun x hx => hmod w x hx
    have hQc : ContDiffAt ℝ m (fun x : ℝ => (Qm w).eval x) (1 / 4) :=
      by
        have h := (Polynomial.contDiff_aeval (𝕜 := ℝ) (Qm w) m).contDiffAt (x := 1 / 4)
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
          Polynomial.map_id] at h
        exact h
    simp only [clockFilter]
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_add hQc (hfw w), iteratedDeriv_eval,
      Polynomial.iterate_derivative_eq_zero (hQm w)]
    simp
  have hGev : (fun x : ℝ => (∑ j, (P j).eval (x : ℂ) *
      ∫ w, ((profilePsi w ^ (2 * k j) * W j (profilePsi w) : ℝ) : ℂ) *
        clockRadialKernel (x : ℂ) (profilePsi w) ^ d j ∂omegaMeasure).re) =ᶠ[𝓝 (1 / 4 : ℝ)]
      G0 := by
    refine Filter.eventually_of_mem (hJo.mem_nhds hq) fun x hx => ?_
    have hre : ∫ w, (Fw w (x : ℂ)).re ∂omegaMeasure = (∫ w, Fw w (x : ℂ) ∂omegaMeasure).re := by
      exact integral_re (hFwi x hx)
    simp only [hG0, hf]
    rw [hre]
    simp only [hFw]
    rw [integral_finsetSum _ fun j _ => (hdensi j x hx).const_mul _]
    simp only [integral_const_mul, hdens]
  refine ⟨hG0c.congr_of_eventuallyEq hGev, ?_⟩
  simp only [hfilt]
  simp only [clockFilter, smul_eq_mul]
  rw [hGev.iteratedDeriv_eq, integral_const_mul, (hder m _ hq).2]

end Auxiliary2574

end Z6
