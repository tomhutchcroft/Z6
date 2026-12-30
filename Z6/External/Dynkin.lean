module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw

/-!
# Finite-state Dynkin formula

The backward equation gives the zero expected increment on events in the earlier sigma-algebra.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

universe u

namespace Z6

open Set

private noncomputable def dynkinRound (n : ℕ) (t : ℝ) : ℝ :=
  (⌈t * ((n : ℝ) + 1)⌉ : ℤ) / ((n : ℝ) + 1)

private theorem dynkinRound_bounds (n : ℕ) (t : ℝ) :
    t ≤ dynkinRound n t ∧ dynkinRound n t < t + 1 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨(le_div_iff₀ hn).2 (Int.le_ceil _), (div_lt_iff₀ hn).2 ?_⟩
  calc
    (⌈t * ((n : ℝ) + 1)⌉ : ℝ) < t * ((n : ℝ) + 1) + 1 := Int.ceil_lt_add_one _
    _ = (t + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by
      rw [add_mul, div_mul_cancel₀ _ hn.ne']

private theorem dynkinRound_tendsto (t : ℝ) :
    Tendsto (fun n => dynkinRound n t) atTop (𝓝 t) := by
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (dynkinRound_bounds n t).1)]
  linarith [(dynkinRound_bounds n t).2]

private theorem dynkin_eventually_state {Ω S : Type*} {X : ℝ → Ω → S}
    (hXright : ∀ ω t, ∃ η > 0, ∀ v, t ≤ v → v < t + η → X v ω = X t ω)
    (ω : Ω) {t : ℝ} {r : ℕ → ℝ} (hr : ∀ n, t ≤ r n)
    (ht : Tendsto r atTop (𝓝 t)) : ∀ᶠ n in atTop, X (r n) ω = X t ω := by
  obtain ⟨η, hη, hX⟩ := hXright ω t
  filter_upwards [ht.eventually_lt_const (show t < t + η by linarith)] with n hn
  exact hX (r n) (hr n) hn

private theorem dynkin_measurable_process {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (X : ℝ → Ω → S) (hX : ∀ t, Measurable (X t))
    (hXright : ∀ ω t, ∃ η > 0, ∀ v, t ≤ v → v < t + η → X v ω = X t ω) :
    Measurable (fun p : ℝ × Ω => X p.1 p.2) := by
  let Xn (n : ℕ) (p : ℝ × Ω) := X (dynkinRound n p.1) p.2
  have hm (n : ℕ) : Measurable (Xn n) := by
    have hindex : Measurable (fun t : ℝ => ⌈t * ((n : ℝ) + 1)⌉) :=
      Int.measurable_ceil.comp (measurable_id.mul_const _)
    exact (measurable_from_prod_countable_right
      (f := fun p : ℤ × Ω => X ((p.1 : ℝ) / ((n : ℝ) + 1)) p.2)
      (fun j => hX ((j : ℝ) / ((n : ℝ) + 1)))).comp
        ((hindex.comp measurable_fst).prodMk measurable_snd)
  intro A hA
  have heq : (fun p : ℝ × Ω => X p.1 p.2) ⁻¹' A =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), Xn n ⁻¹' A := by
    ext p
    obtain ⟨N, hN⟩ := eventually_atTop.1 (dynkin_eventually_state hXright p.2
      (fun n => (dynkinRound_bounds n p.1).1) (dynkinRound_tendsto p.1))
    simp only [mem_preimage, mem_iUnion, mem_iInter, Xn]
    exact ⟨fun hp => ⟨N, fun n hn => hN n hn ▸ hp⟩,
      fun ⟨M, hM⟩ => hN (max N M) (le_max_left _ _) ▸ hM _ (le_max_right _ _)⟩
  rw [heq]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => hm n hA

private theorem dynkin_compact_bound {S : Type*} [Fintype S] {k : Set ℝ}
    (hk : IsCompact k) {a : ℝ → S → ℝ} (ha : ∀ x, Continuous (fun t => a t x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ k, ∀ x, ‖a t x‖ ≤ C := by
  classical
  choose C hC using fun x => hk.exists_bound_of_continuousOn (ha x).continuousOn
  refine ⟨∑ x, max 0 (C x), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro t ht x
  exact (hC x t ht).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ x)))

private theorem dynkin_integrable_finite {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → S} (hY : Measurable Y) (a : S → ℝ) :
    Integrable (fun ω => a (Y ω)) μ := by
  classical
  refine Integrable.of_bound ((measurable_of_countable a).comp hY).aestronglyMeasurable
    (∑ y, ‖a y‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (Y ω))

private theorem dynkin_integral_finite {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → S} (hY : Measurable Y) (a : S → ℝ) :
    ∫ ω, a (Y ω) ∂μ =
      ∑ y, a y * ∫ ω, (if Y ω = y then (1 : ℝ) else 0) ∂μ := by
  have hp : (fun ω => a (Y ω)) =
      (fun ω => ∑ y, a y * (if Y ω = y then (1 : ℝ) else 0)) := by
    funext ω
    simp [mul_ite, eq_comm (a := Y ω)]
  rw [hp, integral_finsetSum]
  · congr 1
    funext y
    rw [integral_const_mul]
  · intro y _
    exact dynkin_integrable_finite hY (fun x => a y * if x = y then 1 else 0)

private noncomputable def dynkinTransition {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (r : ℝ) (a : S → ℝ) (x : S) : ℝ :=
  ∑ y, NormedSpace.exp (r • Q) x y * a y

open scoped Matrix.Norms.Operator in
private theorem dynkin_exp_entry_deriv {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (s v : ℝ) (x y : S) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u - s) • Q) x y)
      ((NormedSpace.exp ((v - s) • Q) * Q) x y) v := by
  let entry : Matrix S S ℝ →L[ℝ] ℝ :=
    (show Matrix S S ℝ →ₗ[ℝ] ℝ from
      { toFun := fun A => A x y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).mkContinuous 1
          (fun A => by
            change ‖A x y‖ ≤ 1 * ‖A‖
            simpa using Matrix.norm_apply_le_linfty_opNorm A x y)
  have hE := (hasDerivAt_exp_smul_const Q (v - s)).scomp v ((hasDerivAt_id v).sub_const s)
  convert entry.hasFDerivAt.comp_hasDerivAt v hE using 1
  · rfl
  · simp only [one_smul]
    rfl

private theorem dynkin_transition_ode {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (f g : ℝ → S → ℝ) (s v : ℝ) (x : S)
    (hf : ∀ v x, HasDerivAt (fun u => f u x)
      (-(∑ y, Q x y * f v y) - g v x) v) :
    HasDerivAt (fun u => dynkinTransition Q (u - s) (f u) x)
      (-dynkinTransition Q (v - s) (g v) x) v := by
  let E := NormedSpace.exp ((v - s) • Q)
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun y _ => (dynkin_exp_entry_deriv Q s v x y).mul (hf v y))
  have hassoc : (∑ y, (E * Q) x y * f v y) =
      ∑ y, E x y * ∑ z, Q y z * f v z := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hcancel :
      (∑ y, ((E * Q) x y * f v y + E x y * (-(∑ z, Q y z * f v z) - g v y))) =
        -(∑ y, E x y * g v y) := by
    simp only [mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [hassoc]
    ring
  change HasDerivAt (fun u => ∑ y, NormedSpace.exp ((u - s) • Q) x y * f u y)
    (-(∑ y, E x y * g v y)) v
  rw [← hcancel]
  exact h

private theorem dynkin_transition_continuous {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (s : ℝ) (x : S) {a : ℝ → S → ℝ}
    (ha : ∀ y, Continuous (fun v => a v y)) :
    Continuous (fun v => dynkinTransition Q (v - s) (a v) x) := by
  unfold dynkinTransition
  refine continuous_finsetSum _ fun y _ => ?_
  exact (continuous_iff_continuousAt.2 fun v =>
    (dynkin_exp_entry_deriv Q s v x y).continuousAt).mul (ha y)

private theorem dynkin_measurable_observable {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] {X : ℝ → Ω → S}
    (hX : Measurable (fun p : ℝ × Ω => X p.1 p.2)) {a : ℝ → S → ℝ}
    (ha : ∀ x, Continuous (fun v => a v x)) :
    Measurable (fun p : ℝ × Ω => a p.1 (X p.1 p.2)) :=
  (measurable_from_prod_countable_left (f := fun p : ℝ × S => a p.1 p.2)
    (fun x => (ha x).measurable)).comp (measurable_fst.prodMk hX)

private theorem dynkin_path_intervalIntegrable {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {X : ℝ → Ω → S} {g : ℝ → S → ℝ} (hg : ∀ x, Continuous (fun v => g v x))
    (hG : Measurable (fun p : ℝ × Ω => g p.1 (X p.1 p.2))) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun v => g v (X v ω)) volume a b := by
  obtain ⟨C, _, hC⟩ := dynkin_compact_bound (k := uIcc a b) isCompact_uIcc hg
  rw [intervalIntegrable_iff, uIoc]
  refine Integrable.of_bound (hG.comp (measurable_prodMk_right (y := ω))).aestronglyMeasurable C ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
    hC v ⟨hv.1.le, hv.2⟩ (X v ω)

private theorem dynkin_integrable_source_prod {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℝ → Ω → S} {g : ℝ → S → ℝ} (hg : ∀ x, Continuous (fun v => g v x))
    (hG : Measurable (fun p : ℝ × Ω => g p.1 (X p.1 p.2))) (s t : ℝ) :
    Integrable (fun p : Ω × ℝ => g p.2 (X p.2 p.1)) (μ.prod (volume.restrict (Ioc s t))) := by
  obtain ⟨C, _, hC⟩ := dynkin_compact_bound (k := Icc s t) isCompact_Icc hg
  have hm := hG.comp measurable_swap
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).2 ?_
  exact ae_of_all _ fun ω => (ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
    hC v ⟨hv.1.le, hv.2⟩ (X v ω)

private theorem dynkin_markov_setIntegral {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℝ mΩ) (Q : Matrix S S ℝ)
    (X : ℝ → Ω → S) (hX : ∀ t, Measurable (X t))
    {s v : ℝ} {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hmarkov : ∀ y : S,
      P[fun ω => if X v ω = y then (1 : ℝ) else 0 | ℱ s] =ᵐ[P]
        fun ω => NormedSpace.exp ((v - s) • Q) (X s ω) y)
    (a : S → ℝ) :
    ∫ ω in A, a (X v ω) ∂P =
      ∑ x, (∫ ω in A, (if X s ω = x then (1 : ℝ) else 0) ∂P) *
        dynkinTransition Q (v - s) a x := by
  have hentry (y : S) :
      (∫ ω in A, (if X v ω = y then (1 : ℝ) else 0) ∂P) =
        ∫ ω in A, NormedSpace.exp ((v - s) • Q) (X s ω) y ∂P := by
    refine (setIntegral_condExp (ℱ.le s) ?_ hA).symm.trans ?_
    · exact dynkin_integrable_finite (hX v) (fun x => if x = y then 1 else 0)
    · exact integral_congr_ae ((hmarkov y).filter_mono ae_restrict_le)
  calc
    (∫ ω in A, a (X v ω) ∂P) =
        ∫ ω in A, dynkinTransition Q (v - s) a (X s ω) ∂P := by
      rw [dynkin_integral_finite (hX v) a]
      unfold dynkinTransition
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [hentry, integral_mul_const, mul_comm]
      · intro y _
        exact dynkin_integrable_finite (hX s)
          (fun x => NormedSpace.exp ((v - s) • Q) x y * a y)
    _ = _ := by
      rw [dynkin_integral_finite (hX s) (dynkinTransition Q (v - s) a)]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem dynkin_setIntegral_process {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℝ mΩ) (Q : Matrix S S ℝ)
    (X : ℝ → Ω → S) (hX : ∀ t, Measurable (X t))
    (hXmarkov : ∀ s t, 0 ≤ s → s ≤ t → ∀ y : S,
      P[fun ω => if X t ω = y then (1 : ℝ) else 0 | ℱ s] =ᵐ[P]
        fun ω => NormedSpace.exp ((t - s) • Q) (X s ω) y)
    (f g : ℝ → S → ℝ) (hg : ∀ x, Continuous (fun v => g v x))
    (hf : ∀ v x, HasDerivAt (fun u => f u x)
      (-(∑ y, Q x y * f v y) - g v x) v)
    (hG : Measurable (fun p : ℝ × Ω => g p.1 (X p.1 p.2)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, (f t (X t ω) + ∫ v in (0 : ℝ)..t, g v (X v ω)) ∂P) =
      ∫ ω in A, (f s (X s ω) + ∫ v in (0 : ℝ)..s, g v (X v ω)) ∂P := by
  let w (x : S) := ∫ ω in A, (if X s ω = x then (1 : ℝ) else 0) ∂P
  let B (a : ℝ → S → ℝ) (v : ℝ) := ∑ x, w x * dynkinTransition Q (v - s) (a v) x
  have hpush (v : ℝ) (hsv : s ≤ v) (a : ℝ → S → ℝ) :
      (∫ ω in A, a v (X v ω) ∂P) = B a v :=
    dynkin_markov_setIntegral P ℱ Q X hX hA (hXmarkov s v hs hsv) (a v)
  have hderiv (v : ℝ) : HasDerivAt (B f) (-B g v) v := by
    unfold B
    rw [← Finset.sum_neg_distrib]
    simp only [← mul_neg]
    exact HasDerivAt.fun_sum (fun x _ => (dynkin_transition_ode Q f g s v x hf).const_mul (w x))
  have hGcont : Continuous (B g) := by
    unfold B
    exact continuous_finsetSum _ fun x _ =>
      continuous_const.mul (dynkin_transition_continuous Q s x hg)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hderiv v) (hGcont.neg.intervalIntegrable s t)
  rw [intervalIntegral.integral_neg] at hFTC
  have hprod := dynkin_integrable_source_prod (P.restrict A) hg hG s t
  have hswap :
      (∫ ω in A, (∫ v in s..t, g v (X v ω)) ∂P) =
        ∫ v in s..t, B g v := by
    simp_rw [intervalIntegral.integral_of_le hst]
    rw [integral_integral_swap (f := fun ω v => g v (X v ω)) hprod]
    exact setIntegral_congr_fun measurableSet_Ioc fun v hv => hpush v hv.1.le g
  have hprim (v : ℝ) (hv : 0 ≤ v) :
      Integrable (fun ω => ∫ u in (0 : ℝ)..v, g u (X u ω)) (P.restrict A) := by
    simpa only [intervalIntegral.integral_of_le hv] using
      (dynkin_integrable_source_prod (P.restrict A) hg hG 0 v).integral_prod_left
  have hprim_step :
      (∫ ω in A, (∫ v in (0 : ℝ)..t, g v (X v ω)) ∂P) =
        (∫ ω in A, (∫ v in (0 : ℝ)..s, g v (X v ω)) ∂P) + ∫ v in s..t, B g v := by
    calc
      _ = ∫ ω in A, ((∫ v in (0 : ℝ)..s, g v (X v ω)) +
          ∫ v in s..t, g v (X v ω)) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        exact (intervalIntegral.integral_add_adjacent_intervals
          (dynkin_path_intervalIntegrable hg hG ω 0 s)
          (dynkin_path_intervalIntegrable hg hG ω s t)).symm
      _ = _ := by
        rw [integral_add (hprim s hs), hswap]
        simpa only [intervalIntegral.integral_of_le hst] using hprod.integral_prod_left
  rw [integral_add (dynkin_integrable_finite (hX t) (f t)) (hprim t (hs.trans hst)),
    integral_add (dynkin_integrable_finite (hX s) (f s)) (hprim s hs),
    hpush t hst f, hpush s le_rfl f, hprim_step]
  linarith

private theorem dynkin_discrete_stop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℕ → Ω → ℝ) (hu : ∀ i, Integrable (u i) P) (σ : Ω → ℕ) (N : ℕ)
    (hσ : ∀ ω, σ ω ≤ N) (hm : ∀ i, MeasurableSet {ω | i < σ ω})
    (hstep : ∀ i, (∫ ω in {ω | i < σ ω}, u (i + 1) ω ∂P) =
      ∫ ω in {ω | i < σ ω}, u i ω ∂P) :
    Integrable (fun ω => u (σ ω) ω) P ∧
      (∫ ω, u (σ ω) ω ∂P) = ∫ ω, u 0 ω ∂P := by
  let d (i : ℕ) : Ω → ℝ := {ω | i < σ ω}.indicator (u (i + 1) - u i)
  have htel : (fun ω => u (σ ω) ω - u 0 ω) =
      (fun ω => ∑ i ∈ Finset.range (N + 1), d i ω) := by
    have hcoe (n : ℕ) : (n : WithTop ℕ).untopA = n := rfl
    simpa [stoppedValue, d, Pi.sub_def, hcoe] using
      (stoppedValue_sub_eq_sum' (u := u) (τ := fun _ => ((0 : ℕ) : WithTop ℕ))
        (π := fun ω => (σ ω : WithTop ℕ))
        (fun ω => WithTop.coe_le_coe.2 (Nat.zero_le (σ ω)))
        (fun ω => WithTop.coe_le_coe.2 (hσ ω)))
  have huσ : (fun ω => u (σ ω) ω) =
      fun ω => u 0 ω + ∑ i ∈ Finset.range (N + 1), d i ω := by
    funext ω
    exact (sub_eq_iff_eq_add.1 (congrFun htel ω)).trans (add_comm _ _)
  have hint (i : ℕ) : Integrable (d i) P :=
    ((hu (i + 1)).sub (hu i)).indicator (hm i)
  have hsum : Integrable (fun ω => ∑ i ∈ Finset.range (N + 1), d i ω) P :=
    integrable_finsetSum _ fun i _ => hint i
  rw [huσ]
  refine ⟨(hu 0).add hsum, ?_⟩
  rw [integral_add (hu 0) hsum, integral_finsetSum _ (fun i _ => hint i)]
  have hzero (i : ℕ) : ∫ ω, d i ω ∂P = 0 := by
    dsimp only [d]
    rw [integral_indicator (hm i), integral_sub' (hu (i + 1)).integrableOn (hu i).integrableOn,
      hstep, sub_self]
  simp [hzero]

-- The Markov identity supplies the transition law, so the proof uses that

set_option linter.unusedVariables false in
/-- **Dynkin's formula for finite-state continuous-time Markov chains.** Let `X` be a chain on a
finite set `S` with rate matrix `Q` (nonnegative off-diagonal rates, rows summing to zero):
right-continuous paths, adapted to `ℱ`, and `P(X_t = y | ℱ_s) = (e^((t-s)Q))(X_s, y)` for `0 ≤ s ≤
t`. If `f` solves the backward equation with source `g`, `∂_u f(u, ·) + Q f(u, ·) = -g(u, ·)`,
with `g` continuous in time, then `f(u, X_u) + ∫_0^u g(v, X_v) dv` has zero drift and its
expectation is preserved up to every bounded stopping time `0 ≤ τ ≤ h`. -/
theorem dynkin_formula {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : Matrix S S ℝ)
    (hQoff : ∀ s s', s ≠ s' → 0 ≤ Q s s') (hQrow : ∀ s, ∑ s', Q s s' = 0)
    (X : ℝ → Ω → S) (hXadapt : ∀ t, Measurable[ℱ t] (X t))
    (hXright : ∀ ω t, ∃ η > 0, ∀ v, t ≤ v → v < t + η → X v ω = X t ω)
    (hXmarkov : ∀ s t, 0 ≤ s → s ≤ t → ∀ y : S,
      P[fun ω => if X t ω = y then (1 : ℝ) else 0 | ℱ s] =ᵐ[P]
        fun ω => NormedSpace.exp ((t - s) • Q) (X s ω) y)
    (f g : ℝ → S → ℝ) (hg : ∀ s, Continuous fun v => g v s)
    (hf : ∀ v s, HasDerivAt (fun v => f v s) (-(∑ s', Q s s' * f v s') - g v s) v)
    (τ : Ω → ℝ) (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ)) {h : ℝ}
    (hτ0 : ∀ ω, 0 ≤ τ ω) (hτh : ∀ ω, τ ω ≤ h) :
    ∫ ω, (f (τ ω) (X (τ ω) ω) + ∫ v in (0 : ℝ)..τ ω, g v (X v ω)) ∂P =
      ∫ ω, f 0 (X 0 ω) ∂P := by
  classical
  have hXm (v : ℝ) : Measurable (X v) := (hXadapt v).mono (ℱ.le v) le_rfl
  have hXjoint := dynkin_measurable_process X hXm hXright
  have hfc (x : S) : Continuous (fun v => f v x) :=
    continuous_iff_continuousAt.2 fun v => (hf v x).continuousAt
  have hG := dynkin_measurable_observable hXjoint hg
  let M (t : ℝ) (ω : Ω) := f t (X t ω) + ∫ v in (0 : ℝ)..t, g v (X v ω)
  have hMint {t : ℝ} (ht : 0 ≤ t) : Integrable (M t) P := by
    have hi := (dynkin_integrable_source_prod P hg hG 0 t).integral_prod_left
    simpa only [M, intervalIntegral.integral_of_le ht, Pi.add_def] using
      (dynkin_integrable_finite (hXm t) (f t)).add hi
  let d (n : ℕ) : ℝ := (n : ℝ) + 1
  let grid (n i : ℕ) : ℝ := i / d n
  let σ (n : ℕ) (ω : Ω) := ⌈τ ω * d n⌉₊
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hgrid0 (n i : ℕ) : 0 ≤ grid n i := div_nonneg (Nat.cast_nonneg i) (hd n).le
  have hgrid_mono (n : ℕ) : Monotone (grid n) :=
    fun _ _ hij => div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (hd n).le
  have hround (n : ℕ) (ω : Ω) : grid n (σ n ω) = dynkinRound n (τ ω) := by
    unfold grid σ dynkinRound
    rw [natCast_ceil_eq_intCast_ceil (mul_nonneg (hτ0 ω) (hd n).le)]
  have hevent (n i : ℕ) : {ω | i < σ n ω} = {ω | grid n i < τ ω} := by
    ext ω
    exact Nat.lt_ceil.trans (div_lt_iff₀ (hd n)).symm
  have heventm (n i : ℕ) : MeasurableSet[ℱ (grid n i)] {ω | i < σ n ω} := by
    rw [hevent]
    simpa only [WithTop.coe_lt_coe] using hτ.measurableSet_gt (grid n i)
  have hgrid_stop (n : ℕ) :
      Integrable (fun ω => M (grid n (σ n ω)) ω) P ∧
        (∫ ω, M (grid n (σ n ω)) ω ∂P) = ∫ ω, M 0 ω ∂P := by
    have hn := dynkin_discrete_stop P (fun i => M (grid n i)) (fun i => hMint (hgrid0 n i))
      (σ n) ⌈h * d n⌉₊
      (fun ω => Nat.ceil_mono (mul_le_mul_of_nonneg_right (hτh ω) (hd n).le))
      (fun i => ℱ.le _ _ (heventm n i))
      (fun i => dynkin_setIntegral_process P ℱ Q X hXm hXmarkov f g hg hf hG
        (hgrid0 n i) (hgrid_mono n (Nat.le_succ i)) (heventm n i))
    simpa only [grid, Nat.cast_zero, zero_div] using hn
  let H := max h 0 + 1
  obtain ⟨Cf, _, hCf⟩ := dynkin_compact_bound (k := Icc (0 : ℝ) H) isCompact_Icc hfc
  obtain ⟨Cg, hCg0, hCg⟩ := dynkin_compact_bound (k := Icc (0 : ℝ) H) isCompact_Icc hg
  have hMbound (ω : Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
      ‖M t ω‖ ≤ Cf + Cg * H := by
    have hgi : ‖(∫ v in (0 : ℝ)..t, g v (X v ω))‖ ≤ Cg * t := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (f := fun v => g v (X v ω)) (C := Cg) (fun v hv => by
          rw [uIoc_of_le ht.1] at hv
          exact hCg v ⟨hv.1.le, hv.2.trans ht.2⟩ (X v ω))
      simpa only [sub_zero, abs_of_nonneg ht.1] using hb
    exact (norm_add_le _ _).trans (add_le_add (hCf t ht (X t ω))
      (hgi.trans (mul_le_mul_of_nonneg_left ht.2 hCg0)))
  have hgrid_bound (n : ℕ) (ω : Ω) : grid n (σ n ω) ∈ Icc (0 : ℝ) H := by
    refine ⟨hgrid0 n _, ?_⟩
    rw [hround]
    refine (dynkinRound_bounds n (τ ω)).2.le.trans (add_le_add
      ((hτh ω).trans (le_max_left _ _)) ?_)
    exact (div_le_iff₀ (hd n)).2 (by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim (ω : Ω) :
      Tendsto (fun n => M (grid n (σ n ω)) ω) atTop (𝓝 (M (τ ω) ω)) := by
    have hr : Tendsto (fun n => grid n (σ n ω)) atTop (𝓝 (τ ω)) := by
      simpa only [hround] using dynkinRound_tendsto (τ ω)
    have hstate := dynkin_eventually_state hXright ω
      (fun n => (hround n ω).symm ▸ (dynkinRound_bounds n (τ ω)).1) hr
    have hf_lim : Tendsto (fun n => f (grid n (σ n ω)) (X (grid n (σ n ω)) ω))
        atTop (𝓝 (f (τ ω) (X (τ ω) ω))) :=
      ((hfc (X (τ ω) ω)).continuousAt.tendsto.comp hr).congr'
        (hstate.mono fun n hn => by dsimp [Function.comp_def]; rw [hn])
    have hprim_cont := intervalIntegral.continuous_primitive
      (dynkin_path_intervalIntegrable hg hG ω) 0
    exact hf_lim.add (hprim_cont.continuousAt.tendsto.comp hr)
  have hconv := tendsto_integral_of_dominated_convergence
    (fun _ : Ω => Cf + Cg * H) (fun n => (hgrid_stop n).1.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => hMbound ω (hgrid_bound n ω))
    (ae_of_all _ hlim)
  have hconst : (fun n => ∫ ω, M (grid n (σ n ω)) ω ∂P) =
      fun _ => ∫ ω, M 0 ω ∂P := funext fun n => (hgrid_stop n).2
  rw [hconst] at hconv
  simpa [M] using tendsto_nhds_unique hconv tendsto_const_nhds

end Z6
