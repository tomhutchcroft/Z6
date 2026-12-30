module

public import Z6.External.Harris
public import Z6.Statements.Interaction
public import Z6.Statements.Cluster
public import Z6.Statements.PercolationMeasure
public import Z6.Bridge.Law
public import Z6.Combinatorics.TreeWitnesses
import Z6.Bridge.Moments

/-!
# Sign of the deletion covariance sum

Percolation off a finite set `A` of sites is `Z6.percolationMeasure` composed with the map closing
every bond that touches `A`; Harris' inequality (`Z6.percolationMeasure_harris`) gives the sign of
each covariance, by truncation of the unbounded cluster functionals.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

/-- Configuration with every bond touching `A` closed: percolation off `A`. -/
noncomputable def closeAt (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : Bond → Bool :=
  open Classical in fun e => if ∃ a ∈ A, a ∈ e.1 then false else ω e

theorem measurable_closeAt (A : Finset (Fin 6 → ℤ)) : Measurable (closeAt A) := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  by_cases h : ∃ a ∈ A, a ∈ e.1
  · simp only [closeAt, h, ite_true]
    exact measurable_const
  · simp only [closeAt, h, ite_false]
    exact measurable_pi_apply e

theorem monotone_closeAt (A : Finset (Fin 6 → ℤ)) : Monotone (closeAt A) := by
  classical
  intro ω ω' h e
  simp only [closeAt]
  split_ifs
  · exact le_rfl
  · exact h e

/-- The attachment weight `J_A(x) = ∑_(a ∈ A) J(x - a)`. -/
noncomputable def attachWeight (L : ℕ) (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) : ℝ :=
  ∑ a ∈ A, interaction L (x - a)

/-- The covariance `Cov^A(f(K_u), |K_v|^m)` under percolation off `A`, with `f` valued in `ℝ≥0∞`
and read through `ENNReal.toReal`. -/
noncomputable def covOff (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (f : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (m : ℕ) (u v : Fin 6 → ℤ) : ℝ :=
  (∫ ω, (f (cluster (closeAt A ω) u)).toReal *
      (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m ∂percolationMeasure L β) -
    (∫ ω, (f (cluster (closeAt A ω) u)).toReal ∂percolationMeasure L β) *
      ∫ ω, (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m ∂percolationMeasure L β

private theorem eventually_min_natCast {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ∀ᶠ n : ℕ in Filter.atTop, min x n = x := by
  filter_upwards [Filter.eventually_ge_atTop ⌈x.toReal⌉₊] with n hn
  refine min_eq_left ?_
  rw [← ENNReal.ofReal_toReal hx]
  calc ENNReal.ofReal x.toReal ≤ ENNReal.ofReal n :=
        ENNReal.ofReal_le_ofReal (le_trans (Nat.le_ceil _) (by exact_mod_cast hn))
    _ = n := ENNReal.ofReal_natCast n

theorem measurable_clusterOff (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => cluster (closeAt A ω) x :=
  (Bridge.measurable_cluster x).comp (measurable_closeAt A)

theorem monotone_clusterOff (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Monotone fun ω : Bond → Bool => cluster (closeAt A ω) x := by
  intro ω ω' h y hy
  exact (isUpperSet_connection x y) (monotone_closeAt A h) hy

/-- Harris for one pair of roots, for increasing measurable `f` valued in `ℝ≥0∞` with the
finiteness of the lintegrals needed for the covariance to exist (truncation reduces to bounded
functions). -/
theorem covOff_nonneg (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (m : ℕ)
    {f : Set (Fin 6 → ℤ) → ℝ≥0∞} (hf : Monotone f) (hfm : Measurable f)
    (u v : Fin 6 → ℤ)
    (hX : ∫⁻ ω, f (cluster (closeAt A ω) u) ∂percolationMeasure L β ≠ ⊤)
    (hY : ∫⁻ ω, ((cluster (closeAt A ω) v).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β ≠ ⊤)
    (hXY : ∫⁻ ω, f (cluster (closeAt A ω) u) *
      ((cluster (closeAt A ω) v).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β ≠ ⊤) :
    0 ≤ covOff L β A f m u v := by
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure; infer_instance
  set μ := percolationMeasure L β with hμ
  set F : (Bond → Bool) → ℝ≥0∞ := fun ω => f (cluster (closeAt A ω) u) with hFd
  set E : (Bond → Bool) → ℝ≥0∞ := fun ω => ((cluster (closeAt A ω) v).encard : ℝ≥0∞) with hEd
  have hFm : Measurable F := hfm.comp (measurable_clusterOff A u)
  have hFmono : Monotone F := hf.comp (monotone_clusterOff A u)
  have hEm : Measurable E := Bridge.measurable_coe_encard.comp (measurable_clusterOff A v)
  have hEmono : Monotone E := fun ω ω' h =>
    ENat.toENNReal_le.2 (Set.encard_le_encard (monotone_clusterOff A v h))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [covOff, pow_zero, mul_one, integral_const, smul_eq_mul]
    simp
  have hEfin : ∀ᵐ ω ∂μ, E ω ≠ ⊤ :=
    (ae_lt_top (hEm.pow_const m) hY).mono fun ω h h2 => by
      rw [h2, ENNReal.top_pow hm.ne'] at h
      exact lt_irrefl _ h
  have hFfin : ∀ᵐ ω ∂μ, F ω ≠ ⊤ := (ae_lt_top hFm hX).mono fun ω h => h.ne
  have hXint : Integrable (fun ω => (F ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hX
  have hYint : Integrable (fun ω => ((E ω).toReal) ^ m) μ := by
    have := integrable_toReal_of_lintegral_ne_top (hEm.pow_const m).aemeasurable hY
    simpa only [ENNReal.toReal_pow] using this
  have hXYint : Integrable (fun ω => (F ω).toReal * ((E ω).toReal) ^ m) μ := by
    have := integrable_toReal_of_lintegral_ne_top
      (f := fun ω => F ω * E ω ^ m) (hFm.mul (hEm.pow_const m)).aemeasurable hXY
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow] using this
  set Xn : ℕ → (Bond → Bool) → ℝ := fun n ω => (min (F ω) n).toReal with hXn
  set Yn : ℕ → (Bond → Bool) → ℝ := fun n ω => ((min (E ω) n).toReal) ^ m with hYn
  have hHarris : ∀ n : ℕ, (∫ ω, Xn n ω ∂μ) * (∫ ω, Yn n ω ∂μ) ≤ ∫ ω, Xn n ω * Yn n ω ∂μ := by
    intro n
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have hXnm : Measurable (Xn n) := (hFm.min measurable_const).ennreal_toReal
    have hYnm : Measurable (Yn n) :=
      ((hEm.min measurable_const).ennreal_toReal).pow_const m
    have hXnmono : Monotone (Xn n) := fun ω ω' h =>
      ENNReal.toReal_mono (ne_top_of_le_ne_top hnt (min_le_right _ _))
        (min_le_min (hFmono h) le_rfl)
    have hYnmono : Monotone (Yn n) := fun ω ω' h =>
      pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (ne_top_of_le_ne_top hnt (min_le_right _ _)) (min_le_min (hEmono h) le_rfl)) m
    refine percolationMeasure_harris L β hXnmono hYnmono hXnm hYnm ?_ ?_
    · refine MemLp.of_bound hXnm.aestronglyMeasurable n (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have := ENNReal.toReal_mono hnt (min_le_right (F ω) n)
      simpa using this
    · refine MemLp.of_bound hYnm.aestronglyMeasurable ((n : ℝ) ^ m)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ENNReal.toReal_nonneg m)]
      refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ m
      have := ENNReal.toReal_mono hnt (min_le_right (E ω) n)
      simpa using this
  have hXn0 : ∀ n ω, 0 ≤ Xn n ω := fun n ω => ENNReal.toReal_nonneg
  have hYn0 : ∀ n ω, 0 ≤ Yn n ω := fun n ω => pow_nonneg ENNReal.toReal_nonneg m
  have hXn_le : ∀ᵐ ω ∂μ, ∀ n, Xn n ω ≤ (F ω).toReal := by
    filter_upwards [hFfin] with ω hω n
    exact ENNReal.toReal_mono hω (min_le_left _ _)
  have hYn_le : ∀ᵐ ω ∂μ, ∀ n, Yn n ω ≤ ((E ω).toReal) ^ m := by
    filter_upwards [hEfin] with ω hω n
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hω (min_le_left _ _)) m
  have hXlim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => Xn n ω) Filter.atTop
      (nhds ((F ω).toReal)) := by
    filter_upwards [hFfin] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_min_natCast hω] with n hn
    simp only [hXn, hn]
  have hYlim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => Yn n ω) Filter.atTop
      (nhds (((E ω).toReal) ^ m)) := by
    filter_upwards [hEfin] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_min_natCast hω] with n hn
    simp only [hYn, hn]
  have t1 : Filter.Tendsto (fun n => ∫ ω, Xn n ω ∂μ) Filter.atTop
      (nhds (∫ ω, (F ω).toReal ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (F ω).toReal)
      (fun n => ((hFm.min measurable_const).ennreal_toReal).aestronglyMeasurable) hXint
      (fun n => ?_) hXlim
    filter_upwards [hXn_le] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hXn0 n ω)]
    exact hω n
  have t2 : Filter.Tendsto (fun n => ∫ ω, Yn n ω ∂μ) Filter.atTop
      (nhds (∫ ω, ((E ω).toReal) ^ m ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ((E ω).toReal) ^ m)
      (fun n => (((hEm.min measurable_const).ennreal_toReal).pow_const m).aestronglyMeasurable)
      hYint (fun n => ?_) hYlim
    filter_upwards [hYn_le] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hYn0 n ω)]
    exact hω n
  have t3 : Filter.Tendsto (fun n => ∫ ω, Xn n ω * Yn n ω ∂μ) Filter.atTop
      (nhds (∫ ω, (F ω).toReal * ((E ω).toReal) ^ m ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω => (F ω).toReal * ((E ω).toReal) ^ m)
      (fun n => (((hFm.min measurable_const).ennreal_toReal).mul
        (((hEm.min measurable_const).ennreal_toReal).pow_const m)).aestronglyMeasurable)
      hXYint (fun n => ?_) ?_
    · filter_upwards [hXn_le, hYn_le] with ω hω hω'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hXn0 n ω) (hYn0 n ω))]
      exact mul_le_mul (hω n) (hω' n) (hYn0 n ω) ENNReal.toReal_nonneg
    · filter_upwards [hXlim, hYlim] with ω hω hω'
      exact hω.mul hω'
  have key := le_of_tendsto_of_tendsto (t1.mul t2) t3 (Filter.Eventually.of_forall hHarris)
  exact sub_nonneg.2 key

theorem attachWeight_nonneg (L : ℕ) (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    0 ≤ attachWeight L A x :=
  Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _

end Z6
