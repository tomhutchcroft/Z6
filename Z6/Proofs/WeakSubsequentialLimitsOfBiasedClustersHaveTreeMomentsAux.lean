module

public import Mathlib

/-!
# Auxiliary: weak limits of laws with a uniformly bounded higher moment

A continuous function dominated by a power `a ^ j` of a continuous nonnegative function `a` has a
weak limit of integrals when the next power `a ^ (j + 1)` has uniformly bounded integrals.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Z6
namespace Auxiliary790

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Integrability and the real integral bound from a lintegral bound. -/
theorem integrable_of_lintegral_le {ν : Measure X} {g : X → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ ENNReal.ofReal C) :
    Integrable g ν ∧ ∫ x, g x ∂ν ≤ C := by
  have hmeas : AEStronglyMeasurable g ν := hg.aestronglyMeasurable
  have hint : Integrable g ν :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas (Filter.Eventually.of_forall hg0)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0) hmeas]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hC] at this

/-- The continuous cutoff equal to one up to `H` and to zero from `2 H`. -/
noncomputable def cut (H y : ℝ) : ℝ := max 0 (min 1 (2 - y / H))

theorem continuous_cut (H : ℝ) : Continuous (cut H) := by
  unfold cut
  fun_prop

theorem cut_nonneg (H y : ℝ) : 0 ≤ cut H y := le_max_left _ _

theorem cut_le_one (H y : ℝ) : cut H y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cut_eq_one {H y : ℝ} (hH : 0 < H) (hy : y ≤ H) : cut H y = 1 := by
  have : 1 ≤ 2 - y / H := by
    have : y / H ≤ 1 := (div_le_one hH).2 hy
    linarith
  simp [cut, this]

theorem cut_eq_zero {H y : ℝ} (hH : 0 < H) (hy : 2 * H ≤ y) : cut H y = 0 := by
  have : 2 ≤ y / H := by
    rw [le_div_iff₀ hH]; linarith
  have h2 : 2 - y / H ≤ 0 := by linarith
  have : min 1 (2 - y / H) ≤ 0 := (min_le_right _ _).trans h2
  simp [cut, this]

theorem pow_le_one_add_pow_succ {y : ℝ} (hy : 0 ≤ y) (j : ℕ) : y ^ j ≤ 1 + y ^ (j + 1) := by
  rcases le_total y 1 with h | h
  · have := pow_le_one₀ hy h (n := j)
    have : 0 ≤ y ^ (j + 1) := pow_nonneg hy _
    linarith
  · have := pow_le_pow_right₀ h (show j ≤ j + 1 by omega)
    linarith

/-- The truncated function as a bounded continuous function. -/
noncomputable def trunc {f : X → ℂ} (hf : Continuous f) {a : X → ℝ} (ha : Continuous a)
    (ha0 : ∀ x, 0 ≤ a x) (j : ℕ) (hfa : ∀ x, ‖f x‖ ≤ a x ^ j) {H : ℝ} (hH : 0 < H) : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((cut H (a x) : ℝ) : ℂ) * f x)
    (by have := continuous_cut H; fun_prop) ((2 * H) ^ j) (by
      intro x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cut_nonneg _ _)]
      by_cases hx : 2 * H ≤ a x
      · rw [cut_eq_zero hH hx]
        simp only [zero_mul]
        positivity
      · push Not at hx
        calc cut H (a x) * ‖f x‖ ≤ 1 * ((2 * H) ^ j) :=
              mul_le_mul (cut_le_one _ _) ((hfa x).trans (pow_le_pow_left₀ (ha0 x) hx.le j))
                (norm_nonneg _) zero_le_one
          _ = _ := one_mul _)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem trunc_apply {f : X → ℂ} (hf : Continuous f) {a : X → ℝ} (ha : Continuous a)
    (ha0 : ∀ x, 0 ≤ a x) (j : ℕ) (hfa : ∀ x, ‖f x‖ ≤ a x ^ j) {H : ℝ} (hH : 0 < H) (x : X) :
    trunc hf ha ha0 j hfa hH x = ((cut H (a x) : ℝ) : ℂ) * f x := rfl

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem norm_sub_trunc_le {f : X → ℂ} (hf : Continuous f) {a : X → ℝ} (ha : Continuous a)
    (ha0 : ∀ x, 0 ≤ a x) (j : ℕ) (hfa : ∀ x, ‖f x‖ ≤ a x ^ j) {H : ℝ} (hH : 0 < H) (x : X) :
    ‖f x - trunc hf ha ha0 j hfa hH x‖ ≤ a x ^ (j + 1) / H := by
  rw [trunc_apply]
  have hax := ha0 x
  by_cases hx : a x ≤ H
  · rw [cut_eq_one hH hx]
    simp only [Complex.ofReal_one, one_mul, sub_self, norm_zero]
    positivity
  · push Not at hx
    have e : f x - ((cut H (a x) : ℝ) : ℂ) * f x = ((1 - cut H (a x) : ℝ) : ℂ) * f x := by
      push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [cut_le_one H (a x)])]
    calc (1 - cut H (a x)) * ‖f x‖ ≤ 1 * a x ^ j :=
          mul_le_mul (by linarith [cut_nonneg H (a x)]) (hfa x) (norm_nonneg _) zero_le_one
      _ ≤ a x ^ j * (a x / H) := by
          rw [one_mul]
          have : 1 ≤ a x / H := by rw [le_div_iff₀ hH]; linarith
          nlinarith [pow_nonneg hax j]
      _ = a x ^ (j + 1) / H := by ring

/-- Weak limits of integrals of a function dominated by a power with bounded next moment. -/
theorem tendsto_integral_of_bounded_moment (μ : ℕ → ProbabilityMeasure X) {Q : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 Q)) {f : X → ℂ} (hf : Continuous f) {a : X → ℝ}
    (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x) (j : ℕ) (hfa : ∀ x, ‖f x‖ ≤ a x ^ j) {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ᶠ n in atTop,
      ∫⁻ x, ENNReal.ofReal (a x ^ (j + 1)) ∂(μ n : Measure X) ≤ ENNReal.ofReal C) :
    Integrable f (Q : Measure X) ∧
      Tendsto (fun n => ∫ x, f x ∂(μ n : Measure X)) atTop (𝓝 (∫ x, f x ∂(Q : Measure X))) := by
  have hap : Continuous fun x => a x ^ (j + 1) := ha.pow _
  have hap0 : ∀ x, 0 ≤ a x ^ (j + 1) := fun x => pow_nonneg (ha0 x) _
  -- the bound passes to the limit
  have hQ : ∫⁻ x, ENNReal.ofReal (a x ^ (j + 1)) ∂(Q : Measure X) ≤ ENNReal.ofReal C := by
    let u : ℕ → X →ᵇ ℝ := fun K => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min (a x ^ (j + 1)) K) (by fun_prop) K (by
        intro x
        rw [Real.norm_of_nonneg (le_min (hap0 x) (Nat.cast_nonneg K))]
        exact min_le_right _ _)
    have hu : ∀ K : ℕ, ∫⁻ x, ENNReal.ofReal (u K x) ∂(Q : Measure X) ≤ ENNReal.ofReal C := by
      intro K
      have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ (u K)
      have hle : ∫ x, u K x ∂(Q : Measure X) ≤ C := by
        refine le_of_tendsto hlim ?_
        filter_upwards [hC] with n hn
        obtain ⟨hint, hintle⟩ := integrable_of_lintegral_le hap hap0 hC0 hn
        refine le_trans (integral_mono ((u K).integrable _) hint fun x => ?_) hintle
        exact min_le_left _ _
      have hnn : ∀ x, 0 ≤ u K x := fun x => le_min (hap0 x) (Nat.cast_nonneg K)
      rw [← ofReal_integral_eq_lintegral_ofReal ((u K).integrable _)
        (Filter.Eventually.of_forall hnn)]
      exact ENNReal.ofReal_le_ofReal hle
    have hsup : (fun x => ENNReal.ofReal (a x ^ (j + 1))) =
        fun x => ⨆ K : ℕ, ENNReal.ofReal (u K x) := by
      funext x
      apply le_antisymm
      · refine le_iSup_of_le ⌈a x ^ (j + 1)⌉₊ ?_
        show _ ≤ ENNReal.ofReal (min _ _)
        rw [min_eq_left (Nat.le_ceil _)]
      · exact iSup_le fun K => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [hsup, lintegral_iSup]
    · exact iSup_le hu
    · intro K
      exact ENNReal.measurable_ofReal.comp (u K).continuous.measurable
    · intro K K' hKK' x
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hKK'))
  obtain ⟨hapQ, hapQle⟩ := integrable_of_lintegral_le hap hap0 hC0 hQ
  have hfint : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable (fun x => a x ^ (j + 1)) ν → Integrable f ν := by
    intro ν _ hν
    refine Integrable.mono' (integrable_const (1 : ℝ) |>.add hν) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    exact (hfa x).trans (pow_le_one_add_pow_succ (ha0 x) j)
  refine ⟨hfint (Q : Measure X) hapQ, ?_⟩
  -- truncation error
  have herr : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable (fun x => a x ^ (j + 1)) ν →
      ∫ x, a x ^ (j + 1) ∂ν ≤ C → ∀ {H : ℝ} (hH : 0 < H),
      ‖∫ x, f x ∂ν - ∫ x, trunc hf ha ha0 j hfa hH x ∂ν‖ ≤ C / H := by
    intro ν _ hν hνle H hH
    rw [← integral_sub (hfint ν hν) ((trunc hf ha ha0 j hfa hH).integrable ν)]
    refine (norm_integral_le_of_norm_le (hν.div_const H)
      (Filter.Eventually.of_forall fun x => norm_sub_trunc_le hf ha ha0 j hfa hH x)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right hνle hH.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  set H : ℝ := 4 * (C + 1) / ε with hHdef
  have hH : 0 < H := by positivity
  have hCH : C / H ≤ ε / 4 := by
    rw [div_le_iff₀ hH, hHdef]
    have : ε / 4 * (4 * (C + 1) / ε) = C + 1 := by field_simp
    rw [this]; linarith
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ |>.1 hμ
    (trunc hf ha ha0 j hfa hH)
  have hmid := (Metric.tendsto_nhds.1 hlim) (ε / 2) (by positivity)
  filter_upwards [hmid, hC] with n hn hCn
  obtain ⟨hint, hintle⟩ := integrable_of_lintegral_le hap hap0 hC0 hCn
  have e1 := herr (μ n : Measure X) hint hintle hH
  have e2 := herr (Q : Measure X) hapQ hapQle hH
  rw [dist_eq_norm] at hn ⊢
  calc ‖∫ x, f x ∂(μ n : Measure X) - ∫ x, f x ∂(Q : Measure X)‖
      = ‖(∫ x, f x ∂(μ n : Measure X) - ∫ x, trunc hf ha ha0 j hfa hH x ∂(μ n : Measure X)) +
          (∫ x, trunc hf ha ha0 j hfa hH x ∂(μ n : Measure X) -
            ∫ x, trunc hf ha ha0 j hfa hH x ∂(Q : Measure X)) -
          (∫ x, f x ∂(Q : Measure X) - ∫ x, trunc hf ha ha0 j hfa hH x ∂(Q : Measure X))‖ := by
        congr 1; ring
    _ ≤ ‖∫ x, f x ∂(μ n : Measure X) - ∫ x, trunc hf ha ha0 j hfa hH x ∂(μ n : Measure X)‖ +
          ‖∫ x, trunc hf ha ha0 j hfa hH x ∂(μ n : Measure X) -
            ∫ x, trunc hf ha ha0 j hfa hH x ∂(Q : Measure X)‖ +
          ‖∫ x, f x ∂(Q : Measure X) - ∫ x, trunc hf ha ha0 j hfa hH x ∂(Q : Measure X)‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by
        have : ‖∫ x, trunc hf ha ha0 j hfa hH x ∂(μ n : Measure X) -
            ∫ x, trunc hf ha ha0 j hfa hH x ∂(Q : Measure X)‖ < ε / 2 := hn
        linarith

end Auxiliary790
end Z6

end
