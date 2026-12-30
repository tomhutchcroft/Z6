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
# Lower bound for increasing tests

Reduction of the label bound and the increasing-test bound to the antitone test hypothesis.
-/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology
universe u

public section

namespace Z6

private lemma Aux2_integrable_label {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] (b : Ω → ℝ)
    (hb : Measurable b) (hb01 : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) :
    Integrable (fun p : Ω × (Fin k → ℝ≥0) => b p.1) μ := by
  refine Integrable.of_bound (C := 1) (hb.comp measurable_fst).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb01 p.1).1]; exact (hb01 p.1).2

private lemma Aux2_integrable_prod {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] (b : Ω → ℝ)
    (f : (Fin k → ℝ≥0) → ℝ) (M : ℝ) (hb : Measurable b) (hb01 : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1)
    (hf : Measurable f) (hfM : ∀ s, 0 ≤ f s ∧ f s ≤ M) :
    Integrable (fun p : Ω × (Fin k → ℝ≥0) => b p.1 * f p.2) μ := by
  refine Integrable.of_bound (C := M)
    ((hb.comp measurable_fst).mul (hf.comp measurable_snd)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb01 p.1).1 (hfM p.2).1)]
    calc b p.1 * f p.2 ≤ 1 * M := mul_le_mul (hb01 p.1).2 (hfM p.2).2 (hfM p.2).1 zero_le_one
      _ = M := one_mul M

theorem increasing_lower_bound {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (Fin k → ℝ≥0)) {C₀ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1π : ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ)) ^ 3) ∂π ≤ ENNReal.ofReal C₀)
    (h1 : |(μ Set.univ).toReal - (ν Set.univ).toReal| ≤ C₀ * ε)
    (h2 : ∀ (b : Ω → ℝ) (hfun : (Fin k → ℝ≥0) → ℝ), Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
      Measurable hfun → Antitone hfun → (∀ s, 0 ≤ hfun s ∧ hfun s ≤ 1) →
      (∫ p, b p.1 * hfun p.2 ∂μ) - ∫ p, b p.1 * hfun p.2 ∂ν ≤ C₀ * ε) :
    (∀ b : Ω → ℝ, Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
      |(∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν| ≤ 2 * C₀ * ε) ∧
    (∀ (b : Ω → ℝ) (f : (Fin k → ℝ≥0) → ℝ) (M : ℝ), Measurable b →
      (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) → Measurable f → Monotone f → (∀ s, 0 ≤ f s ∧ f s ≤ M) →
      -(3 * C₀ * ε * M) ≤ (∫ p, b p.1 * f p.2 ∂μ) - ∫ p, b p.1 * f p.2 ∂ν) := by
  have _ := And.intro hε (And.intro hε1 h1π)
  have hC : 0 ≤ C₀ * ε := (abs_nonneg _).trans h1
  have hlab : ∀ b : Ω → ℝ, Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
      |(∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν| ≤ 2 * C₀ * ε := by
    intro b hb hb01
    have hb' : Measurable (fun ω => 1 - b ω) := measurable_const.sub hb
    have hb'01 : ∀ ω, 0  ≤ 1 - b ω ∧ 1 - b ω ≤ 1 := fun ω => by
      constructor <;> linarith [(hb01 ω).1, (hb01 ω).2]
    have u := h2 b (fun _ => 1) hb hb01 measurable_const (fun _ _ _ => le_rfl)
      (fun _ => ⟨zero_le_one, le_rfl⟩)
    have l := h2 (fun ω => 1 - b ω) (fun _ => 1) hb' hb'01 measurable_const (fun _ _ _ => le_rfl)
      (fun _ => ⟨zero_le_one, le_rfl⟩)
    simp only [mul_one] at u l
    have iμ := Aux2_integrable_label μ b hb hb01
    have iν := Aux2_integrable_label ν b hb hb01
    rw [integral_sub (integrable_const _) iμ, integral_sub (integrable_const _) iν] at l
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at l
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h1]
  refine ⟨hlab, ?_⟩
  intro b f M hb hb01 hf hmono hfM
  have hM : 0 ≤ M := (hfM 0).1.trans (hfM 0).2
  rcases hM.eq_or_lt with h0 | hpos
  · subst h0
    have : ∀ s, f s = 0 := fun s => le_antisymm (hfM s).2 (hfM s).1
    simp [this]
  · set g : (Fin k → ℝ≥0) → ℝ := fun s => 1 - f s / M with hg
    have hgm : Measurable g := measurable_const.sub (hf.div_const M)
    have hga : Antitone g := fun s t hst => by
      simp only [hg]
      have := hmono hst
      have : f s / M ≤ f t / M := div_le_div_of_nonneg_right this hpos.le
      linarith
    have hg01 : ∀ s, 0 ≤ g s ∧ g s ≤ 1 := fun s => by
      simp only [hg]
      have h1' : f s / M ≤ 1 := (div_le_one hpos).mpr (hfM s).2
      have h2' : 0 ≤ f s / M := div_nonneg (hfM s).1 hpos.le
      constructor <;> linarith
    have u := h2 b g hb hb01 hgm hga hg01
    have key : ∀ (m : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure m],
        ∫ p, b p.1 * g p.2 ∂m = (∫ p, b p.1 ∂m) - (∫ p, b p.1 * f p.2 ∂m) / M := by
      intro m _
      have i1 := Aux2_integrable_label m b hb hb01
      have i2 := Aux2_integrable_prod m b f M hb hb01 hf hfM
      have : (fun p : Ω × (Fin k → ℝ≥0) => b p.1 * g p.2)
          = fun p => b p.1 - (b p.1 * f p.2) / M := by
        funext p; simp only [hg]; field_simp
      rw [this, integral_sub i1 (i2.div_const M), integral_div]
    rw [key μ, key ν] at u
    have l := (abs_le.mp (hlab b hb hb01)).1
    have e : (∫ p, b p.1 * f p.2 ∂μ) - ∫ p, b p.1 * f p.2 ∂ν
        = M * (((∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν)
          - (((∫ p, b p.1 ∂μ) - (∫ p, b p.1 * f p.2 ∂μ) / M)
            - ((∫ p, b p.1 ∂ν) - (∫ p, b p.1 * f p.2 ∂ν) / M))) := by
      field_simp; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (show _ ≤ _ from sub_le_sub l u) hpos.le]

end Z6
