module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec9
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw

/-!
# Smoothed square measure comparison for the clock

The conditional theorem takes the increasing lower bound as a hypothesis. The transform assumption
gives the value of the smoothed square under the first measure, the moment bound gives the upper
bound under the second measure, and the increasing lower bound with weight one minus the label
weight gives the weighted comparison.
-/

public section

open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

universe u

namespace Z6

namespace Auxiliary681

private lemma D_bounds {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * (1 - a * x) ≤ (1 - Real.exp (-a * x)) ^ 2 / a ^ 2 ∧
    (1 - Real.exp (-a * x)) ^ 2 / a ^ 2 ≤ x ^ 2 ∧
    (1 - Real.exp (-a * x)) ^ 2 / a ^ 2 ≤ (a ^ 2)⁻¹ := by
  have ht : 0 ≤ a * x := mul_nonneg ha.le hx
  have ha2 : 0 < a ^ 2 := by positivity
  have hexp : -a * x = -(a * x) := by ring
  have hxt : x ^ 2 * a ^ 2 = (a * x) ^ 2 := by ring
  rw [hexp]
  generalize a * x = t at ht hxt ⊢
  have he0 : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hu : 1 - Real.exp (-t) ≤ t := by
    have := Real.one_sub_le_exp_neg t; linarith
  have hq : Real.exp (-t) * (1 + t + t ^ 2 / 2) ≤ 1 := by
    have h1 := Real.quadratic_le_exp_of_nonneg ht
    have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-t) * (1 + t + t ^ 2 / 2) ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_left h1 he0.le
      _ = 1 := h2
  have hlow : t - t ^ 2 / 2 ≤ 1 - Real.exp (-t) := by
    have : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
      have hqpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
      refine le_of_mul_le_mul_right ?_ hqpos
      nlinarith [sq_nonneg (t ^ 2)]
    linarith
  have hu0 : 0 ≤ 1 - Real.exp (-t) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ ha2]
    have hx' : x ^ 2 * (1 - t) * a ^ 2 = t ^ 2 * (1 - t) := by
      have : x ^ 2 * (1 - t) * a ^ 2 = (x ^ 2 * a ^ 2) * (1 - t) := by ring
      rw [this, hxt]
    rw [hx']
    by_cases h1 : t ≤ 1
    · have h0 : 0 ≤ t - t ^ 2 / 2 := by nlinarith
      have h5 : (t - t ^ 2 / 2) ^ 2 ≤ (1 - Real.exp (-t)) ^ 2 := pow_le_pow_left₀ h0 hlow 2
      nlinarith [sq_nonneg (t ^ 2)]
    · have h6 : t ^ 2 * (1 - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)
      nlinarith [sq_nonneg (1 - Real.exp (-t))]
  · rw [div_le_iff₀ ha2, hxt]
    exact pow_le_pow_left₀ hu0 hu 2
  · have : (1 - Real.exp (-t)) ^ 2 ≤ 1 := pow_le_one₀ hu0 (by linarith)
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 ha2.le) this

private lemma D_mono {a : ℝ} (ha : 0 < a) :
    Monotone (fun s : ℝ≥0 => (1 - Real.exp (-a * (s : ℝ))) ^ 2 / a ^ 2) := by
  intro s t hst
  have h : (s : ℝ) ≤ t := hst
  have h1 : Real.exp (-a * (t : ℝ)) ≤ Real.exp (-a * (s : ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-a * (s : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [s.coe_nonneg]
  have h3 : 0 ≤ 1 - Real.exp (-a * (s : ℝ)) := by linarith
  show (1 - Real.exp (-a * (s : ℝ))) ^ 2 / a ^ 2 ≤ (1 - Real.exp (-a * (t : ℝ))) ^ 2 / a ^ 2
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h3 (by linarith) 2) (by positivity)

private lemma meas_Dn {Y : Type*} [MeasurableSpace Y] (a : ℝ) (f : Y → ℝ) (hf : Measurable f) :
    Measurable (fun y => (1 - Real.exp (-a * f y)) ^ 2 / a ^ 2) := by
  have hc : Continuous (fun x : ℝ => (1 - Real.exp (-a * x)) ^ 2 / a ^ 2) := by fun_prop
  exact hc.measurable.comp hf

private lemma meas_proj_nn {k : ℕ} (i : Fin k) :
    Measurable (fun s : Fin k → ℝ≥0 => ((s i : ℝ≥0) : ℝ)) :=
  measurable_coe_nnreal_real.comp (measurable_pi_apply i)

private lemma intB {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] {F : X → ℝ}
    (hF : Measurable F) {K : ℝ} (hK : ∀ x, |F x| ≤ K) : Integrable F ρ :=
  Integrable.of_bound hF.aestronglyMeasurable K
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hK x))

private lemma int_exp {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) (g : Y → ℝ)
    (hg : Integrable g ρ) (hg1 : ∀ y, 1 ≤ g y) (f : Y → ℝ) (hf : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun y => Real.exp (-c * f y)) ρ := by
  refine hg.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul hf)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-c * f y) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [hf0 y]
  linarith [hg1 y]

private lemma int_D {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) (f : Y → ℝ) (a : ℝ)
    (h0 : Integrable (fun x => Real.exp (-(0 : ℝ) * f x)) ρ)
    (h1 : Integrable (fun x => Real.exp (-a * f x)) ρ)
    (h2 : Integrable (fun x => Real.exp (-(2 * a) * f x)) ρ) :
    ∫ x, (1 - Real.exp (-a * f x)) ^ 2 / a ^ 2 ∂ρ =
      ((∫ x, Real.exp (-(0 : ℝ) * f x) ∂ρ) - 2 * (∫ x, Real.exp (-a * f x) ∂ρ)
        + ∫ x, Real.exp (-(2 * a) * f x) ∂ρ) / a ^ 2 := by
  have hfun : (fun x => (1 - Real.exp (-a * f x)) ^ 2 / a ^ 2) = fun x =>
      (Real.exp (-(0 : ℝ) * f x) - 2 * Real.exp (-a * f x) + Real.exp (-(2 * a) * f x)) / a ^ 2 := by
    funext x
    have e2 : Real.exp (-(2 * a) * f x) = Real.exp (-a * f x) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have e0 : Real.exp (-(0 : ℝ) * f x) = 1 := by simp
    rw [e2, e0]; ring
  have h1' : Integrable (fun x => 2 * Real.exp (-a * f x)) ρ := h1.const_mul 2
  have h01 : Integrable (fun x => Real.exp (-(0 : ℝ) * f x) - 2 * Real.exp (-a * f x)) ρ :=
    h0.sub h1'
  rw [hfun, integral_div, integral_add h01 h2, integral_sub h0 h1', integral_const_mul]

private lemma x2_le {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 1 + x ^ 3 := by
  by_cases h : x ≤ 1
  · nlinarith [pow_nonneg hx 3]
  · nlinarith [sq_nonneg x]

private lemma meas_G {k : ℕ} :
    Measurable (fun s : Fin k → ℝ≥0 => 1 + ∑ i, ((s i : ℝ)) ^ 3) := by
  have : Continuous (fun s : Fin k → ℝ≥0 => 1 + ∑ i, ((s i : ℝ)) ^ 3) := by fun_prop
  exact this.measurable

private lemma G_int {k : ℕ} (π : Measure (Fin k → ℝ≥0)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h : ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ)) ^ 3) ∂π ≤ ENNReal.ofReal C₀) :
    Integrable (fun s : Fin k → ℝ≥0 => 1 + ∑ i, ((s i : ℝ)) ^ 3) π ∧
    ∫ s, (1 + ∑ i, ((s i : ℝ)) ^ 3) ∂π ≤ C₀ := by
  have hnn : 0 ≤ᵐ[π] (fun s : Fin k → ℝ≥0 => 1 + ∑ i, ((s i : ℝ)) ^ 3) :=
    Filter.Eventually.of_forall fun s => by positivity
  have hint : Integrable (fun s : Fin k → ℝ≥0 => 1 + ∑ i, ((s i : ℝ)) ^ 3) π :=
    ⟨meas_G.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn meas_G.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC₀ h

end Auxiliary681

open Auxiliary681

/-- Use the same four measure hypotheses as clk:monotone-transfer. The smoothed square is evaluated at
a positive a, and the inverse powers are real. -/
theorem clock_smoothed_square_measure_comparison_of_inputs
    (h_increasing_lower_bound : ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (k : ℕ)
      (μ ν : Measure (Ω × (Fin k → ℝ≥0))) (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν)
      (π : Measure (Fin k → ℝ≥0)) (C₀ ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (_ : ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ)) ^ 3) ∂π ≤ ENNReal.ofReal C₀)
      (_ : |(μ Set.univ).toReal - (ν Set.univ).toReal| ≤ C₀ * ε)
      (_ : ∀ (b : Ω → ℝ) (hfun : (Fin k → ℝ≥0) → ℝ), Measurable b →
        (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
        Measurable hfun → Antitone hfun → (∀ s, 0 ≤ hfun s ∧ hfun s ≤ 1) →
        (∫ p, b p.1 * hfun p.2 ∂μ) - ∫ p, b p.1 * hfun p.2 ∂ν ≤ C₀ * ε),
      (∀ b : Ω → ℝ, Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
        |(∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν| ≤ 2 * C₀ * ε) ∧
      (∀ (b : Ω → ℝ) (f : (Fin k → ℝ≥0) → ℝ) (M : ℝ), Measurable b →
        (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) → Measurable f → Monotone f → (∀ s, 0 ≤ f s ∧ f s ≤ M) →
        -(3 * C₀ * ε * M) ≤ (∫ p, b p.1 * f p.2 ∂μ) - ∫ p, b p.1 * f p.2 ∂ν))
    (k : ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C > (0 : ℝ), ∀ (Ω : Type u) [MeasurableSpace Ω],
      ∀ (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (π : Measure (Fin k → ℝ≥0)) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π) ≤ ENNReal.ofReal C₀ →
      |μ.real Set.univ - ν.real Set.univ| ≤ C₀ * ε →
      (∀ (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ),
        Measurable b → Measurable h → Antitone h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, h s ∈ Set.Icc 0 1) →
        (∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν) ≤ C₀ * ε) →
      (∀ i : Fin k,
        (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) ≤
          (∫⁻ s, ENNReal.ofReal ((s i : ℝ) ^ 2) ∂π) + ENNReal.ofReal (C₀ * ε)) →
      (∀ i : Fin k, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∀ a : ℝ, a = 0 ∨ a = a' ∨ a = 2 * a' →
        |(∫ p, Real.exp (-a * p.2 i) ∂ν) - (∫ s, Real.exp (-a * s i) ∂π)| ≤
          C₀ * ε / a' ^ 4) →
      ∀ a ∈ Set.Ioc (0 : ℝ) (1 / 4),
        let D (s : ℝ≥0) := (1 - Real.exp (-a * s)) ^ 2 / a ^ 2
        let err := C * (a + ε / a ^ 6)
        Monotone D ∧ (∀ s : ℝ≥0,
          (s : ℝ) ^ 2 * (1 - a * s) ≤ D s ∧ D s ≤ (s : ℝ) ^ 2 ∧ D s ≤ (a ^ 2)⁻¹) ∧
        ∀ i : Fin k,
          Integrable (fun s => (s i : ℝ) ^ 2) π ∧
          |(∫ p, D (p.2 i) ∂ν) - (∫ s, (s i : ℝ) ^ 2 ∂π)| ≤ err ∧
          ∀ b : Ω → ℝ, Measurable b → (∀ x, b x ∈ Set.Icc 0 1) →
            (∫ p, b p.1 * D (p.2 i) ∂μ) - (∫ p, b p.1 * D (p.2 i) ∂ν) ≤ err := by
  refine ⟨8 * C₀ + 1, by linarith, ?_⟩
  intro Ω _ μ ν _ _ π ε hε hε1 h1π h1 h2 h3 h4 a ha D err
  obtain ⟨ha0, ha4⟩ := ha
  have ha1 : a ≤ 1 := by linarith
  have ha2 : 0 < a ^ 2 := by positivity
  have ha6 : 0 < a ^ 6 := by positivity
  have hDdef : ∀ x : ℝ≥0, D x = (1 - Real.exp (-a * (x : ℝ))) ^ 2 / a ^ 2 := fun _ => rfl
  have hDm : Monotone D := D_mono ha0
  have hDb : ∀ x : ℝ≥0, (x : ℝ) ^ 2 * (1 - a * x) ≤ D x ∧ D x ≤ (x : ℝ) ^ 2 ∧
      D x ≤ (a ^ 2)⁻¹ := fun x => D_bounds ha0 x.coe_nonneg
  have hDnn : ∀ x : ℝ≥0, 0 ≤ D x := fun x => by rw [hDdef]; positivity
  obtain ⟨hGint, hGle⟩ := G_int π hC₀ h1π
  have hG2 : ∀ (s : Fin k → ℝ≥0) (i : Fin k), ((s i : ℝ)) ^ 2 ≤ 1 + ∑ j, ((s j : ℝ)) ^ 3 := by
    intro s i
    have h1 := x2_le (s i).coe_nonneg
    have h2 : ((s i : ℝ)) ^ 3 ≤ ∑ j, ((s j : ℝ)) ^ 3 :=
      Finset.single_le_sum (f := fun j => ((s j : ℝ)) ^ 3) (fun j _ => by positivity)
        (Finset.mem_univ i)
    linarith
  have hq1 : ε ≤ ε / a ^ 6 := by
    rw [le_div_iff₀ ha6]
    exact mul_le_of_le_one_right hε.le (pow_le_one₀ ha0.le ha1)
  have hq2 : ε / a ^ 2 ≤ ε / a ^ 6 :=
    div_le_div_of_nonneg_left hε.le ha6 (pow_le_pow_of_le_one ha0.le ha1 (by norm_num))
  have hq0 : 0 ≤ ε / a ^ 6 := by positivity
  refine ⟨hDm, fun s => hDb s, fun i => ?_⟩
  have hs2meas : Measurable (fun s : Fin k → ℝ≥0 => ((s i : ℝ)) ^ 2) :=
    (meas_proj_nn i).pow_const 2
  have hs2int : Integrable (fun s : Fin k → ℝ≥0 => ((s i : ℝ)) ^ 2) π := by
    refine hGint.mono' hs2meas.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hG2 s i
  have hDπmeas : Measurable (fun s : Fin k → ℝ≥0 => D (s i)) :=
    meas_Dn a _ (meas_proj_nn i)
  have hDπint : Integrable (fun s : Fin k → ℝ≥0 => D (s i)) π := by
    refine hGint.mono' hDπmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hDnn _)]
    exact ((hDb (s i)).2.1).trans (hG2 s i)
  have hDmeas : ∀ {Y : Type u} [MeasurableSpace Y] (f : Y → (Fin k → ℝ≥0)),
      Measurable f → Measurable (fun y => D (f y i)) := fun f hf =>
    meas_Dn a _ ((meas_proj_nn i).comp hf)
  have hDμint : Integrable (fun p : Ω × (Fin k → ℝ≥0) => D (p.2 i)) μ :=
    intB μ (hDmeas _ measurable_snd) (K := (a ^ 2)⁻¹) (fun p => by
      rw [abs_of_nonneg (hDnn _)]; exact (hDb _).2.2)
  have hDνint : Integrable (fun p : Ω × (Fin k → ℝ≥0) => D (p.2 i)) ν :=
    intB ν (hDmeas _ measurable_snd) (K := (a ^ 2)⁻¹) (fun p => by
      rw [abs_of_nonneg (hDnn _)]; exact (hDb _).2.2)
  -- the first measure: upper bound from the moment hypothesis
  have hμD : ∫ p, D (p.2 i) ∂μ ≤ (∫ s, ((s i : ℝ)) ^ 2 ∂π) + C₀ * ε := by
    have hnn : 0 ≤ ∫ s, ((s i : ℝ)) ^ 2 ∂π := integral_nonneg (fun s => by positivity)
    have hCe : 0 ≤ C₀ * ε := mul_nonneg hC₀ hε.le
    have e1 : ENNReal.ofReal (∫ p, D (p.2 i) ∂μ) = ∫⁻ p, ENNReal.ofReal (D (p.2 i)) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hDμint (Filter.Eventually.of_forall fun p => hDnn _)
    have e2 : ENNReal.ofReal (∫ s, ((s i : ℝ)) ^ 2 ∂π) =
        ∫⁻ s, ENNReal.ofReal (((s i : ℝ)) ^ 2) ∂π :=
      ofReal_integral_eq_lintegral_ofReal hs2int (Filter.Eventually.of_forall fun s => by positivity)
    have e3 : ENNReal.ofReal (∫ p, D (p.2 i) ∂μ) ≤
        ENNReal.ofReal ((∫ s, ((s i : ℝ)) ^ 2 ∂π) + C₀ * ε) := by
      rw [e1, ENNReal.ofReal_add hnn hCe, e2]
      calc ∫⁻ p, ENNReal.ofReal (D (p.2 i)) ∂μ
          ≤ ∫⁻ p, ENNReal.ofReal (((p.2 i : ℝ)) ^ 2) ∂μ :=
            lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hDb _).2.1
        _ ≤ _ := h3 i
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn hCe)).1 e3
  -- the π side: D versus the square
  have hA : (∫ s, ((s i : ℝ)) ^ 2 ∂π) - ∫ s, D (s i) ∂π ≤ a * C₀ := by
    have hint : Integrable (fun s : Fin k → ℝ≥0 => ((s i : ℝ)) ^ 2 - D (s i)) π :=
      hs2int.sub hDπint
    have hmono : ∫ s, (((s i : ℝ)) ^ 2 - D (s i)) ∂π ≤
        ∫ s, a * (1 + ∑ j, ((s j : ℝ)) ^ 3) ∂π := by
      refine integral_mono hint (hGint.const_mul a) (fun s => ?_)
      have h1 := (hDb (s i)).1
      have h2 : ((s i : ℝ)) ^ 3 ≤ ∑ j, ((s j : ℝ)) ^ 3 :=
        Finset.single_le_sum (f := fun j => ((s j : ℝ)) ^ 3) (fun j _ => by positivity)
          (Finset.mem_univ i)
      have h3 : 0 ≤ (s i : ℝ) := (s i).coe_nonneg
      have : ((s i : ℝ)) ^ 2 - D (s i) ≤ a * ((s i : ℝ)) ^ 3 := by nlinarith
      show _ ≤ a * (1 + ∑ j, ((s j : ℝ)) ^ 3)
      nlinarith [ha0]
    rw [integral_sub hs2int hDπint] at hmono
    rw [integral_const_mul] at hmono
    nlinarith [mul_le_mul_of_nonneg_left hGle ha0.le]
  have hA0 : 0 ≤ (∫ s, ((s i : ℝ)) ^ 2 ∂π) - ∫ s, D (s i) ∂π := by
    rw [← integral_sub hs2int hDπint]
    exact integral_nonneg (fun s => by
      show 0 ≤ ((s i : ℝ)) ^ 2 - D (s i)
      linarith [(hDb (s i)).2.1])
  -- the second measure: transform assumption
  have hνD : |(∫ p, D (p.2 i) ∂ν) - ∫ s, D (s i) ∂π| ≤ 4 * C₀ * (ε / a ^ 6) := by
    have g1 : ∀ y : Ω × (Fin k → ℝ≥0), (1 : ℝ) ≤ 1 := fun _ => le_rfl
    have fν : Measurable (fun p : Ω × (Fin k → ℝ≥0) => ((p.2 i : ℝ≥0) : ℝ)) :=
      (meas_proj_nn i).comp measurable_snd
    have fν0 : ∀ p : Ω × (Fin k → ℝ≥0), 0 ≤ ((p.2 i : ℝ≥0) : ℝ) := fun p => (p.2 i).coe_nonneg
    have fπ0 : ∀ s : Fin k → ℝ≥0, 0 ≤ ((s i : ℝ≥0) : ℝ) := fun s => (s i).coe_nonneg
    have gν : Integrable (fun _ : Ω × (Fin k → ℝ≥0) => (1 : ℝ)) ν := integrable_const 1
    have gπ1 : ∀ s : Fin k → ℝ≥0, 1 ≤ 1 + ∑ j, ((s j : ℝ)) ^ 3 := fun s => by
      have : 0 ≤ ∑ j, ((s j : ℝ)) ^ 3 := by positivity
      linarith
    have eν := int_D ν (fun p : Ω × (Fin k → ℝ≥0) => ((p.2 i : ℝ≥0) : ℝ)) a
      (int_exp ν _ gν (fun _ => le_rfl) _ fν fν0 le_rfl)
      (int_exp ν _ gν (fun _ => le_rfl) _ fν fν0 ha0.le)
      (int_exp ν _ gν (fun _ => le_rfl) _ fν fν0 (by linarith))
    have eπ := int_D π (fun s : Fin k → ℝ≥0 => ((s i : ℝ≥0) : ℝ)) a
      (int_exp π _ hGint gπ1 _ (meas_proj_nn i) fπ0 le_rfl)
      (int_exp π _ hGint gπ1 _ (meas_proj_nn i) fπ0 ha0.le)
      (int_exp π _ hGint gπ1 _ (meas_proj_nn i) fπ0 (by linarith))
    have h40 := h4 i a ⟨ha0, ha4⟩ 0 (Or.inl rfl)
    have h41 := h4 i a ⟨ha0, ha4⟩ a (Or.inr (Or.inl rfl))
    have h42 := h4 i a ⟨ha0, ha4⟩ (2 * a) (Or.inr (Or.inr rfl))
    have key : (∫ p, D (p.2 i) ∂ν) - ∫ s, D (s i) ∂π =
        ((∫ p : Ω × (Fin k → ℝ≥0), Real.exp (-(0 : ℝ) * (p.2 i : ℝ≥0)) ∂ν)
          - ∫ s : Fin k → ℝ≥0, Real.exp (-(0 : ℝ) * (s i : ℝ≥0)) ∂π
          - 2 * ((∫ p : Ω × (Fin k → ℝ≥0), Real.exp (-a * (p.2 i : ℝ≥0)) ∂ν)
            - ∫ s : Fin k → ℝ≥0, Real.exp (-a * (s i : ℝ≥0)) ∂π)
          + ((∫ p : Ω × (Fin k → ℝ≥0), Real.exp (-(2 * a) * (p.2 i : ℝ≥0)) ∂ν)
            - ∫ s : Fin k → ℝ≥0, Real.exp (-(2 * a) * (s i : ℝ≥0)) ∂π)) / a ^ 2 := by
      have eν' : ∫ p, D (p.2 i) ∂ν = _ := eν
      have eπ' : ∫ s, D (s i) ∂π = _ := eπ
      rw [eν', eπ']; ring
    rw [key, abs_div, abs_of_pos ha2]
    have b0 := abs_le.1 h40
    have b1 := abs_le.1 h41
    have b2 := abs_le.1 h42
    have hB : 4 * (C₀ * ε / a ^ 4) / a ^ 2 = 4 * C₀ * (ε / a ^ 6) := by
      have : a ≠ 0 := ha0.ne'
      field_simp
    rw [← hB]
    refine div_le_div_of_nonneg_right ?_ ha2.le
    rw [abs_le]
    constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]
  -- the weight 1 - b
  have h1' : |(μ Set.univ).toReal - (ν Set.univ).toReal| ≤ C₀ * ε := h1
  have hw : ∀ b : Ω → ℝ, Measurable b → (∀ x, b x ∈ Set.Icc (0 : ℝ) 1) →
      -(3 * C₀ * ε * (a ^ 2)⁻¹) ≤ (∫ p, (1 - b p.1) * D (p.2 i) ∂μ)
        - ∫ p, (1 - b p.1) * D (p.2 i) ∂ν := by
    intro b hb hb01
    exact (h_increasing_lower_bound Ω inferInstance k μ ν inferInstance inferInstance π C₀ ε hε hε1 h1π h1'
      (fun b h hb hb01 hh hanti hh01 => h2 b h hb hh hanti hb01 hh01)).2
      (fun ω => 1 - b ω) (fun s => D (s i)) ((a ^ 2)⁻¹) (measurable_const.sub hb)
      (fun ω => ⟨by linarith [(hb01 ω).2], by linarith [(hb01 ω).1]⟩) hDπmeas
      (fun s t hst => hDm (hst i)) (fun s => ⟨hDnn _, (hDb _).2.2⟩)
  have hCa : 0 ≤ C₀ * a := mul_nonneg hC₀ ha0.le
  have hCq1 : C₀ * ε ≤ C₀ * (ε / a ^ 6) := mul_le_mul_of_nonneg_left hq1 hC₀
  have hCq2 : C₀ * (ε / a ^ 2) ≤ C₀ * (ε / a ^ 6) := mul_le_mul_of_nonneg_left hq2 hC₀
  have hCq0 : 0 ≤ C₀ * (ε / a ^ 6) := mul_nonneg hC₀ hq0
  have hM : ε * (a ^ 2)⁻¹ = ε / a ^ 2 := by rw [div_eq_mul_inv]
  refine ⟨hs2int, ?_, ?_⟩
  · have hb := abs_le.1 hνD
    show |(∫ p, D (p.2 i) ∂ν) - ∫ s, ((s i : ℝ)) ^ 2 ∂π| ≤ (8 * C₀ + 1) * (a + ε / a ^ 6)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hC₀ hq0, hq0, ha0]
  · intro b hb hb01
    have hlin : ∀ (ρ : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure ρ],
        ∫ p, (1 - b p.1) * D (p.2 i) ∂ρ =
          (∫ p, D (p.2 i) ∂ρ) - ∫ p, b p.1 * D (p.2 i) ∂ρ := by
      intro ρ _
      have hDi : Integrable (fun p : Ω × (Fin k → ℝ≥0) => D (p.2 i)) ρ :=
        intB ρ (hDmeas _ measurable_snd) (K := (a ^ 2)⁻¹) (fun p => by
          rw [abs_of_nonneg (hDnn _)]; exact (hDb _).2.2)
      have hbD : Integrable (fun p : Ω × (Fin k → ℝ≥0) => b p.1 * D (p.2 i)) ρ :=
        intB ρ ((hb.comp measurable_fst).mul (hDmeas _ measurable_snd)) (K := (a ^ 2)⁻¹)
          (fun p => by
            rw [abs_mul, abs_of_nonneg (hDnn _), abs_of_nonneg (hb01 p.1).1]
            have := (hDb (p.2 i)).2.2
            nlinarith [(hb01 p.1).2, (hb01 p.1).1, hDnn (p.2 i)])
      rw [← integral_sub hDi hbD]
      congr 1; funext p; ring
    have hwb := hw b hb hb01
    rw [hlin μ, hlin ν] at hwb
    have hb' := abs_le.1 hνD
    show (∫ p, b p.1 * D (p.2 i) ∂μ) - ∫ p, b p.1 * D (p.2 i) ∂ν ≤ (8 * C₀ + 1) * (a + ε / a ^ 6)
    have e3 : 3 * C₀ * ε * (a ^ 2)⁻¹ = 3 * (C₀ * (ε / a ^ 2)) := by rw [mul_assoc, hM]; ring
    rw [e3] at hwb
    nlinarith [mul_nonneg hC₀ hq0, hq0, ha0]

end Z6
