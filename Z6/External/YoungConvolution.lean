module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.Convolution.Young
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-! # Young's convolution inequality on a countable abelian group -/

public section

open MeasureTheory
open scoped ENNReal

namespace Z6

variable {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

/-- Hölder for three series with exponents `α + β + γ = 1`. -/
theorem tsum_mul_rpow_three_le (a b c : G → ℝ≥0∞) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (h : α + β + γ = 1) :
    ∑' i, a i ^ α * b i ^ β * c i ^ γ ≤
      (∑' i, a i) ^ α * (∑' i, b i) ^ β * (∑' i, c i) ^ γ := by
  have := ENNReal.lintegral_prod_norm_pow_le (μ := (Measure.count : Measure G))
    (Finset.univ : Finset (Fin 3)) (f := ![a, b, c]) (fun i _ => .of_discrete)
    (p := ![α, β, γ]) (by simpa [Fin.sum_univ_three] using h)
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.prod_univ_three, lintegral_count] using this

variable [AddCommGroup G]

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] in
/-- Total mass of a convolution of nonnegative series. -/
theorem tsum_tsum_mul_sub (A B : G → ℝ≥0∞) :
    ∑' x, ∑' y, A y * B (x - y) = (∑' y, A y) * ∑' x, B x := by
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg _ ((Equiv.subRight y).tsum_eq B)

/-- Pointwise algebra for the three-factor splitting. -/
theorem mul_eq_rpow_split (u v : ℝ≥0∞) {p q α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hu : p * (α + β) = 1) (hv : q * (α + γ) = 1) :
    u * v = (u ^ p * v ^ q) ^ α * (u ^ p) ^ β * (v ^ q) ^ γ := by
  have hp : 0 ≤ p := by
    by_contra hneg
    have : p * (α + β) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hq : 0 ≤ q := by
    by_contra hneg
    have : q * (α + γ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ hα, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  calc u * v = u ^ (p * (α + β)) * v ^ (q * (α + γ)) := by simp [hu, hv]
    _ = _ := by
      rw [mul_add, mul_add, ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      ring

/-- **Young's inequality** for nonnegative series with finite real exponents. -/
theorem young_tsum_le {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (h : 1 / p + 1 / q = 1 + 1 / r) (F H : G → ℝ≥0∞) :
    (∑' x, (∑' y, F y * H (x - y)) ^ r) ^ (1 / r) ≤
      (∑' x, F x ^ p) ^ (1 / p) * (∑' x, H x ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hq1 : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
  have hr1 : 0 < 1 / r := by positivity
  have hβ : 0 ≤ 1 / p - 1 / r := by linarith
  have hγ : 0 ≤ 1 / q - 1 / r := by linarith
  have hα : 0 ≤ 1 / r := hr1.le
  set SF := ∑' x, F x ^ p with hSF
  set SH := ∑' x, H x ^ q with hSH
  have hpt : ∀ x, (∑' y, F y * H (x - y)) ^ r ≤
      (∑' y, F y ^ p * H (x - y) ^ q) * SF ^ ((1 / p - 1 / r) * r) *
        SH ^ ((1 / q - 1 / r) * r) := by
    intro x
    have h3 := tsum_mul_rpow_three_le (fun y => F y ^ p * H (x - y) ^ q) (fun y => F y ^ p)
      (fun y => H (x - y) ^ q) hα hβ hγ (by linarith)
    have hsub : ∑' y, H (x - y) ^ q = SH := by
      rw [hSH]; exact (Equiv.subLeft x).tsum_eq (fun y => H y ^ q)
    have h4 : ∑' y, F y * H (x - y) ≤ (∑' y, F y ^ p * H (x - y) ^ q) ^ (1 / r) *
        SF ^ (1 / p - 1 / r) * SH ^ (1 / q - 1 / r) := by
      calc ∑' y, F y * H (x - y)
          = ∑' y, (F y ^ p * H (x - y) ^ q) ^ (1 / r) * (F y ^ p) ^ (1 / p - 1 / r) *
              (H (x - y) ^ q) ^ (1 / q - 1 / r) := by
            refine tsum_congr fun y => mul_eq_rpow_split _ _ hα hβ hγ ?_ ?_
            · field_simp; ring
            · field_simp; ring
        _ ≤ _ := by rw [← hsub]; exact h3
    calc (∑' y, F y * H (x - y)) ^ r
        ≤ ((∑' y, F y ^ p * H (x - y) ^ q) ^ (1 / r) * SF ^ (1 / p - 1 / r) *
            SH ^ (1 / q - 1 / r)) ^ r := ENNReal.rpow_le_rpow h4 hr0.le
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
          ENNReal.rpow_one]
  have hsum : ∑' x, (∑' y, F y * H (x - y)) ^ r ≤
      SF ^ (1 + (1 / p - 1 / r) * r) * SH ^ (1 + (1 / q - 1 / r) * r) := by
    calc ∑' x, (∑' y, F y * H (x - y)) ^ r
        ≤ ∑' x, (∑' y, F y ^ p * H (x - y) ^ q) * SF ^ ((1 / p - 1 / r) * r) *
            SH ^ ((1 / q - 1 / r) * r) := tsum_le_tsum hpt
      _ = SF * SH * SF ^ ((1 / p - 1 / r) * r) * SH ^ ((1 / q - 1 / r) * r) := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
          tsum_tsum_mul_sub (fun y => F y ^ p) (fun y => H y ^ q)]
      _ = _ := by
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by nlinarith),
          ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by nlinarith), ENNReal.rpow_one,
          ENNReal.rpow_one]
        ring
  calc (∑' x, (∑' y, F y * H (x - y)) ^ r) ^ (1 / r)
      ≤ (SF ^ (1 + (1 / p - 1 / r) * r) * SH ^ (1 + (1 / q - 1 / r) * r)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hsum hr1.le
    _ = SF ^ (1 / p) * SH ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2 <;> field_simp <;> linarith

section Norms

variable {𝕜 : Type*} [NormedField 𝕜]

omit [AddCommGroup G] in
/-- The counting-measure `L^q` seminorm is invariant under a bijection of the index type. -/
theorem eLpNorm_count_comp_equiv (e : G ≃ G) (g : G → 𝕜) (q : ℝ≥0∞) :
    eLpNorm (fun y => g (e y)) q Measure.count = eLpNorm g q Measure.count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eLpNorm_exponent_zero, eLpNorm_exponent_zero]
    all_goals exact AEStronglyMeasurable.of_discrete
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    exact e.iSup_comp (g := fun i => ‖g i‖ₑ)
  · rw [eLpNorm_count_eq_tsum hq0 hqt, eLpNorm_count_eq_tsum hq0 hqt]
    congr 1
    exact e.tsum_eq (fun i => ‖g i‖ₑ ^ q.toReal)

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] in
/-- The convolution `x ↦ ∑ y, f y * g (x - y)` is bounded in the enorm by the convolution of
the enorms. -/
theorem eNorm_tsum_mul_sub_le (f g : G → 𝕜) (x : G) :
    ‖∑' y, f y * g (x - y)‖ₑ ≤ ∑' y, ‖f y‖ₑ * ‖g (x - y)‖ₑ :=
  eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun _ => (eNorm_mul _ _).le)

/-- **Young's inequality, endpoint `r = ∞`**: Hölder for the convolution. -/
theorem eLpNorm_top_convolution_le {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (f g : G → 𝕜) :
    eLpNorm (fun x => ∑' y, f y * g (x - y)) ∞ Measure.count ≤
      eLpNorm f p Measure.count * eLpNorm g q Measure.count := by
  rw [eLpNorm_count_top]
  refine iSup_le fun x => (eNorm_tsum_mul_sub_le f g x).trans ?_
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ := (Measure.count : Measure G))
    (p := p) (q := q) (r := 1) (fun a b : 𝕜 => a * b) 1 (f := f) (g := fun y => g (x - y))
    (fun _ _ => AEStronglyMeasurable.of_discrete) .of_discrete .of_discrete
    (Filter.Eventually.of_forall fun y => by simp [eNorm_mul])
  have e2 := eLpNorm_count_comp_equiv (Equiv.subLeft x) g q
  simp only [Equiv.subLeft_apply] at e2
  rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count, one_mul, e2] at h
  simpa [eNorm_mul] using h

/-- **Young's convolution inequality** on a countable abelian group, with counting measure and all
exponents in `[1, ∞]`.

For `1 ≤ p, q ≤ ∞` (then `1 ≤ r` follows) with `1 + 1/r = 1/p + 1/q` and any functions `f g` into
a normed field (in particular `ℝ` and `ℂ`), `‖f * g‖_r ≤ ‖f‖_p ‖g‖_q`, where `(f * g) x = ∑ y, f y
* g (x - y)`. No summability is assumed: a non-summable convolution value is `0` by the `tsum`
convention and the bound goes through the enorm. -/
theorem eLpNorm_convolution_le {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (h : 1 + r⁻¹ = p⁻¹ + q⁻¹) (f g : G → 𝕜) :
    eLpNorm (fun x => ∑' y, f y * g (x - y)) r Measure.count ≤
      eLpNorm f p Measure.count * eLpNorm g q Measure.count := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · have hc : p.HolderConjugate q := ENNReal.holderConjugate_iff.2 (by simpa using h.symm)
    exact eLpNorm_top_convolution_le f g
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hrinv : 0 < r⁻¹ := ENNReal.inv_pos.2 hrt
  have hp1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp
  have hq1 : q⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hq
  have hpt : p ≠ ∞ := by
    rintro rfl
    simp only [ENNReal.inv_top, zero_add] at h
    exact absurd hq1 (not_le.2 (h ▸ ENNReal.lt_add_right ENNReal.one_ne_top hrinv.ne'))
  have hqt : q ≠ ∞ := by
    rintro rfl
    simp only [ENNReal.inv_top, add_zero] at h
    exact absurd hp1 (not_le.2 (h ▸ ENNReal.lt_add_right ENNReal.one_ne_top hrinv.ne'))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hQ : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
  have hR : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
  have hreal : 1 / p.toReal + 1 / q.toReal = 1 + 1 / r.toReal := by
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.2 hr0),
      ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hq0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
    simp only [one_div]
    linarith
  rw [eLpNorm_count_eq_tsum hr0 hrt, eLpNorm_count_eq_tsum hp0 hpt, eLpNorm_count_eq_tsum hq0 hqt]
  refine le_trans ?_ (young_tsum_le hP hQ hR hreal (fun y => ‖f y‖ₑ) (fun y => ‖g y‖ₑ))
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun x => ?_) (by positivity)
  exact ENNReal.rpow_le_rpow (eNorm_tsum_mul_sub_le f g x) (by positivity)

end Norms

section Torus

open scoped Convolution

end Torus

end Z6
