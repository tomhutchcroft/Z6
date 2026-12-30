module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Basic
import PercLib.Probability.MomentDeterminacy
import PercLib.Probability.RandomMeasure.MomentDeterminacy

/-!
# Moment determinacy under a finite moment generating function

A finite measure on `ℝ^r` (modelled as `ι → ℝ` with `ι` finite) such that `exp (t ‖x‖)` is
integrable for some `t > 0` is determined by its mixed moments `∫ ∏ i, x i ^ k i`.

Proved from PercLib's directional moment determinacy
(`MeasureTheory.Measure.ext_of_forall_dual_moment_eq_of_mgf_near_zero`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Z6

namespace MomentDeterminacy

variable {ι : Type*} [Fintype ι]

private lemma integrable_monomial {η : Measure (ι → ℝ)} {t : ℝ} (ht : 0 < t)
    (h : Integrable (fun x : ι → ℝ => Real.exp (t * ‖x‖)) η) (k : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ i, x i ^ k i) η := by
  refine Integrable.mono' (h.const_mul (((∑ i, k i).factorial : ℝ) / t ^ (∑ i, k i)))
    (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 : ‖∏ i, x i ^ k i‖ ≤ ‖x‖ ^ (∑ i, k i) := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
  refine h1.trans ?_
  have := PercLib.Probability.abs_pow_le_factorial_div_mul_exp ht (∑ i, k i) ‖x‖
  simpa [abs_of_nonneg (norm_nonneg x)] using this

private lemma poly_integral_eq {μ ν : Measure (ι → ℝ)} {tμ tν : ℝ} (hμt : 0 < tμ) (hνt : 0 < tν)
    (hμ : Integrable (fun x : ι → ℝ => Real.exp (tμ * ‖x‖)) μ)
    (hν : Integrable (fun x : ι → ℝ => Real.exp (tν * ‖x‖)) ν)
    (h : ∀ k : ι → ℕ, ∫ x, ∏ i, x i ^ k i ∂μ = ∫ x, ∏ i, x i ^ k i ∂ν)
    (p : MvPolynomial ι ℝ) :
    Integrable (fun x : ι → ℝ => MvPolynomial.eval x p) μ ∧
    Integrable (fun x : ι → ℝ => MvPolynomial.eval x p) ν ∧
    ∫ x, MvPolynomial.eval x p ∂μ = ∫ x, MvPolynomial.eval x p ∂ν := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have e : ∀ x : ι → ℝ, MvPolynomial.eval x (MvPolynomial.monomial u a) =
        a * ∏ i, x i ^ u i := by
      intro x
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp_rw [e]
    exact ⟨(integrable_monomial hμt hμ u).const_mul a, (integrable_monomial hνt hν u).const_mul a,
      by rw [integral_const_mul, integral_const_mul, h u]⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, by
      rw [integral_add hp.1 hq.1, integral_add hp.2.1 hq.2.1, hp.2.2, hq.2.2]⟩

private lemma zero_mem_interior {η : Measure (ι → ℝ)} {t : ℝ} (ht : 0 < t)
    (h : Integrable (fun x : ι → ℝ => Real.exp (t * ‖x‖)) η)
    (L : StrongDual ℝ (ι → ℝ)) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id (η.map L)) := by
  have hr : 0 < t / (‖L‖ + 1) := by positivity
  apply PercLib.Probability.zero_mem_interior_integrableExpSet hr
  rw [integrable_map_measure (by fun_prop) L.continuous.aemeasurable]
  refine Integrable.mono' h (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |L x| ≤ ‖L‖ * ‖x‖ := by
    simpa [Real.norm_eq_abs] using L.le_opNorm x
  have h2 : ‖L‖ / (‖L‖ + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  calc t / (‖L‖ + 1) * |L x| ≤ t / (‖L‖ + 1) * (‖L‖ * ‖x‖) := by gcongr
    _ = t * (‖L‖ / (‖L‖ + 1)) * ‖x‖ := by ring
    _ ≤ t * 1 * ‖x‖ := by gcongr
    _ = t * ‖x‖ := by ring

end MomentDeterminacy

/-- Conditional variant: both laws are assumed to have an exponential moment.

Two finite measures on `ℝ^r` (here `ι → ℝ`, `ι` finite, sup norm) for each of which
`exp (t ‖x‖)` is integrable for some `t > 0` and which have the same mixed moments
`∫ ∏ i, x i ^ k i` for every exponent vector `k` are equal. (The sup norm and the Euclidean norm are
equivalent, so the integrability hypothesis does not depend on the choice.) -/
theorem moment_determinacy_of_mgf_both {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ι → ℝ => Real.exp (t * ‖x‖)) μ)
    (hν : ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ι → ℝ => Real.exp (t * ‖x‖)) ν)
    (h : ∀ k : ι → ℕ, ∫ x, ∏ i, x i ^ k i ∂μ = ∫ x, ∏ i, x i ^ k i ∂ν) : μ = ν := by
  classical
  obtain ⟨tμ, hμt, hμ⟩ := hμ
  obtain ⟨tν, hνt, hν⟩ := hν
  refine Measure.ext_of_forall_dual_moment_eq_of_mgf_near_zero
    (fun L => MomentDeterminacy.zero_mem_interior hμt hμ L)
    (fun L => MomentDeterminacy.zero_mem_interior hνt hν L) ?_
  intro L n
  have hL : ∀ x : ι → ℝ, L x = MvPolynomial.eval x (∑ i, MvPolynomial.C (L (Pi.single i 1)) *
      MvPolynomial.X i) := by
    intro x
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : ι → ℝ) = x i • (Pi.single i (1 : ℝ)) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have := (MomentDeterminacy.poly_integral_eq hμt hνt hμ hν h
    ((∑ i, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i) ^ n)).2.2
  have e : ∀ x : ι → ℝ, MvPolynomial.eval x ((∑ i, MvPolynomial.C (L (Pi.single i 1)) *
      MvPolynomial.X i) ^ n) = (L x) ^ n := fun x => by rw [map_pow, ← hL x]
  simp only [e] at this
  exact this

end Z6
