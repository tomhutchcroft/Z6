module

public import Z6.Statements.IsISELaw
public import Z6.ISE.MomentDeterminacy
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Uniqueness of the law of ISE

The Fourier moments determine the mixtures of the product measures. Integrating products of
bounded continuous functions against these mixtures supplies the moments used by
`ISE.moment_determinacy`.
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace Z6
namespace Auxiliary950

private abbrev E6 := EuclideanSpace ℝ (Fin 6)

/-- On measurable rectangles the product kernel is a product of evaluations. -/
private theorem measurable_piConst (q : ℕ) :
    Measurable (fun m : ProbabilityMeasure E6 => Measure.pi (fun _ : Fin q => (m : Measure E6))) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_pi (α := fun _ : Fin q => E6)).symm
    (isPiSystem_pi (α := fun _ : Fin q => E6)) ?_
  rintro t ⟨u, hu, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (hu i (Set.mem_univ i))).comp measurable_subtype_coe

/-- The law of q conditionally independent samples from the random probability measure. -/
private noncomputable def momentMeasure (P : Measure (ProbabilityMeasure E6)) (q : ℕ) :
    Measure (Fin q → E6) :=
  P.bind fun m => Measure.pi fun _ : Fin q => (m : Measure E6)

private instance instProbabilityMomentMeasure (P : Measure (ProbabilityMeasure E6))
    [IsProbabilityMeasure P] (q : ℕ) : IsProbabilityMeasure (momentMeasure P q) :=
  isProbabilityMeasure_bind (measurable_piConst q).aemeasurable
    (Filter.Eventually.of_forall fun _ => inferInstance)

/-- Represent the restriction of a product-space functional to each coordinate by a vector. -/
private noncomputable def dualVec (q : ℕ) (L : StrongDual ℝ (Fin q → E6)) (i : Fin q) : E6 :=
  (InnerProductSpace.toDual ℝ E6).symm
    (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin q => E6) i))

private theorem charFunDual_momentMeasure (P : Measure (ProbabilityMeasure E6))
    [IsProbabilityMeasure P] (q : ℕ) (L : StrongDual ℝ (Fin q → E6)) :
    charFunDual (momentMeasure P q) L =
      ∫ m, ∏ i, charFun (m : Measure E6) (dualVec q L i) ∂P := by
  have hf : Integrable (fun x : Fin q → E6 => Complex.exp (↑(L x) * Complex.I))
      (momentMeasure P q) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [charFunDual_apply, momentMeasure, Measure.integral_bind (measurable_piConst q).aemeasurable hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  simp only [dualVec, charFun_toDual_symm_eq_charFunDual]
  exact charFunDual_pi (μ := fun _ : Fin q => (m : Measure E6)) L

private theorem momentMeasure_ext (P Q : Measure (ProbabilityMeasure E6))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (q : ℕ)
    (h : ∀ w : Fin q → E6, ∫ m, ∏ i, charFun (m : Measure E6) (w i) ∂P =
      ∫ m, ∏ i, charFun (m : Measure E6) (w i) ∂Q) :
    momentMeasure P q = momentMeasure Q q := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_momentMeasure, charFunDual_momentMeasure]
  exact h (dualVec q L)

private theorem integral_prod_momentMeasure (P : Measure (ProbabilityMeasure E6))
    [IsProbabilityMeasure P] (q : ℕ) (f : Fin q → E6 →ᵇ ℝ) :
    ∫ m, ∏ i, ∫ x, f i x ∂(m : Measure E6) ∂P =
      ∫ x, ∏ i, f i (x i) ∂(momentMeasure P q) := by
  have hf : Integrable (fun x : Fin q → E6 => ∏ i, f i (x i)) (momentMeasure P q) := by
    refine Integrable.of_bound (continuous_finsetProd _ fun i _ =>
      (f i).continuous.comp (continuous_apply i)).aestronglyMeasurable
      (∏ i, ‖f i‖) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (f i).norm_coe_le_norm _
  rw [momentMeasure, Measure.integral_bind (measurable_piConst q).aemeasurable hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  exact (integral_fintype_prod_eq_prod (f := fun i (y : E6) => f i y)).symm

end Auxiliary950

open Auxiliary950

/-- The prescribed Fourier moments and unit mass determine the law of ISE. -/
theorem isISELaw_unique (P Q : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))))
    (hP : IsISELaw P) (hQ : IsISELaw Q) : P = Q := by
  have hProbP := hP.1
  have hProbQ := hQ.1
  apply ISE.moment_determinacy
  intro q f
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have h : momentMeasure P q = momentMeasure Q q :=
    momentMeasure_ext P Q q fun w => (hP.2 q hq w).trans (hQ.2 q hq w).symm
  rw [integral_prod_momentMeasure P, integral_prod_momentMeasure Q, h]

end Z6
