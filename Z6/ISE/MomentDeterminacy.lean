module

public import Z6.External.RandomMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Z6.External.MomentDeterminacy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Moment measures determine the law of a random probability measure

The hypothesis is stated with the moment measures themselves (products of integrals of possibly
repeated test functions), which is the form in which moment measures enter the paper.
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace Z6.ISE

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
/-- The integral against a bounded continuous test function is bounded by the sup norm. -/
private theorem abs_integral_le (m : ProbabilityMeasure E) (f : E →ᵇ ℝ) :
    ‖∫ x, f x ∂(m : Measure E)‖ ≤ ‖f‖ := by
  have := norm_integral_le_of_norm_le_const (μ := (m : Measure E)) (f := f) (C := ‖f‖)
    (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
  simpa using this

/-- Reindexing a power product over a finite family as a product over a sequence. -/
private theorem prod_pow_eq_prod_fin {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    ∃ (q : ℕ) (g : Fin q → ι), ∀ a : ι → ℝ, ∏ i, a i ^ k i = ∏ j, a (g j) := by
  classical
  let e : (Σ i : ι, Fin (k i)) ≃ Fin (Fintype.card (Σ i : ι, Fin (k i))) := Fintype.equivFin _
  refine ⟨_, fun j => (e.symm j).1, fun a => ?_⟩
  rw [Equiv.prod_comp e.symm (fun s => a s.1), Fintype.prod_sigma]
  simp

/-- **Moment determinacy for random probability measures.** Two finite measures `P`, `Q` on the
space of probability measures on `E` with the same moment measures, that is, `∫ ∏ i, (∫ f i dm) dP =
∫ ∏ i, (∫ f i dm) dQ` for every finite family `f` of bounded continuous functions, are equal. Total
mass one gives the finite moment generating function required by the paper. -/
theorem moment_determinacy {P Q : Measure (ProbabilityMeasure E)} [IsFiniteMeasure P]
    [IsFiniteMeasure Q]
    (h : ∀ (q : ℕ) (f : Fin q → E →ᵇ ℝ),
      ∫ m, ∏ i, ∫ x, f i x ∂(m : Measure E) ∂P = ∫ m, ∏ i, ∫ x, f i x ∂(m : Measure E) ∂Q) :
    P = Q := by
  classical
  refine RandomMeasure.probabilityMeasure_ext_of_forall_map_integral_eq fun I => ?_
  let Φ : ProbabilityMeasure E → (I → ℝ) := fun m f => ∫ x, (f : E →ᵇ ℝ) x ∂(m : Measure E)
  have hΦc : Continuous Φ := continuous_pi fun f =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f : E →ᵇ ℝ)
  have hΦm : Measurable Φ := by
    refine measurable_pi_iff.2 fun f => measurable_iff_comap_le.2 ?_
    have h0 := RandomMeasure.measurableSpace_probabilityMeasure_eq_iSup_comap_integral (E := E)
    refine le_of_le_of_eq ?_ h0.symm
    exact le_iSup (fun g : E →ᵇ ℝ => MeasurableSpace.comap
      (fun m : ProbabilityMeasure E => ∫ x, g x ∂(m : Measure E)) inferInstance) (f : E →ᵇ ℝ)
  let C : ℝ := ∑ f : I, ‖(f : E →ᵇ ℝ)‖
  have hC : ∀ m, ‖Φ m‖ ≤ C := fun m => by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun f _ => norm_nonneg _)).2 fun f => ?_
    exact (abs_integral_le m f).trans
      (Finset.single_le_sum (f := fun f : I => ‖(f : E →ᵇ ℝ)‖) (fun f _ => norm_nonneg _)
        (Finset.mem_univ f))
  have hexp : ∀ ρ : Measure (ProbabilityMeasure E), IsFiniteMeasure ρ →
      ∃ t : ℝ, 0 < t ∧ Integrable (fun x : I → ℝ => Real.exp (t * ‖x‖)) (ρ.map Φ) := by
    intro ρ hρ
    refine ⟨1, one_pos, ?_⟩
    rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      hΦm.aemeasurable]
    refine Integrable.of_bound (C := Real.exp C)
      (((by fun_prop : Continuous fun x : I → ℝ => Real.exp (1 * ‖x‖)).measurable.comp
        hΦm).aestronglyMeasurable) (Filter.Eventually.of_forall fun m => ?_)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr (hC m)
  refine moment_determinacy_of_mgf_both (hexp P inferInstance) (hexp Q inferInstance) fun k => ?_
  have hmono : Continuous fun x : I → ℝ => ∏ i, x i ^ k i := by fun_prop
  rw [integral_map hΦm.aemeasurable hmono.aestronglyMeasurable,
    integral_map hΦm.aemeasurable hmono.aestronglyMeasurable]
  obtain ⟨q, g, hg⟩ := prod_pow_eq_prod_fin k
  have := h q fun j => ((g j : I) : E →ᵇ ℝ)
  simpa only [hg] using this

end Z6.ISE
