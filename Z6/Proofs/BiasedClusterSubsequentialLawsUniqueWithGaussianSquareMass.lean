module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import PercLib.Probability.RandomMeasure.MomentDeterminacy
import PercLib.Probability.ChiSquareDeterminacy
import Z6.Combinatorics.ShapeCount
import TauCeti.MeasureTheory.Integral.Bind

/-! # Uniqueness of the tree-moment random measure -/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open MeasureTheory ProbabilityTheory UnitAddTorus
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical
open scoped NNReal ENNReal Topology Classical

namespace Z6

namespace Auxiliary806

abbrev E6 := EuclideanSpace ℝ (Fin 6)

theorem measurable_mass_coe : Measurable (fun m : FiniteMeasure E6 => (m : Measure E6) Set.univ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe

theorem measurable_piConst (k : ℕ) :
    Measurable (fun m : FiniteMeasure E6 => Measure.pi (fun _ : Fin k => (m : Measure E6))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Measurable fun m : FiniteMeasure E6 =>
      Measure.pi (fun _ : Fin k => (m : Measure E6)) s)
    (generateFrom_pi (α := fun _ : Fin k => E6)).symm
    (isPiSystem_pi (α := fun _ : Fin k => E6)) ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro t ⟨u, hu, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => by
      have : MeasurableSet (u i) := hu i (Set.mem_univ i)
      exact (Measure.measurable_coe this).comp measurable_subtype_coe
  · intro t ht h
    have h2 : ∀ m : FiniteMeasure E6, Measure.pi (fun _ : Fin k => (m : Measure E6)) tᶜ =
        Measure.pi (fun _ : Fin k => (m : Measure E6)) Set.univ -
          Measure.pi (fun _ : Fin k => (m : Measure E6)) t := fun m =>
      measure_compl ht (measure_ne_top _ _)
    simp_rw [h2]
    refine Measurable.sub ?_ h
    have := (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin k → E6)))
    have h3 : ∀ m : FiniteMeasure E6, Measure.pi (fun _ : Fin k => (m : Measure E6)) Set.univ =
        ∏ _i : Fin k, (m : Measure E6) Set.univ := fun m => by
      have e : (Set.univ : Set (Fin k → E6)) = Set.univ.pi (fun _ => (Set.univ : Set E6)) := by
        ext; simp
      rw [e, Measure.pi_pi]
    simp_rw [h3]
    exact Finset.measurable_prod _ fun _ _ => measurable_mass_coe
  · intro f hd hfm h
    simp_rw [measure_iUnion hd hfm]
    exact Measurable.tsum h

/-- The `k`-th moment measure of a random finite measure. -/
noncomputable def momMeas (ρ : Measure (FiniteMeasure E6)) (k : ℕ) : Measure (Fin k → E6) :=
  ρ.bind (fun m : FiniteMeasure E6 => Measure.pi (fun _ : Fin k => (m : Measure E6)))

theorem momMeas_univ (ρ : Measure (FiniteMeasure E6)) (k : ℕ) :
    momMeas ρ k Set.univ = ∫⁻ m, ((m : Measure E6) Set.univ) ^ k ∂ρ := by
  rw [momMeas, Measure.bind_apply MeasurableSet.univ (measurable_piConst k).aemeasurable]
  refine lintegral_congr fun m => ?_
  have e : (Set.univ : Set (Fin k → E6)) = Set.univ.pi (fun _ => (Set.univ : Set E6)) := by
    ext; simp
  rw [e, Measure.pi_pi]
  simp

theorem isFiniteMeasure_momMeas (ρ : Measure (FiniteMeasure E6)) (k : ℕ)
    (hi : Integrable (fun m : FiniteMeasure E6 => ((m : Measure E6).real Set.univ) ^ k) ρ) :
    IsFiniteMeasure (momMeas ρ k) := by
  refine ⟨?_⟩
  rw [momMeas_univ]
  have h := hi.lintegral_lt_top
  have e : (fun m : FiniteMeasure E6 => ((m : Measure E6) Set.univ) ^ k) =
      fun m : FiniteMeasure E6 => ENNReal.ofReal (((m : Measure E6).real Set.univ) ^ k) := by
    funext m
    rw [measureReal_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [e]
  exact h

/-- The dual vector attached to a functional on the product. -/
noncomputable def dualVec (k : ℕ) (L : StrongDual ℝ (Fin k → E6)) (i : Fin k) : E6 :=
  (InnerProductSpace.toDual ℝ E6).symm
    (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => E6) i))

theorem dual_apply (k : ℕ) (L : StrongDual ℝ (Fin k → E6)) (x : Fin k → E6) :
    L x = ∑ i, inner ℝ (x i) (dualVec k L i) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dualVec, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

theorem charFunDual_momMeas (ρ : Measure (FiniteMeasure E6)) (k : ℕ)
    (hi : Integrable (fun m : FiniteMeasure E6 => ((m : Measure E6).real Set.univ) ^ k) ρ)
    (L : StrongDual ℝ (Fin k → E6)) :
    charFunDual (momMeas ρ k) L =
      ∫ m, ∏ i, charFun (m : Measure E6) (dualVec k L i) ∂ρ := by
  have := isFiniteMeasure_momMeas ρ k hi
  have hf : Integrable (fun x : Fin k → E6 => Complex.exp (↑(L x) * Complex.I)) (momMeas ρ k) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [charFunDual_apply, momMeas, Measure.integral_bind (measurable_piConst k).aemeasurable hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  have : ∀ x : Fin k → E6, Complex.exp (↑(L x) * Complex.I) =
      ∏ i, Complex.exp (↑(inner ℝ (x i) (dualVec k L i)) * Complex.I) := fun x => by
    rw [dual_apply, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp_rw [this]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : E6) =>
    Complex.exp (↑(inner ℝ y (dualVec k L i)) * Complex.I))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [charFun_apply]

theorem momMeas_ext (ρ ρ' : Measure (FiniteMeasure E6)) (k : ℕ)
    (hi : Integrable (fun m : FiniteMeasure E6 => ((m : Measure E6).real Set.univ) ^ k) ρ)
    (hi' : Integrable (fun m : FiniteMeasure E6 => ((m : Measure E6).real Set.univ) ^ k) ρ')
    (h : ∀ w : Fin k → E6, ∫ m, ∏ i, charFun (m : Measure E6) (w i) ∂ρ =
      ∫ m, ∏ i, charFun (m : Measure E6) (w i) ∂ρ') :
    momMeas ρ k = momMeas ρ' k := by
  have := isFiniteMeasure_momMeas ρ k hi
  have := isFiniteMeasure_momMeas ρ' k hi'
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_momMeas ρ k hi, charFunDual_momMeas ρ' k hi']
  exact h _

theorem integral_prod_momMeas (ρ : Measure (FiniteMeasure E6)) (k : ℕ)
    (hi : Integrable (fun m : FiniteMeasure E6 => ((m : Measure E6).real Set.univ) ^ k) ρ)
    (f : Fin k → E6 →ᵇ ℝ) :
    ∫ m, ∏ i, ∫ x, f i x ∂(m : Measure E6) ∂ρ =
      ∫ x, ∏ i, f i (x i) ∂(momMeas ρ k) := by
  have := isFiniteMeasure_momMeas ρ k hi
  have hf : Integrable (fun x : Fin k → E6 => ∏ i, f i (x i)) (momMeas ρ k) := by
    refine Integrable.of_bound (continuous_finsetProd _ fun i _ =>
      (f i).continuous.comp (continuous_apply i)).aestronglyMeasurable (∏ i, ‖f i‖) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (f i).norm_coe_le_norm _
  rw [momMeas, Measure.integral_bind (measurable_piConst k).aemeasurable hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  exact (integral_fintype_prod_eq_prod (f := fun i (y : E6) => f i y)).symm

/-- Tree moments (all complex moments) with integrable masses determine the random measure. -/
theorem law_ext (ρ ρ' : Measure (FiniteMeasure E6)) [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    (hint : ∀ n : ℕ, Integrable (fun m : FiniteMeasure E6 => ((m : Measure E6).real Set.univ) ^ n) ρ ∧
      Integrable (fun m : FiniteMeasure E6 => ((m : Measure E6).real Set.univ) ^ n) ρ')
    {C : ℝ} (hb : ∀ n : ℕ, (∫ m, ((m : Measure E6).real Set.univ) ^ n ∂ρ) ≤ C ^ n * n.factorial)
    (h : ∀ (k : ℕ) (w : Fin k → E6), ∫ m, ∏ i, charFun (m : Measure E6) (w i) ∂ρ =
      ∫ m, ∏ i, charFun (m : Measure E6) (w i) ∂ρ') : ρ = ρ' := by
  refine Measure.ext_of_forall_finiteMeasure_mixed_moments_eq_of_integrable_factorial hint hb ?_
  intro n f
  rw [integral_prod_momMeas ρ n (hint n).1 f, integral_prod_momMeas ρ' n (hint n).2 f,
    momMeas_ext ρ ρ' n (hint n).1 (hint n).2 (h n)]

theorem edgeFrequency_zero (j : ℕ) (T : ↥(trivalentTrees j)) (A : ↥T.1) :
    profilePsi (trivalentEdgeFrequency
      (Fin.cons (-∑ i, (fun _ : Fin j => (0 : E6)) i) (Fin.snoc (fun _ : Fin j => (0 : E6)) 0)) T A)
      = 1 := by
  have hu : (Fin.cons (-∑ i, (fun _ : Fin j => (0 : E6)) i)
      (Fin.snoc (fun _ : Fin j => (0 : E6)) 0) : Fin (j + 2) → E6) = fun _ => 0 := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp
  rw [hu]
  simp [trivalentEdgeFrequency, profilePsi]

theorem mass_moments (Q : Measure (FiniteMeasure E6))
    (hQ : ∀ (j : ℕ) (w : Fin j → E6),
      Integrable (fun m : FiniteMeasure E6 => ∏ i, charFun (m : Measure E6) (w i)) Q ∧
      ∫ m, ∏ i, charFun (m : Measure E6) (w i) ∂Q =
        ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
          profilePsi (trivalentEdgeFrequency
            (Fin.cons (-∑ i, w i) (Fin.snoc w 0)) T A) : ℝ) : ℂ)) (n : ℕ) :
    Integrable (fun m : FiniteMeasure E6 => ((m : Measure E6).real Set.univ) ^ n) Q ∧
      ∫ m, ((m : Measure E6).real Set.univ) ^ n ∂Q = ((2 * n - 1)‼ : ℕ) := by
  obtain ⟨h1, h2⟩ := hQ n (fun _ => 0)
  have e : (fun m : FiniteMeasure E6 => ∏ _i : Fin n, charFun (m : Measure E6) (0 : E6)) =
      fun m : FiniteMeasure E6 => (((m : Measure E6).real Set.univ ^ n : ℝ) : ℂ) := by
    funext m
    simp [charFun_zero]
  simp only [e] at h1 h2
  refine ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h1.re, ?_⟩
  rw [integral_complex_ofReal] at h2
  have hs : (∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1, profilePsi (trivalentEdgeFrequency
      (Fin.cons (-∑ i, (fun _ : Fin n => (0 : E6)) i) (Fin.snoc (fun _ : Fin n => (0 : E6)) 0))
        T A)) = ((trivalentTrees n).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun T _ => Finset.prod_eq_one
      (fun A _ => edgeFrequency_zero n T A))]
    simp
  have hc : (trivalentTrees n).card = (2 * n - 1)‼ := by
    have h := card_binaryHierarchies (k := n + 1) (by omega)
    have h3 : 2 * (n + 1) - 3 = 2 * n - 1 := by omega
    rw [h3] at h
    exact h
  rw [hs, hc] at h2
  exact_mod_cast h2

theorem gaussianPDF_even' (x : ℝ) : gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
  simp [gaussianPDF, gaussianPDFReal]

/-- Lintegral against the law of the square of a standard Gaussian. -/
theorem lintegral_massLaw' (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ m, f m ∂((gaussianReal 0 1).map (fun g => g ^ 2)) =
      ∫⁻ m in Set.Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt (2 * Real.pi * m))⁻¹ * Real.exp (-m / 2)) * f m := by
  rw [lintegral_map hf (by fun_prop), gaussianReal_of_var_ne_zero _ (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (show Measurable fun x : ℝ => f (x ^ 2) from hf.comp (by fun_prop))]
  simp only [Pi.mul_apply]
  set H : ℝ → ℝ≥0∞ := fun x => gaussianPDF 0 1 x * f (x ^ 2) with hH
  have hHeven : ∀ x, H (-x) = H x := fun x => by simp [hH, gaussianPDF_even']
  have hneg : ∫⁻ x in Set.Iio (0 : ℝ), H x = ∫⁻ x in Set.Ioi (0 : ℝ), H x := by
    have := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ => -x) (f' := fun _ => -1)
      (s := Set.Ioi 0) measurableSet_Ioi (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      neg_injective.injOn H
    simp only [hHeven, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at this
    rw [← this]
    congr 1
    ext x
    simp
  have hsplit : ∫⁻ x, H x = 2 * ∫⁻ x in Set.Ioi (0 : ℝ), H x := by
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi,
      setLIntegral_congr Iio_ae_eq_Iic.symm, hneg, two_mul]
  rw [hsplit]
  have hsq := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ => x ^ 2)
    (f' := fun x => 2 * x) (s := Set.Ioi 0) measurableSet_Ioi
    (fun x _ => ((hasDerivAt_pow 2 x).congr_deriv (by simp)).hasDerivWithinAt)
    (fun a ha b hb h => (sq_eq_sq₀ (show (0 : ℝ) < a from ha).le
      (show (0 : ℝ) < b from hb).le).1 h)
    (fun m => ENNReal.ofReal ((Real.sqrt (2 * Real.pi * m))⁻¹ * Real.exp (-m / 2)) * f m)
  have himg : (fun x : ℝ => x ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact pow_pos hx 2
    · intro hy
      exact ⟨Real.sqrt y, Real.sqrt_pos.2 hy, Real.sq_sqrt hy.le⟩
  rw [himg] at hsq
  rw [hsq, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  simp only [hH, gaussianPDF, gaussianPDFReal]
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← mul_assoc (ENNReal.ofReal |2 * x|), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  have h1 : Real.sqrt (2 * Real.pi * (x ^ 2)) = Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) * x := by
    rw [show 2 * Real.pi * x ^ 2 = (2 * Real.pi * (1 : ℝ≥0)) * x ^ 2 by simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hx0.le]
  rw [h1]
  have hpos : 0 < Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := Real.sqrt_pos.2 (by positivity)
  simp only [NNReal.coe_one, mul_one, abs_of_pos (mul_pos two_pos hx0)] at *
  field_simp
  congr 2
  ring

theorem gammaPDFReal_half (x : ℝ) (hx : 0 < x) :
    gammaPDFReal (1 / 2) (1 / 2) x = (Real.sqrt (2 * Real.pi * x))⁻¹ * Real.exp (-x / 2) := by
  simp only [gammaPDFReal, hx.le, ↓reduceIte, Real.Gamma_one_half_eq]
  have h1 : x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  have h2 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.inv_rpow (by norm_num)]
    norm_num
  rw [h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have : -(1 / 2 * x) = -x / 2 := by ring
  rw [this]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2' : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  field_simp

theorem gamma_eq_massLaw :
    gammaMeasure (1 / 2) (1 / 2) = (gaussianReal 0 1).map (fun g => g ^ 2) := by
  refine Measure.ext fun s hs => ?_
  have h1 := lintegral_massLaw' (s.indicator 1) (measurable_one.indicator hs)
  have hR : ((gaussianReal 0 1).map (fun g => g ^ 2)) s =
      ∫⁻ m in Set.Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt (2 * Real.pi * m))⁻¹ * Real.exp (-m / 2)) * s.indicator 1 m := by
    rw [← h1, lintegral_indicator_one hs]
  rw [hR, gammaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs]
  have hmeas : Measurable (fun x : ℝ => s.indicator (gammaPDF (1 / 2) (1 / 2)) x) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal.indicator hs
  have hsupp : Function.support (s.indicator (gammaPDF (1 / 2) (1 / 2))) ⊆ Set.Ioi 0 := by
    intro x hx
    simp only [Function.mem_support] at hx
    by_contra hneg
    have hx0 : x ≤ 0 := not_lt.1 hneg
    apply hx
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, gammaPDF]
      rcases hx0.lt_or_eq with h | h
      · simp [gammaPDFReal, not_le.2 h]
      · subst h
        simp only [gammaPDFReal, le_refl, ↓reduceIte,
          Real.zero_rpow (by norm_num : (1 : ℝ) / 2 - 1 ≠ 0)]
        simp
    · exact Set.indicator_of_notMem hxs _
  rw [← setLIntegral_eq_of_support_subset hsupp]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, Pi.one_apply, mul_one, gammaPDF,
      gammaPDFReal_half x hx]
  · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs]
    simp

theorem mass_law (Q : Measure (FiniteMeasure E6)) [IsFiniteMeasure Q]
    (hQ : ∀ (j : ℕ) (w : Fin j → E6),
      Integrable (fun m : FiniteMeasure E6 => ∏ i, charFun (m : Measure E6) (w i)) Q ∧
      ∫ m, ∏ i, charFun (m : Measure E6) (w i) ∂Q =
        ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
          profilePsi (trivalentEdgeFrequency
            (Fin.cons (-∑ i, w i) (Fin.snoc w 0)) T A) : ℝ) : ℂ)) :
    Q.map (fun m : FiniteMeasure E6 => (m.mass : ℝ)) =
      (gaussianReal 0 1).map (fun g => g ^ 2) := by
  have hm : ∀ m : FiniteMeasure E6, (m.mass : ℝ) = (m : Measure E6).real Set.univ :=
    fun m => by simp
  have hmeas : Measurable (fun m : FiniteMeasure E6 => (m.mass : ℝ)) := by
    have : (fun m : FiniteMeasure E6 => (m.mass : ℝ)) =
        fun m : FiniteMeasure E6 => ((m : Measure E6) Set.univ).toReal := by
      funext m; rw [hm, measureReal_def]
    rw [this]
    exact ENNReal.measurable_toReal.comp measurable_mass_coe
  rw [← gamma_eq_massLaw]
  have hγ : IsProbabilityMeasure (gammaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  refine PercLib.Probability.eq_gammaMeasure_of_forall_moment_eq ?_ fun n => ?_
  · exact (ae_map_iff hmeas.aemeasurable measurableSet_Ici).2
      (Filter.Eventually.of_forall fun m => NNReal.coe_nonneg _)
  · rw [integral_map hmeas.aemeasurable (by fun_prop),
      PercLib.Probability.integral_pow_gammaMeasure_one_half]
    have := (mass_moments Q hQ n).2
    simp only [← hm] at this
    exact this

end Auxiliary806

/-- The tree moments determine the mass image law and the probability law of any random finite measure
with those moments. This applies to both the subsequential limits and the proposed mixture. -/
theorem biased_cluster_subsequential_laws_unique_with_gaussian_square_mass_of_inputs
    (_h_weak_subsequential_limits_of_biased_clusters_have_tree_moments :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let E := EuclideanSpace ℝ (Fin 6)
      let B := {β : ℝ≥0 // (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β}
      let t := fun b : B => flowTime L b.1
      let law : B → ProbabilityMeasure (FiniteMeasure E) := fun b =>
        ⟨biasedClusterLaw L b.1 b.2.2, isProbabilityMeasure_biasedClusterLaw b.2.1 b.2.2⟩
      let moment := fun (j : ℕ) (w : Fin j → E) (m : FiniteMeasure E) =>
        ∏ i, charFun (m : Measure E) (w i)
      (∀ j : ℕ, ∃ t₀ : ℝ, ∀ ε > (0 : ℝ), ∃ H > (0 : ℝ), ∀ b : B, t₀ ≤ t b →
        (∫⁻ m in {m : FiniteMeasure E | H < (m.mass : ℝ)},
          (m.mass : ℝ≥0∞) ^ j ∂(law b : Measure (FiniteMeasure E))) < ENNReal.ofReal ε) ∧
      (∀ b : ℕ → B, Tendsto (t ∘ b) atTop atTop →
        ∃ (subseq : ℕ → ℕ) (Q : ProbabilityMeasure (FiniteMeasure E)), StrictMono subseq ∧
          Tendsto (law ∘ b ∘ subseq) atTop (𝓝 Q)) ∧
      ∀ b : ℕ → B, Tendsto (t ∘ b) atTop atTop →
        ∀ Q : ProbabilityMeasure (FiniteMeasure E), Tendsto (law ∘ b) atTop (𝓝 Q) →
          ∀ (j : ℕ) (w : Fin j → E),
            let u := Fin.cons (-∑ i, w i) (Fin.snoc w 0)
            Integrable (moment j w) (Q : Measure (FiniteMeasure E)) ∧
            ∫ m, moment j w m ∂(Q : Measure (FiniteMeasure E)) =
              ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency u T A) : ℝ) : ℂ)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let E := EuclideanSpace ℝ (Fin 6)
      let moment := fun (j : ℕ) (w : Fin j → E) (m : FiniteMeasure E) =>
        ∏ i, charFun (m : Measure E) (w i)
      let HasTree := fun Q : ProbabilityMeasure (FiniteMeasure E) =>
        ∀ (j : ℕ) (w : Fin j → E),
          let u := Fin.cons (-∑ i, w i) (Fin.snoc w 0)
          Integrable (moment j w) (Q : Measure (FiniteMeasure E)) ∧
          ∫ m, moment j w m ∂(Q : Measure (FiniteMeasure E)) =
            ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
              profilePsi (trivalentEdgeFrequency u T A) : ℝ) : ℂ)
      (∀ Q, HasTree Q →
        (Q : Measure (FiniteMeasure E)).map (fun m => (m.mass : ℝ)) =
          (gaussianReal 0 1).map (fun g => g ^ 2)) ∧
      ∀ Q Q', HasTree Q → HasTree Q' → Q = Q' := by
  refine ⟨0, fun L _ => ?_⟩
  intro E moment HasTree
  refine ⟨fun Q hQ => ?_, ?_⟩
  · have hQp : IsProbabilityMeasure (Q : Measure (FiniteMeasure Auxiliary806.E6)) := Q.prop
    exact Auxiliary806.mass_law (Q : Measure (FiniteMeasure E)) hQ
  intro Q Q' hQ hQ'
  have hint : ∀ n : ℕ, Integrable (fun m : FiniteMeasure Auxiliary806.E6 =>
        ((m : Measure Auxiliary806.E6).real Set.univ) ^ n) (Q : Measure (FiniteMeasure Auxiliary806.E6)) ∧
      Integrable (fun m : FiniteMeasure Auxiliary806.E6 =>
        ((m : Measure Auxiliary806.E6).real Set.univ) ^ n) (Q' : Measure (FiniteMeasure Auxiliary806.E6)) :=
    fun n => ⟨(Auxiliary806.mass_moments _ hQ n).1, (Auxiliary806.mass_moments _ hQ' n).1⟩
  have hb : ∀ n : ℕ, (∫ m, ((m : Measure Auxiliary806.E6).real Set.univ) ^ n ∂(Q : Measure (FiniteMeasure Auxiliary806.E6)))
      ≤ (2 : ℝ) ^ n * n.factorial := by
    intro n
    rw [(Auxiliary806.mass_moments _ hQ n).2]
    exact_mod_cast PercLib.Probability.doubleFactorial_odd_le_two_pow_mul_factorial n
  have hQf : IsFiniteMeasure (Q : Measure (FiniteMeasure E)) := inferInstance
  have hQf' : IsFiniteMeasure (Q' : Measure (FiniteMeasure E)) := inferInstance
  exact Subtype.ext (@Auxiliary806.law_ext _ _ hQf hQf' hint 2 hb
    fun k w => (hQ k w).2.trans (hQ' k w).2.symm)

end Z6
