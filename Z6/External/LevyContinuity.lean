module

public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Lévy continuity: tightness from transforms converging to a limit continuous at zero

A sequence of finite measures on a finite-dimensional real inner product space (in particular on
`EuclideanSpace ℝ (Fin 6)`) whose characteristic functions converge pointwise to a function
continuous at `0` is tight. The mass bound is not assumed: it follows from convergence of the
transforms at `0`.
-/

public section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

namespace Z6

private noncomputable def atomNormalize {E : Type*} [MeasurableSpace E] [Zero E] (μ : Measure E) :
    Measure E :=
  ENNReal.ofReal ((μ.real Set.univ + 1)⁻¹) • (μ + Measure.dirac 0)

private lemma atomNormalize_univ {E : Type*} [MeasurableSpace E] [Zero E] (μ : Measure E)
    [IsFiniteMeasure μ] : atomNormalize μ Set.univ = 1 := by
  have hpos : 0 < μ.real Set.univ + 1 := by positivity
  simp only [atomNormalize, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _)]
  have : μ Set.univ + 1 = ENNReal.ofReal (μ.real Set.univ + 1) := by
    rw [ENNReal.ofReal_add measureReal_nonneg zero_le_one, ofReal_measureReal]
    simp
  rw [this, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  simp

private lemma charFun_atomNormalize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    charFun (atomNormalize μ) t =
      (charFun μ t + 1) / ((μ.real Set.univ : ℂ) + 1) := by
  have hpos : 0 < μ.real Set.univ + 1 := by positivity
  simp only [atomNormalize, charFun_eq_integral_innerProbChar]
  rw [integral_smul_measure, integral_add_measure ((innerProbChar t).integrable _)
    ((innerProbChar t).integrable _), integral_dirac (fun x => innerProbChar t x) 0]
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 hpos.le)]
  simp [innerProbChar_apply, Complex.real_smul, div_eq_inv_mul]
  ring

/-- **Lévy continuity (tightness form).** A sequence of finite measures on a finite-dimensional real
inner product space whose characteristic functions converge pointwise to a function that is
continuous at `0` is tight (the masses are then automatically bounded). -/
theorem isTightMeasureSet_of_tendsto_charFun_of_continuousAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} [∀ n, IsFiniteMeasure (μ n)] {f : E → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (f t))) :
    IsTightMeasureSet (Set.range μ) := by
  set m : ℕ → ℝ := fun n => (μ n).real Set.univ with hm
  have h0 : Tendsto (fun n => (m n : ℂ)) atTop (𝓝 (f 0)) := by
    simpa [hm, charFun_zero] using h 0
  have hre : Tendsto m atTop (𝓝 (f 0).re) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h0
  have hf0 : f 0 = ((f 0).re : ℂ) :=
    tendsto_nhds_unique h0 ((Complex.continuous_ofReal.tendsto _).comp hre)
  have hpos : 0 < (f 0).re + 1 := by
    have : 0 ≤ (f 0).re := ge_of_tendsto' hre fun n => measureReal_nonneg
    linarith
  have : ∀ n, IsProbabilityMeasure (atomNormalize (μ n)) := fun n => ⟨atomNormalize_univ _⟩
  have hlim : ∀ t, Tendsto (fun n => charFun (atomNormalize (μ n)) t) atTop
      (𝓝 ((f t + 1) / (((f 0).re : ℂ) + 1))) := by
    intro t
    simp only [charFun_atomNormalize]
    exact ((h t).add_const 1).div (((Complex.continuous_ofReal.tendsto _).comp hre).add_const 1)
      (by exact_mod_cast hpos.ne')
  have hcont : ContinuousAt (fun t => (f t + 1) / (((f 0).re : ℂ) + 1)) 0 :=
    (hf.add continuousAt_const).div_const _
  have ht := isTightMeasureSet_of_tendsto_charFun hcont hlim
  obtain ⟨C, hC⟩ := hre.bddAbove_range
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  have hC' : ENNReal.ofReal (C + 1) ≠ 0 := by
    have : 0 < C + 1 := by
      have := hC ⟨0, rfl⟩
      have : 0 ≤ m 0 := measureReal_nonneg
      linarith
    simpa using this
  obtain ⟨K, hK, htail⟩ := ht (ε / ENNReal.ofReal (C + 1))
    (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hmn : m n ≤ C := hC ⟨n, rfl⟩
  have hle : μ n ≤ ENNReal.ofReal (C + 1) • atomNormalize (μ n) := by
    intro s
    have hmn' : (μ n).real Set.univ ≤ C := hmn
    have hnn : 0 ≤ (μ n).real Set.univ := measureReal_nonneg
    have e : ENNReal.ofReal (C + 1) * ENNReal.ofReal (((μ n).real Set.univ + 1)⁻¹) =
        ENNReal.ofReal ((C + 1) * ((μ n).real Set.univ + 1)⁻¹) :=
      (ENNReal.ofReal_mul (by linarith)).symm
    simp only [atomNormalize, smul_apply, add_apply, smul_eq_mul]
    rw [← mul_assoc, e]
    refine le_trans le_self_add (le_mul_of_one_le_left (zero_le) ?_)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    linarith
  calc μ n Kᶜ ≤ (ENNReal.ofReal (C + 1) • atomNormalize (μ n)) Kᶜ := hle _
    _ = ENNReal.ofReal (C + 1) * atomNormalize (μ n) Kᶜ := rfl
    _ ≤ ENNReal.ofReal (C + 1) * (ε / ENNReal.ofReal (C + 1)) :=
        mul_le_mul_right (htail _ ⟨n, rfl⟩) _
    _ = ε := ENNReal.mul_div_cancel hC' ENNReal.ofReal_ne_top

end Z6
