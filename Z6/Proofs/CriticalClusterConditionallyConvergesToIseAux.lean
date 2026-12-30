module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import Z6.Bridge.Law
import Z6.Foundations.Brackets

/-! # Conditional convergence of the critical cluster to the ISE: measure-theoretic bridges -/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

namespace Auxiliary801

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem mass_map_eq {ν : FiniteMeasure E} {f : E → E} (hf : Measurable f) :
    (ν.map f).mass = ν.mass := by
  have h1 := FiniteMeasure.ennreal_mass (μ := ν.map f)
  have h2 := FiniteMeasure.ennreal_mass (μ := ν)
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ] at h1
  rw [← h2] at h1
  exact_mod_cast h1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem toFiniteMeasure_map_eq (m : ProbabilityMeasure E) (f : E → E) :
    (m.map f).toFiniteMeasure = m.toFiniteMeasure.map f := by
  apply Subtype.ext
  rfl

/-- dilation by `t` of the normalised measure, with mass `min mass 1`. -/
noncomputable def dil [Nonempty E] (t : ℝ) (μ : FiniteMeasure E) : FiniteMeasure E :=
  (min μ.mass 1) • (μ.normalize.toFiniteMeasure.map (fun x => t • x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem mass_smul_eq (c : ℝ≥0) (ν : FiniteMeasure E) : (c • ν).mass = c * ν.mass := by
  have h1 := FiniteMeasure.ennreal_mass (μ := c • ν)
  have h2 := FiniteMeasure.ennreal_mass (μ := ν)
  rw [FiniteMeasure.toMeasure_smul, smul_apply, ← h2] at h1
  rw [ENNReal.smul_def, smul_eq_mul] at h1
  exact_mod_cast h1

omit [SecondCountableTopology E] in
theorem mass_dil [Nonempty E] (t : ℝ) (μ : FiniteMeasure E) : (dil t μ).mass = min μ.mass 1 := by
  unfold dil
  rw [mass_smul_eq, mass_map_eq (by fun_prop)]
  simp

theorem continuous_dil [Nonempty E] :
    Continuous (fun p : ℝ × FiniteMeasure E => dil p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p0 => ?_
  have hm : Tendsto (fun p : ℝ × FiniteMeasure E => p.2.mass) (𝓝 p0) (𝓝 p0.2.mass) :=
    ((FiniteMeasure.continuous_mass (Ω := E)).comp continuous_snd).continuousAt
  have hmin : Tendsto (fun p : ℝ × FiniteMeasure E => min p.2.mass 1) (𝓝 p0)
      (𝓝 (min p0.2.mass 1)) := hm.min tendsto_const_nhds
  by_cases h0 : p0.2 = 0
  · have : Tendsto (fun p : ℝ × FiniteMeasure E => dil p.1 p.2) (𝓝 p0) (𝓝 0) := by
      refine FiniteMeasure.tendsto_zero_of_tendsto_zero_mass ?_
      simp only [mass_dil]
      simpa [h0] using hmin
    have h00 : dil p0.1 p0.2 = 0 := by
      apply FiniteMeasure.mass_zero_iff _ |>.1
      rw [mass_dil, h0]; simp
    rw [ContinuousAt, h00]; exact this
  · have hn : Tendsto (fun p : ℝ × FiniteMeasure E => p.2.normalize) (𝓝 p0) (𝓝 p0.2.normalize) := by
      have := (FiniteMeasure.tendsto_normalize_iff_tendsto h0).2 (tendsto_id (x := 𝓝 p0.2))
      exact (this.1).comp (continuous_snd.continuousAt (x := p0))
    have hc := (ProbabilityMeasure.continuous_map_of_continuous_uncurry
      (f := fun (t : ℝ) (x : E) => t • x) (by fun_prop)).tendsto (p0.1, p0.2.normalize)
    have hpair : Tendsto (fun p : ℝ × FiniteMeasure E => (p.1, p.2.normalize)) (𝓝 p0)
        (𝓝 (p0.1, p0.2.normalize)) :=
      (continuous_fst.continuousAt (x := p0)).prodMk_nhds hn
    have h3 := ((ProbabilityMeasure.toFiniteMeasure_continuous (Ω := E)).tendsto _).comp
      (hc.comp hpair)
    have h4 := hmin.smul h3
    simpa only [ContinuousAt, dil, Function.comp_def, toFiniteMeasure_map_eq] using h4

section Cloud

variable {ι : Type*}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem mass_cloud (s : Finset ι) (p : ι → E) :
    (∑ x ∈ s, (show FiniteMeasure E from ⟨Measure.dirac (p x), inferInstance⟩)).mass = s.card := by
  have h := FiniteMeasure.ennreal_mass
    (μ := ∑ x ∈ s, (show FiniteMeasure E from ⟨Measure.dirac (p x), inferInstance⟩))
  rw [FiniteMeasure.toMeasure_sum, sum_apply] at h
  have h2 : ∀ x ∈ s, ((show FiniteMeasure E from ⟨Measure.dirac (p x), inferInstance⟩) : Measure E)
      Set.univ = 1 := fun x _ => by
    show Measure.dirac (p x) Set.univ = 1
    simp
  rw [Finset.sum_congr rfl h2] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem map_cloud (s : Finset ι) (p : ι → E) {f : E → E} (hf : Measurable f) :
    (∑ x ∈ s, (show FiniteMeasure E from ⟨Measure.dirac (p x), inferInstance⟩)).map f =
      ∑ x ∈ s, (show FiniteMeasure E from ⟨Measure.dirac (f (p x)), inferInstance⟩) := by
  have := map_sum (FiniteMeasure.mapHom hf) (fun x => (show FiniteMeasure E from ⟨Measure.dirac (p x), inferInstance⟩)) s
  refine this.trans (Finset.sum_congr rfl fun x _ => ?_)
  apply Subtype.ext
  show Measure.map f (Measure.dirac (p x)) = Measure.dirac (f (p x))
  exact Measure.map_dirac' hf _

end Cloud

section Emp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem normalize_toFinite_of_one_le {μ : FiniteMeasure E} [Nonempty E] (h : 1 ≤ μ.mass) :
    μ.normalize.toFiniteMeasure = μ.mass⁻¹ • μ :=
  FiniteMeasure.normalize_eq_inv_mass_smul_of_ne_zero μ
    (fun h0 => by simp [h0] at h)

omit [SecondCountableTopology E] in
theorem dil_of_one_le_mass [Nonempty E] (t : ℝ) {μ : FiniteMeasure E} (h : 1 ≤ μ.mass) :
    dil t μ = μ.mass⁻¹ • μ.map (fun x => t • x) := by
  unfold dil
  rw [normalize_toFinite_of_one_le h, min_eq_right h, one_smul,
    FiniteMeasure.map_smul _ (by fun_prop : Continuous fun x : E => t • x).aemeasurable]

end Emp

section Emp6

theorem emp_dil (n M a b : ℝ) (hn : 0 < n) (hnM : n ≤ M) (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Set (Fin 6 → ℤ)) (hS : S.Finite) (hcard : (hS.toFinset.card : ℝ) = M) :
    (M⁻¹).toNNReal • ∑ x ∈ hS.toFinset,
        (show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
          ⟨Measure.dirac (b⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩) =
      dil (a / b) ((n⁻¹).toNNReal • ∑ x ∈ hS.toFinset,
        (show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
          ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩)) := by
  have hM : 0 < M := lt_of_lt_of_le hn hnM
  set ν : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := ∑ x ∈ hS.toFinset,
        (show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
          ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩) with hν
  have hmν : (ν.mass : ℝ) = M := by
    rw [hν, mass_cloud]; exact_mod_cast hcard
  have hmμ : (((n⁻¹).toNNReal • ν).mass : ℝ) = n⁻¹ * M := by
    rw [mass_smul_eq, NNReal.coe_mul, hmν, Real.coe_toNNReal _ (by positivity)]
  have h1 : 1 ≤ ((n⁻¹).toNNReal • ν).mass := by
    rw [← NNReal.coe_le_coe, hmμ, NNReal.coe_one, ← div_eq_inv_mul, le_div_iff₀ hn]; linarith
  rw [dil_of_one_le_mass _ h1, FiniteMeasure.map_smul _ (by fun_prop : Continuous fun x :
    EuclideanSpace ℝ (Fin 6) => (a / b) • x).aemeasurable, hν, map_cloud _ _ (by fun_prop),
    smul_smul]
  have hcong : (∑ x ∈ hS.toFinset, (show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
        ⟨Measure.dirac ((a / b) • (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ)))),
          inferInstance⟩)) = ∑ x ∈ hS.toFinset,
        (show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
          ⟨Measure.dirac (b⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    apply Subtype.ext
    show Measure.dirac _ = Measure.dirac _
    rw [smul_smul]; congr 2; field_simp
  rw [hcong]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_inv, hmμ, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  field_simp

end Emp6

theorem measurableSet_cluster_finite :
    MeasurableSet {ω : Bond → Bool | (cluster ω 0).Finite} := by
  have : {ω : Bond → Bool | (cluster ω 0).Finite} =
      ⋃ A : Finset (Fin 6 → ℤ), {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h => ⟨h.toFinset, by simp⟩, fun ⟨A, hA⟩ => ?_⟩
    rw [hA]; exact A.finite_toSet
  rw [this]
  exact MeasurableSet.iUnion fun A => measurableSet_cluster_eq 0 _

theorem measurable_dite_cluster {β : Type*} [MeasurableSpace β]
    (g : (S : Set (Fin 6 → ℤ)) → S.Finite → β) (d : β) :
    Measurable fun ω : Bond → Bool => if h : (cluster ω 0).Finite then g (cluster ω 0) h else d := by
  let ψ : (Bond → Bool) → Finset (Fin 6 → ℤ) := fun ω =>
    if h : (cluster ω 0).Finite then h.toFinset else ∅
  have hψ : Measurable ψ := by
    refine measurable_to_countable' fun A => ?_
    have : ψ ⁻¹' {A} = {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∪
        {ω | ¬ (cluster ω 0).Finite ∧ A = ∅} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq, ψ]
      by_cases h : (cluster ω 0).Finite
      · simp only [h, dite_true, not_true_eq_false, false_and, or_false]
        constructor
        · intro hA; rw [← hA]; simp
        · intro hA; exact Finset.coe_injective (by rw [Set.Finite.coe_toFinset]; exact hA)
      · simp only [h, dite_false, not_false_eq_true, true_and]
        constructor
        · intro hA; right; exact hA.symm
        · rintro (hA | hA)
          · exact absurd (hA ▸ A.finite_toSet) h
          · exact hA.symm
    rw [this]
    refine (measurableSet_cluster_eq 0 _).union ?_
    by_cases hA : A = ∅
    · simp only [hA, and_true]
      exact measurableSet_cluster_finite.compl
    · simp [hA]
  let Φ : Finset (Fin 6 → ℤ) → β := fun A => g (A : Set (Fin 6 → ℤ)) A.finite_toSet
  have heq : (fun ω : Bond → Bool => if h : (cluster ω 0).Finite then g (cluster ω 0) h else d) =
      Set.piecewise {ω | (cluster ω 0).Finite} (Φ ∘ ψ) (fun _ => d) := by
    funext ω
    by_cases h : (cluster ω 0).Finite
    · simp only [h, dite_true, Set.piecewise, Set.mem_ofPred_eq, Function.comp_apply, Φ, ψ]
      congr
      simp
    · simp [h, Set.piecewise]
  rw [heq]
  exact Measurable.piecewise measurableSet_cluster_finite
    (Measurable.of_discrete.comp hψ) measurable_const

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem lim_dens_zero (P : Measure (ProbabilityMeasure E)) [IsProbabilityMeasure P]
    (Ψ : ℝ → ProbabilityMeasure E → FiniteMeasure E) (hΨ : ∀ u, Continuous (Ψ u))
    (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Ioi 1)) (hw0 : ∀ u > (1 : ℝ), 0 ≤ w u)
    (dens : (FiniteMeasure E →ᵇ ℝ) → ℝ → ℝ)
    (hdens : ∀ F u, dens F u = w u * ∫ m, F (Ψ u m) ∂P)
    (hint : ∀ F, IntegrableOn (dens F) (Set.Ioi 1))
    (H : ℕ → FiniteMeasure E →ᵇ ℝ) (C : ℝ) (hC : ∀ k μ, |H k μ| ≤ C)
    (hlim : ∀ μ, Tendsto (fun k => H k μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ u in Set.Ioi 1, dens (H k) u) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have key := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    (F := fun k u => dens (H k) u) (f := fun _ => (0 : ℝ)) (bound := fun u => C * w u)
    (fun k => (hint (H k)).aestronglyMeasurable) (hw_int.const_mul C) ?_ ?_
  · simpa using key
  · intro k
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [hdens, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 u hu), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hw0 u hu)
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun m => H k (Ψ u m)) (C := C)
      (Eventually.of_forall fun m => by simpa [Real.norm_eq_abs] using hC k (Ψ u m))
    simpa [Real.norm_eq_abs] using this
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have hin : Tendsto (fun k => ∫ m, H k (Ψ u m) ∂P) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := P)
        (F := fun k m => H k (Ψ u m)) (f := fun _ => (0 : ℝ)) (bound := fun _ => C)
        (fun k => ((H k).continuous.comp (hΨ u)).aestronglyMeasurable) (integrable_const C)
        (fun k => Eventually.of_forall fun m => by simpa [Real.norm_eq_abs] using hC k (Ψ u m))
        (Eventually.of_forall fun m => hlim (Ψ u m))
      simpa using this
    simp only [hdens]
    simpa using hin.const_mul (w u)

theorem exists_cutoff {X : Type*} [TopologicalSpace X] (m : X → ℝ) (hm : Continuous m) (B : ℝ) :
    ∃ χ : X →ᵇ ℝ, (∀ μ, 0 ≤ χ μ ∧ χ μ ≤ 1) ∧ (∀ μ, m μ ≤ B → χ μ = 1) ∧
      (∀ μ, B + 1 ≤ m μ → χ μ = 0) := by
  have hc : Continuous fun μ => max 0 (min 1 (B + 1 - m μ)) := by fun_prop
  have hg : ∀ μ, 0 ≤ max 0 (min 1 (B + 1 - m μ)) ∧ max 0 (min 1 (B + 1 - m μ)) ≤ 1 := fun μ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨_, hc⟩ 1 ?_, hg, ?_, ?_⟩
  · intro x y
    show dist (max 0 (min 1 (B + 1 - m x))) (max 0 (min 1 (B + 1 - m y))) ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hg x, hg y]
  · intro μ h
    show max 0 (min 1 (B + 1 - m μ)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · intro μ h
    show max 0 (min 1 (B + 1 - m μ)) = 0
    rw [max_eq_left]
    exact (min_le_right _ _).trans (by linarith)

theorem sandwich {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : ℕ → Measure X) [∀ n, IsFiniteMeasure (ν n)]
    (Λ : (X →ᵇ ℝ) → ℝ) (Gn : ℕ → X → ℝ) (Gb : X →ᵇ ℝ) (hGn : ∀ n, Measurable (Gn n))
    (C : ℝ) (hGnb : ∀ n x, |Gn n x| ≤ C)
    (hΛ : ∀ F : X →ᵇ ℝ, Tendsto (fun n => ∫ x, F x ∂ν n) atTop (𝓝 (Λ F)))
    (h : ∀ ε > 0, ∃ H1 H2 : X →ᵇ ℝ, Λ H1 + Λ H2 < ε ∧
      ∀ᶠ n in atTop, ∀ x, |Gn n x - Gb x| ≤ H1 x + H2 x) :
    Tendsto (fun n => ∫ x, Gn n x ∂ν n - ∫ x, Gb x ∂ν n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H1, H2, hs, hb⟩ := h ε hε
  have hT : Tendsto (fun n => ∫ x, H1 x ∂ν n + ∫ x, H2 x ∂ν n) atTop (𝓝 (Λ H1 + Λ H2)) :=
    (hΛ H1).add (hΛ H2)
  have hev := hT.eventually (gt_mem_nhds hs)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and hb)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hint : Integrable (Gn n) (ν n) :=
    Integrable.of_bound (hGn n).aestronglyMeasurable C
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hGnb n x)
  have hi := norm_integral_le_of_norm_le
    (f := fun x => Gn n x - Gb x) (g := fun x => H1 x + H2 x) (μ := ν n)
    ((H1.integrable (ν n)).add (H2.integrable (ν n)))
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h2 x)
  rw [integral_sub hint (Gb.integrable (ν n)), integral_add (H1.integrable (ν n))
    (H2.integrable (ν n))] at hi
  rw [Real.dist_eq, sub_zero]
  have : |∫ x, Gn n x ∂ν n - ∫ x, Gb x ∂ν n| ≤ ∫ x, H1 x ∂ν n + ∫ x, H2 x ∂ν n := by
    simpa [Real.norm_eq_abs] using hi
  linarith

theorem exists_modulus {X : Type*} [TopologicalSpace X] (D : ℝ → X → X)
    (hD : Continuous fun p : ℝ × X => D p.1 p.2) (F : X →ᵇ ℝ) :
    ∃ Θ : ℝ → X →ᵇ ℝ, (∀ η μ, 0 ≤ Θ η μ ∧ Θ η μ ≤ 2 * ‖F‖) ∧
      (∀ η μ s s', s ∈ Set.Icc (0 : ℝ) 2 → s' ∈ Set.Icc (0 : ℝ) 2 → |s - s'| ≤ η →
        |F (D s μ) - F (D s' μ)| ≤ Θ η μ) ∧
      ∀ μ, Tendsto (fun k : ℕ => Θ (1 / ((k : ℝ) + 1)) μ) atTop (𝓝 0) := by
  let K : ℝ → Set (ℝ × ℝ) := fun η =>
    (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) ∩ {p | |p.1 - p.2| ≤ η}
  have hK : ∀ η, IsCompact (K η) := fun η =>
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (by fun_prop) continuous_const)
  let f : X → ℝ × ℝ → ℝ := fun μ p => |F (D p.1 μ) - F (D p.2 μ)|
  have hf : Continuous (Function.uncurry f) := by
    have h1 : Continuous fun q : X × (ℝ × ℝ) => D q.2.1 q.1 :=
      hD.comp (by fun_prop : Continuous fun q : X × (ℝ × ℝ) => (q.2.1, q.1))
    have h2 : Continuous fun q : X × (ℝ × ℝ) => D q.2.2 q.1 :=
      hD.comp (by fun_prop : Continuous fun q : X × (ℝ × ℝ) => (q.2.2, q.1))
    exact ((F.continuous.comp h1).sub (F.continuous.comp h2)).abs
  have hfb : ∀ μ p, f μ p ≤ 2 * ‖F‖ := fun μ p => by
    have a := F.norm_coe_le_norm (D p.1 μ)
    have b := F.norm_coe_le_norm (D p.2 μ)
    simp only [f, Real.norm_eq_abs] at a b ⊢
    calc |F (D p.1 μ) - F (D p.2 μ)| ≤ |F (D p.1 μ)| + |F (D p.2 μ)| := abs_sub _ _
      _ ≤ 2 * ‖F‖ := by linarith
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  let Θ0 : ℝ → X → ℝ := fun η μ => sSup (f μ '' K η)
  have hΘc : ∀ η, Continuous (Θ0 η) := fun η => (hK η).continuous_sSup hf
  have hΘb : ∀ η μ, 0 ≤ Θ0 η μ ∧ Θ0 η μ ≤ 2 * ‖F‖ := fun η μ => by
    refine ⟨Real.sSup_nonneg ?_, Real.sSup_le ?_ (by positivity)⟩
    · rintro _ ⟨p, _, rfl⟩; exact abs_nonneg _
    · rintro _ ⟨p, _, rfl⟩; exact hfb μ p
  refine ⟨fun η => BoundedContinuousFunction.mkOfBound ⟨Θ0 η, hΘc η⟩ (2 * ‖F‖) ?_, ?_, ?_, ?_⟩
  · intro x y
    show dist (Θ0 η x) (Θ0 η y) ≤ 2 * ‖F‖
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hΘb η x, hΘb η y]
  · intro η μ; exact hΘb η μ
  · intro η μ s s' hs hs' hss
    show f μ (s, s') ≤ Θ0 η μ
    refine le_csSup ⟨2 * ‖F‖, ?_⟩ ⟨(s, s'), ⟨⟨hs, hs'⟩, hss⟩, rfl⟩
    rintro _ ⟨p, _, rfl⟩; exact hfb μ p
  · intro μ
    have hu : UniformContinuousOn (fun s : ℝ => F (D s μ)) (Set.Icc (0 : ℝ) 2) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (F.continuous.comp (hD.comp (by fun_prop : Continuous fun s : ℝ => (s, μ)))).continuousOn
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun k hk => ?_⟩
    have hη : 1 / ((k : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have : (1 / δ : ℝ) < k := hN.trans_le (by exact_mod_cast hk)
      rw [div_lt_iff₀ hδ] at this
      nlinarith
    have h0 := (hΘb (1 / ((k : ℝ) + 1)) μ).1
    show dist (Θ0 (1 / ((k : ℝ) + 1)) μ) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    have : Θ0 (1 / ((k : ℝ) + 1)) μ ≤ ε / 2 := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, rfl⟩
      have := h p.1 hp1 p.2 hp2 (by rw [Real.dist_eq]; exact lt_of_le_of_lt hp3 hη)
      rw [Real.dist_eq] at this
      exact this.le
    linarith

theorem core {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : ℕ → Measure X) [∀ n, IsFiniteMeasure (ν n)]
    (Λ : (X →ᵇ ℝ) → ℝ)
    (hΛ : ∀ F : X →ᵇ ℝ, Tendsto (fun n => ∫ x, F x ∂ν n) atTop (𝓝 (Λ F)))
    (hΛ0 : ∀ (H : ℕ → X →ᵇ ℝ) (C : ℝ), (∀ k μ, |H k μ| ≤ C) →
      (∀ μ, Tendsto (fun k => H k μ) atTop (𝓝 0)) → Tendsto (fun k => Λ (H k)) atTop (𝓝 0))
    (D : ℝ → X → X) (hD : Continuous fun p : ℝ × X => D p.1 p.2)
    (m : X → ℝ) (hm : Continuous m)
    (F : X →ᵇ ℝ) (τ : X → ℝ) (Gb : X →ᵇ ℝ) (hGb : ∀ μ, Gb μ = F (D (τ μ) μ))
    (t : ℕ → X → ℝ) (hGn : ∀ n, Measurable fun μ => F (D (t n μ) μ))
    (hbd : ∀ B η : ℝ, 0 ≤ B → 0 < η → η ≤ 1 → ∃ N : ℕ, ∀ n ≥ N, ∀ μ, m μ ≤ B + 1 →
      t n μ ∈ Set.Icc (0 : ℝ) 2 ∧ τ μ ∈ Set.Icc (0 : ℝ) 2 ∧ |t n μ - τ μ| ≤ η) :
    Tendsto (fun n => ∫ μ, F (D (t n μ) μ) ∂ν n) atTop (𝓝 (Λ Gb)) := by
  have hdiff : Tendsto (fun n => ∫ μ, F (D (t n μ) μ) ∂ν n - ∫ μ, Gb μ ∂ν n) atTop (𝓝 0) := by
    refine sandwich ν Λ (fun n μ => F (D (t n μ) μ)) Gb hGn ‖F‖
      (fun n μ => by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm (D (t n μ) μ)) hΛ ?_
    intro ε hε
    obtain ⟨Θ, hΘ0, hΘ1, hΘ2⟩ := exists_modulus D hD F
    choose χ hχ0 hχ1 hχ2 using fun B : ℕ => exists_cutoff m hm (B : ℝ)
    have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
    -- the tail part
    let H2 : ℕ → X →ᵇ ℝ := fun k => (2 * ‖F‖) • (1 - χ k)
    have hH2 : ∀ k μ, H2 k μ = 2 * ‖F‖ * (1 - χ k μ) := fun k μ => by
      simp [H2]
    have hH2b : ∀ k μ, |H2 k μ| ≤ 2 * ‖F‖ := fun k μ => by
      rw [hH2, abs_of_nonneg (mul_nonneg (by positivity) (by linarith [(hχ0 k μ).2]))]
      nlinarith [(hχ0 k μ).1]
    have hH2l : ∀ μ, Tendsto (fun k => H2 k μ) atTop (𝓝 0) := by
      intro μ
      obtain ⟨K, hK⟩ := exists_nat_ge (m μ)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
      show 0 = H2 k μ
      rw [hH2, hχ1 k μ (hK.trans (by exact_mod_cast hk))]; ring
    obtain ⟨k0, hk0⟩ := (eventually_atTop.1 (((hΛ0 H2 _ hH2b hH2l).eventually
      (gt_mem_nhds (half_pos hε))))).imp fun k hk => hk k le_rfl
    -- the modulus part
    let H1 : ℕ → X →ᵇ ℝ := fun j => Θ (1 / ((j : ℝ) + 1)) * χ k0
    have hH1b : ∀ j μ, |H1 j μ| ≤ 2 * ‖F‖ := fun j μ => by
      have h1 := hΘ0 (1 / ((j : ℝ) + 1)) μ
      have h2 := hχ0 k0 μ
      show |Θ (1 / ((j : ℝ) + 1)) μ * χ k0 μ| ≤ _
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hH1l : ∀ μ, Tendsto (fun j => H1 j μ) atTop (𝓝 0) := by
      intro μ
      have := (hΘ2 μ).mul_const (χ k0 μ)
      rw [zero_mul] at this
      exact this
    obtain ⟨j0, hj0⟩ := (eventually_atTop.1 (((hΛ0 H1 _ hH1b hH1l).eventually
      (gt_mem_nhds (half_pos hε))))).imp fun k hk => hk k le_rfl
    refine ⟨H1 j0, H2 k0, by linarith, ?_⟩
    have hη0 : (0 : ℝ) < 1 / ((j0 : ℝ) + 1) := by positivity
    have hη1 : 1 / ((j0 : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j0 : (0 : ℝ) ≤ j0)]
    obtain ⟨N, hN⟩ := hbd (k0 : ℝ) _ (Nat.cast_nonneg _) hη0 hη1
    refine eventually_atTop.2 ⟨N, fun n hn μ => ?_⟩
    have hAbs : |F (D (t n μ) μ) - Gb μ| ≤ 2 * ‖F‖ := by
      rw [hGb]
      have a := F.norm_coe_le_norm (D (t n μ) μ)
      have b := F.norm_coe_le_norm (D (τ μ) μ)
      simp only [Real.norm_eq_abs] at a b
      calc _ ≤ |F (D (t n μ) μ)| + |F (D (τ μ) μ)| := abs_sub _ _
        _ ≤ _ := by linarith
    show |F (D (t n μ) μ) - Gb μ| ≤ Θ (1 / ((j0 : ℝ) + 1)) μ * χ k0 μ + 2 * ‖F‖ * (1 - χ k0 μ)
    by_cases hmu : m μ ≤ (k0 : ℝ) + 1
    · obtain ⟨ht, hτ, hd⟩ := hN n hn μ hmu
      have h1 := hΘ1 (1 / ((j0 : ℝ) + 1)) μ _ _ ht hτ hd
      rw [hGb]
      have h2 := hΘ0 (1 / ((j0 : ℝ) + 1)) μ
      have h3 := hχ0 k0 μ
      nlinarith [h2.1, h2.2, h3.1, h3.2]
    · have hz := hχ2 k0 μ (by linarith [not_le.1 hmu])
      rw [hz]; linarith
  have := hdiff.add (hΛ Gb)
  simpa using this

end Auxiliary801

end Z6
