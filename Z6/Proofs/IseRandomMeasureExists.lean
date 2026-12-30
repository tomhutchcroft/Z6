/-
Parts of this file are adapted, with changes, from:
* lean/Z6/ISE/ISEExists.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/ISE/LabelSequence.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
import Z6.Proofs.IseRandomMeasureExistsAux
import TauCeti.Probability.DeFinetti
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Existence of the random ISE measure

The finite labelled laws are constructed from the edge-length density and independent Gaussian
displacements. Deleting a leaf gives the preceding law, so Kolmogorov extension and de Finetti
apply.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology
universe u

namespace Z6
namespace Auxiliary82

open Finset ProbabilityTheory
open scoped Classical
noncomputable section

private def exponential (k x : Space) : ℂ :=
  Complex.exp ((inner ℝ x k : ℂ) * Complex.I)

private theorem continuous_exponential (k : Space) : Continuous (exponential k) := by
  unfold exponential
  fun_prop

private theorem norm_exponential (k x : Space) : ‖exponential k x‖ = 1 := by
  simp [exponential, Complex.norm_exp]

private def expTest {ι : Type*} [Fintype ι] (k x : ι → Space) : ℂ :=
  ∏ i, exponential (k i) (x i)

private theorem continuous_expTest {ι : Type*} [Fintype ι] (k : ι → Space) :
    Continuous (expTest k) :=
  continuous_finsetProd _ fun i _ => (continuous_exponential (k i)).comp (continuous_apply i)

private theorem norm_expTest {ι : Type*} [Fintype ι] (k x : ι → Space) : ‖expTest k x‖ = 1 := by
  simp [expTest, norm_prod, norm_exponential]

private theorem integrable_expTest {ι : Type*} [Fintype ι] (k : ι → Space)
    (μ : Measure (ι → Space)) [IsFiniteMeasure μ] : Integrable (expTest k) μ :=
  Integrable.of_bound (continuous_expTest k).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_expTest k x).le)

private theorem ext_expTest {ι : Type*} [Fintype ι] {μ ν : Measure (ι → Space)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k, ∫ x, expTest k x ∂μ = ∫ x, expTest k x ∂ν) : μ = ν := by
  let e := MeasurableEquiv.toLp 2 (ι → Space)
  apply e.measurableEmbedding.map_injective
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFun
  funext k
  rw [charFun_apply, charFun_apply, integral_map_equiv e, integral_map_equiv e]
  have he (x : ι → Space) : Complex.exp ((inner ℝ (e x) k : ℂ) * Complex.I) =
      expTest (e.symm k) x := by
    rw [PiLp.inner_apply]
    simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rfl
  simp_rw [he]
  exact h _

private def labels {ι : Type*} (H : Finset (Finset ι))
    (p : (H → ℝ) × (H → Space)) (i : ι) : Space :=
  ∑ B : H, if i ∈ B.val then Real.sqrt (p.1 B / 6) • p.2 B else 0

private theorem continuous_labels {ι : Type*} (H : Finset (Finset ι)) :
    Continuous (labels H) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun B _ => ?_
  by_cases h : i ∈ B.val <;> simp only [h, ite_true, ite_false] <;> fun_prop

private def treeLaw {ι : Type*} (H : Finset (Finset ι)) : Measure (ι → Space) :=
  ((lengthLaw H).prod (Measure.pi fun _ : H => stdGaussian Space)).map (labels H)

private instance {ι : Type*} (H : Finset (Finset ι)) : IsFiniteMeasure (treeLaw H) :=
  Measure.isFiniteMeasure_map _ _

private theorem treeLaw_mass {ι : Type*} [Fintype ι] (H : Finset (Finset ι)) :
    treeLaw H Set.univ = lengthLaw H Set.univ := by
  rw [treeLaw, Measure.map_apply (continuous_labels H).measurable MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := Measure.pi fun _ : H => stdGaussian Space), mul_one]

private theorem expTest_labels {ι : Type*} [Fintype ι] (H : Finset (Finset ι))
    (k : ι → Space) (l : H → ℝ) (x : H → Space) :
    expTest k (labels H (l, x)) =
      ∏ B : H, exponential (∑ i ∈ B.val, k i) (Real.sqrt (l B / 6) • x B) := by
  simp only [expTest, exponential, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 3
  simp only [labels, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  calc
    _ = ∑ i ∈ univ.filter (· ∈ B.val), inner ℝ (Real.sqrt (l B / 6) • x B) (k i) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h : i ∈ B.val <;> simp [h]
    _ = _ := by rw [Finset.filter_mem_eq_inter, Finset.univ_inter, inner_sum]

private theorem integral_edge {t : ℝ} (ht : 0 ≤ t) (k : Space) :
    (∫ x, exponential k (Real.sqrt (t / 6) • x) ∂stdGaussian Space) =
      (Real.exp (-t * ‖k‖ ^ 2 / 12) : ℂ) := by
  have h (x : Space) :
      exponential k (Real.sqrt (t / 6) • x) = exponential (Real.sqrt (t / 6) • k) x := by
    simp [exponential, real_inner_smul_left, real_inner_smul_right]
  simp_rw [h]
  change charFun (stdGaussian Space) _ = _
  rw [charFun_stdGaussian, Complex.ofReal_exp, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  norm_cast
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

private theorem integral_treeLaw {ι : Type*} [Fintype ι] (H : Finset (Finset ι))
    (k : ι → Space) :
    (∫ x, expTest k x ∂treeLaw H) = ((treeMoment H k).toReal : ℂ) := by
  rw [treeLaw, integral_map (continuous_labels H).measurable.aemeasurable
      (continuous_expTest k).aestronglyMeasurable]
  have hI : Integrable (fun p => expTest k (labels H p))
      ((lengthLaw H).prod (Measure.pi fun _ : H => stdGaussian Space)) :=
    Integrable.of_bound ((continuous_expTest k).comp (continuous_labels H)).aestronglyMeasurable 1
      (Eventually.of_forall fun p => (norm_expTest k _).le)
  rw [integral_prod _ hI, treeMoment_toReal, ← integral_complex_ofReal]
  refine integral_congr_ae ((lengthLaw_pos (E := H)).mono fun l hl => ?_)
  simp_rw [expTest_labels H k l]
  rw [integral_fintype_prod_eq_prod (fun B : H => fun y : Space =>
    exponential (∑ i ∈ B.val, k i) (Real.sqrt (l B / 6) • y))]
  have hB (B : H) := integral_edge (hl B).le (∑ i ∈ B.val, k i)
  simp_rw [hB]
  rw [weight_eq_prod, Complex.ofReal_prod]

private def finiteLaw (ι : Type) [Fintype ι] : Measure (ι → Space) :=
  if Nonempty ι then ∑ H : Shapes ι, treeLaw H.val else Measure.dirac 0

private instance (ι : Type) [Fintype ι] : IsFiniteMeasure (finiteLaw ι) := by
  unfold finiteLaw
  split <;> infer_instance

private theorem integral_finiteLaw {ι : Type} [Fintype ι] [Nonempty ι]
    (k : ι → Space) :
    (∫ x, expTest k x ∂finiteLaw ι) = ((∑ H : Shapes ι, treeMoment H.val k).toReal : ℂ) := by
  rw [finiteLaw, ite_eq_left (inferInstance : Nonempty ι),
    integral_finsetSum_measure (fun _ _ => integrable_expTest _ _),
    ENNReal.toReal_sum (fun H _ => treeMoment_ne_top H.val k), Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun H _ => integral_treeLaw H.val k

private theorem measurable_select {ι κ : Type*} (e : ι → κ) :
    Measurable (fun x : κ → Space => fun i => x (e i)) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

private theorem finiteLaw_relabel {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) : (finiteLaw κ).map (fun x i => x (e i)) = finiteLaw ι := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : IsEmpty κ := e.symm.isEmpty
    simp [finiteLaw, not_nonempty_iff.mpr h, not_nonempty_iff.mpr (inferInstance : IsEmpty κ),
      Measure.map_dirac]
    rfl
  | inr h =>
    have : Nonempty κ := h.map e
    have := Measure.isFiniteMeasure_map (finiteLaw κ) (fun (x : κ → Space) i => x (e i))
    apply ext_expTest
    intro k
    rw [integral_map (measurable_select e).aemeasurable (continuous_expTest k).aestronglyMeasurable]
    have hk (x : κ → Space) : expTest k (fun i => x (e i)) = expTest (k ∘ e.symm) x := by
      unfold expTest
      exact Fintype.prod_equiv e _ _ (fun i => by simp)
    simp_rw [hk, integral_finiteLaw]
    rw [← (relabelShape e).sum_comp]
    simp [treeMoment_relabel, Function.comp_def]

private theorem finiteLaw_option {ι : Type} [Fintype ι] [Nonempty ι] :
    (finiteLaw (Option ι)).map (fun x i => x (some i)) = finiteLaw ι := by
  have := Measure.isFiniteMeasure_map (finiteLaw (Option ι)) (fun (x : Option ι → Space) i => x (some i))
  apply ext_expTest
  intro k
  rw [integral_map (measurable_select some).aemeasurable (continuous_expTest k).aestronglyMeasurable]
  have hk (x : Option ι → Space) : expTest k (fun i => x (some i)) =
      expTest (fun i => i.elim 0 k) x := by
    simp [expTest, Fintype.prod_option, exponential]
  simp_rw [hk, integral_finiteLaw, treeMoment_option]

private theorem finiteLaw_erase {κ : Type} [Fintype κ] (a : κ)
    [Nonempty {b : κ // b ≠ a}] :
    (finiteLaw κ).map (fun x (b : {b : κ // b ≠ a}) => x b.val) =
      finiteLaw {b : κ // b ≠ a} := by
  let e := Equiv.optionSubtypeNe a
  rw [← finiteLaw_option (ι := {b : κ // b ≠ a}), ← finiteLaw_relabel e,
    Measure.map_map (measurable_select some) (measurable_select e)]
  rfl

private theorem finiteLaw_mass (ι : Type) [Fintype ι] : finiteLaw ι Set.univ = 1 := by
  suffices h : ∀ n : ℕ, ∀ (κ : Type) [Fintype κ], Fintype.card κ = n →
      finiteLaw κ Set.univ = 1 from h _ ι rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ _ hn
    cases isEmpty_or_nonempty κ with
    | inl hempty =>
      simp [finiteLaw, not_nonempty_iff.mpr hempty]
    | inr hne =>
      by_cases h₁ : Fintype.card κ = 1
      · have hc : Fintype.card (Shapes κ) = 1 := by
          rw [Fintype.card_coe]
          exact ShapeCount.card_hierSet_one (by simpa)
        let _ := (Fintype.card_eq_one_iff_nonempty_unique.1 hc).some
        rw [finiteLaw, ite_eq_left hne, Fintype.sum_unique, treeLaw_mass]
        apply lengthLaw_one
        rw [Fintype.card_coe]
        have h := shape_card (default : Shapes κ)
        omega
      · let a : κ := hne.some
        have hc : Fintype.card {b : κ // b ≠ a} + 1 = Fintype.card κ := by
          simpa using Fintype.card_congr (Equiv.optionSubtypeNe a)
        have hp : 0 < Fintype.card κ := Fintype.card_pos
        have : Nonempty {b : κ // b ≠ a} := Fintype.card_pos_iff.1 (by omega)
        have he := congrArg (fun μ => μ Set.univ) (finiteLaw_erase a)
        rw [Measure.map_apply (measurable_select Subtype.val) MeasurableSet.univ, Set.preimage_univ] at he
        exact he.trans (ih _ (by omega) _ rfl)

private instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (finiteLaw ι) :=
  ⟨finiteLaw_mass ι⟩

private theorem finiteLaw_select {ι κ : Type} [Fintype ι] [Fintype κ]
    {e : ι → κ} (he : Function.Injective e) :
    (finiteLaw κ).map (fun x i => x (e i)) = finiteLaw ι := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have ht : (fun (x : κ → Space) (i : ι) => x (e i)) = fun _ => 0 := by
      funext x i
      exact isEmptyElim i
    rw [ht, Measure.map_const, measure_univ, one_smul, finiteLaw, ite_eq_right (not_nonempty_iff.mpr h)]
  | inr h =>
    suffices hmain : ∀ n : ℕ, ∀ (γ : Type) [Fintype γ], Fintype.card γ = n →
        ∀ (f : ι → γ), Function.Injective f →
          (finiteLaw γ).map (fun x i => x (f i)) = finiteLaw ι from hmain _ κ rfl e he
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro γ _ hn f hf
      by_cases hs : Function.Surjective f
      · exact finiteLaw_relabel (Equiv.ofBijective f ⟨hf, hs⟩)
      simp only [Function.Surjective, not_forall] at hs
      obtain ⟨a, ha⟩ := hs
      let g (i : ι) : {b : γ // b ≠ a} := ⟨f i, fun hi => ha ⟨i, hi⟩⟩
      have hg : Function.Injective g := fun i j hij => hf (congrArg Subtype.val hij)
      have : Nonempty {b : γ // b ≠ a} := h.map g
      have hc : Fintype.card {b : γ // b ≠ a} + 1 = Fintype.card γ := by
        simpa using Fintype.card_congr (Equiv.optionSubtypeNe a)
      rw [← ih _ (by omega) _ rfl g hg, ← finiteLaw_erase a,
        Measure.map_map (measurable_select g) (measurable_select Subtype.val)]
      rfl

private def labelFamily (I : Finset ℕ) : Measure (I → Space) := finiteLaw I

private theorem labelFamily_projective : IsProjectiveMeasureFamily (α := fun _ : ℕ => Space)
    labelFamily := by
  intro I J hJI
  exact (finiteLaw_select (e := fun j : J => (⟨j.val, hJI j.property⟩ : I))
    (fun a b h => Subtype.ext (congrArg (fun i : I => i.val) h))).symm

private instance (I : Finset ℕ) : IsProbabilityMeasure (labelFamily I) :=
  inferInstanceAs (IsProbabilityMeasure (finiteLaw I))

private def labelSequence : Measure (ℕ → Space) :=
  projectiveLimit (α := fun _ : ℕ => Space) labelFamily labelFamily_projective

private theorem labelSequence_limit : IsProjectiveLimit (α := fun _ : ℕ => Space)
    labelSequence labelFamily :=
  isProjectiveLimit_projectiveLimit (α := fun _ : ℕ => Space) labelFamily_projective

private instance : IsProbabilityMeasure labelSequence := by
  have h := congrArg (fun μ => μ Set.univ) (labelSequence_limit (∅ : Finset ℕ))
  rw [Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ, Set.preimage_univ] at h
  exact ⟨h.trans measure_univ⟩

private theorem blockLaw_labelSequence {m : ℕ} {k : Fin m → ℕ} (hk : Function.Injective k) :
    labelSequence.map (fun (ω : ℕ → Space) (i : Fin m) => ω (k i)) = finiteLaw (Fin m) := by
  let I : Finset ℕ := Finset.univ.image k
  let e : Fin m → I := fun i => ⟨k i, Finset.mem_image_of_mem k (Finset.mem_univ i)⟩
  have he : Function.Injective e := fun a b h => hk (congrArg Subtype.val h)
  have h := finiteLaw_select he
  rw [← h, ← show labelFamily I = finiteLaw I from rfl, ← labelSequence_limit I,
    Measure.map_map (measurable_select e) (Finset.measurable_restrict _)]
  rfl

private theorem labelSequence_exchangeable :
    TauCeti.Probability.Exchangeable labelSequence (fun (n : ℕ) (ω : ℕ → Space) => ω n) := by
  intro n σ
  have h₁ := blockLaw_labelSequence (k := fun i : Fin n => (σ i).val)
    (Fin.val_injective.comp σ.injective)
  have h₂ := blockLaw_labelSequence (k := fun i : Fin n => i.val) Fin.val_injective
  unfold TauCeti.Probability.prefixLaw
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
  exact h₁.trans h₂.symm

private theorem finiteLaw_transform (q : ℕ) (hq : 1 ≤ q) (k : Fin q → Space) :
    (∫ x, expTest k x ∂finiteLaw (Fin q)) = (iseMomentTransform q k : ℂ) := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.1 (by omega)
  rw [integral_finiteLaw, ENNReal.toReal_sum (fun H _ => treeMoment_ne_top H.val k)]
  congr 1
  simp only [iseMomentTransform, binaryHierarchies_eq_hierSet]
  rw [← Finset.sum_attach (s := ShapeCount.hierSet (Finset.univ : Finset (Fin q)))]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [treeMoment_eq_integral]
  congr 1
  funext l
  rw [weight_eq_prod]
  rfl

private theorem measurable_charFun_measure (k : Space) :
    Measurable (fun m : ProbabilityMeasure Space => charFun (m : Measure Space) k) := by
  let κ : ProbabilityTheory.Kernel (ProbabilityMeasure Space) Space :=
    ⟨fun m => (m : Measure Space), measurable_subtype_coe⟩
  exact (StronglyMeasurable.integral_kernel (κ := κ)
    (continuous_exponential k).stronglyMeasurable).measurable

end
end Auxiliary82

open Auxiliary82 in
/-- **Existence of ISE as a random measure.** There is a law `P` of a random Borel probability measure
on `ℝ⁶` whose `q`-th moment measure is `ν_q` for every `q ≥ 1`, stated through Fourier transforms:
`∫ ∏ᵢ m̂(kᵢ) dP(m) = iseMomentTransform q k` is the Fourier transform of `ν_q` (shapes,
edge-length density `s e^(-s²/2)`, Gaussian edge displacements of covariance `(ℓ/6) I₆`). This is
the existence half of `IsISELaw`. -/
theorem ise_random_measure_exists :
    ∃ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P := by
  have hMix : TauCeti.Probability.MixedIID labelSequence
      (fun (n : ℕ) (ω : ℕ → Space) => ω n) :=
    (TauCeti.Probability.exchangeable_iff_mixedIID
      (fun n => (measurable_pi_apply n).aemeasurable)).1 labelSequence_exchangeable
  obtain ⟨ν, hν⟩ := hMix.exists_mixingRepresentative
  have hm := hν.measurable_mixingRepresentative
  refine ⟨labelSequence.map ν, ⟨inferInstance, ?_⟩⟩
  intro q hq k
  have hk : Measurable (fun m : ProbabilityMeasure Space => ∏ i, charFun (m : Measure Space) (k i)) :=
    Finset.measurable_fun_prod _ (fun i _ => measurable_charFun_measure (k i))
  rw [integral_map hm.aemeasurable hk.aestronglyMeasurable, ← finiteLaw_transform q hq k]
  have hP (ω : ℕ → Space) :
      (∫ x, expTest k x ∂(Measure.pi fun _ : Fin q => (ν ω : Measure Space))) =
        ∏ i, charFun (ν ω : Measure Space) (k i) :=
    integral_fintype_prod_eq_prod (fun i => exponential (k i))
  simp_rw [← hP]
  have hmix := hν.blockLaw_eq_mixture (k := fun i : Fin q => i.val) Fin.val_injective
  rw [TauCeti.Probability.blockLaw_def, blockLaw_labelSequence Fin.val_injective] at hmix
  have hKm := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
    (fun _ : Fin q => ν) (fun _ => hm)
  have hI : Integrable (expTest k) (labelSequence.bind
      fun ω => (ProbabilityMeasure.pi fun _ : Fin q => ν ω).toMeasure) := by
    rw [← hmix]
    exact integrable_expTest _ _
  have hbind := Measure.integral_bind hKm.aemeasurable hI
  simp only [ProbabilityMeasure.toMeasure_pi] at hbind
  rw [← hbind]
  exact congrArg (fun μ => ∫ x, expTest k x ∂μ) hmix.symm

end Z6
