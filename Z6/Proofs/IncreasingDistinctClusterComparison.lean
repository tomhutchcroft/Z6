module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters

/-!
# Sequential exposure and comparison for increasing cluster tests

We use the survival law only for the distinct-cluster bound. For the product bound, integrating
over upper level sets extends event Harris to nonnegative tests without any finiteness assumption.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private theorem upper_lintegral_le {Ω : Type*} [MeasurableSpace Ω] [Preorder Ω]
    {μ ν : Measure Ω} {c : ℝ≥0∞}
    (h : ∀ A : Set Ω, IsUpperSet A → MeasurableSet A → c * μ A ≤ ν A)
    {f : Ω → ℝ≥0∞} (hf : Monotone f) (hm : Measurable f) :
    c * (∫⁻ ω, f ω ∂μ) ≤ ∫⁻ ω, f ω ∂ν := by
  have ht : Antitone (fun t : ℝ => μ {ω | ENNReal.ofReal t ≤ f ω}) :=
    fun _ _ hab => measure_mono fun _ hω => (ENNReal.ofReal_le_ofReal hab).trans hω
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hm.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le ν hm.aemeasurable,
    ← lintegral_const_mul c ht.measurable]
  exact lintegral_mono fun _ => h _ (fun _ _ hab ha => le_trans ha (hf hab))
    (measurableSet_le measurable_const hm)

private theorem harris_lintegral_pair (L : ℕ) (β : ℝ≥0) {f g : (Bond → Bool) → ℝ≥0∞}
    (hf : Monotone f) (hg : Monotone g) (hmf : Measurable f) (hmg : Measurable g) :
    (∫⁻ ω, f ω ∂percolationMeasure L β) * (∫⁻ ω, g ω ∂percolationMeasure L β) ≤
      ∫⁻ ω, f ω * g ω ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  change (∫⁻ ω, f ω ∂μ) * (∫⁻ ω, g ω ∂μ) ≤ ∫⁻ ω, (f * g) ω ∂μ
  rw [← lintegral_withDensity_eq_lintegral_mul μ hmf hmg]
  refine upper_lintegral_le ?_ hg hmg
  intro A hA hmA
  rw [withDensity_apply _ hmA, mul_comm]
  refine upper_lintegral_le ?_ hf hmf
  intro B hB hmB
  rw [Measure.restrict_apply hmB, Set.inter_comm]
  have h := percolationMeasure_harris_events L β hA hB hmA hmB
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top μ A)
    (measure_ne_top μ B)) (measure_ne_top μ (A ∩ B))).mp
  rw [ENNReal.toReal_mul]
  exact h

private theorem harris_lintegral_prod (L : ℕ) (β : ℝ≥0) {ι : Type*}
    (s : Finset ι) (f : ι → (Bond → Bool) → ℝ≥0∞)
    (hf : ∀ i, Monotone (f i)) (hm : ∀ i, Measurable (f i)) :
    (∏ i ∈ s, ∫⁻ ω, f i ω ∂percolationMeasure L β) ≤
      ∫⁻ ω, ∏ i ∈ s, f i ω ∂percolationMeasure L β := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    refine (mul_le_mul_right ih _).trans (harris_lintegral_pair L β (hf i) ?_ (hm i) ?_)
    · exact fun _ _ hab => Finset.prod_le_prod fun j _ => hf j hab
    · exact Finset.measurable_fun_prod s fun j _ => hm j

private theorem shape_monotone_measurable (D : Set (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :
    let σ := fun (ω : Bond → Bool) (e : Bond) => if ∀ x ∈ e.1, x ∈ D then ω e else false
    let A := fun ω => cluster (σ ω) v
    let K := fun ω => (A ω, {e : Bond | σ ω e = true ∧ ∀ x ∈ e.1, x ∈ A ω})
    Monotone K ∧ Measurable K := by
  intro σ A K
  have hσ : Monotone σ := by
    intro ω ω' h e
    by_cases he : ∀ x ∈ e.1, x ∈ D
    · simpa only [σ, ite_eq_left he] using h e
    · simp only [σ, ite_eq_right he, le_refl]
  have hmσ : Measurable σ := by
    refine measurable_pi_iff.mpr fun e => ?_
    by_cases he : ∀ x ∈ e.1, x ∈ D
    · simp only [σ, ite_eq_left he]
      exact measurable_pi_apply e
    · simp only [σ, ite_eq_right he]
      exact measurable_const
  have hmA : Measurable A := (Bridge.measurable_cluster v).comp hmσ
  constructor
  · intro ω ω' h
    have hA : A ω ⊆ A ω' := cluster_mono (hσ h) v
    exact ⟨hA, fun e he => ⟨Bool.le_iff_imp.mp (hσ h e) he.1, fun x hx => hA (he.2 x hx)⟩⟩
  · refine hmA.prodMk (measurable_set_iff.mpr fun e => ?_)
    exact ((measurable_pi_iff.mp hmσ e).eq_const true).and
      (Measurable.forall fun x => measurable_const.imp (hmA.mem (a := x)))

-- Preserve the names of the two hypotheses quantified inside the coupling premise.
set_option linter.unusedVariables false in
/-- The exposure coupling is used for the distinct-cluster bound. The product comparison follows from
Harris on the original configuration. -/
theorem increasing_distinct_cluster_comparison_of_inputs
    (h_sequential_cluster_exposure_coupling :
      ∀ (L : ℕ) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ)
        (D : Set (Fin 6 → ℤ)) (r : Fin m → Fin 6 → ℤ) (hr : ∀ i, r i ∈ D),
        let μ := percolationMeasure L β
        let shape := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (i : Fin m) =>
          let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ S then ω e else false
          let A := {x | r i ∈ S ∧ x ∈ cluster σ (r i)}
          (A, {e : Bond | σ e = true ∧ ∀ x ∈ e.1, x ∈ A})
        let killed := fun (ω : Fin m → Bond → Bool) (i : Fin m) =>
          let available := ((List.finRange m).take i.val).foldl
            (fun S j => S \ (shape S (ω j) j).1) D
          shape available (ω i) i
        let joint := fun (ω : Bond → Bool) i => shape D ω i
        let indep := Measure.pi (fun _ : Fin m => μ)
        (∀ ω i, killed ω i ≤ shape D (ω i) i) ∧
        (∀ f : (Fin m → Set (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞, Measurable f →
          (∫⁻ ω in {ω | ∀ i, (killed ω i).1.Nonempty}, f (killed ω) ∂indep) =
            ∫⁻ ω in {ω | Function.Injective fun i => (joint ω i).1}, f (joint ω) ∂μ))
    (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ}
    (D : Set (Fin 6 → ℤ)) (r : Fin m → Fin 6 → ℤ) (hr : ∀ j, r j ∈ D) :
    let μ := percolationMeasure L β
    let shape := fun (ω : Bond → Bool) (j : Fin m) =>
      let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
      let A := cluster σ (r j)
      (A, {e : Bond | σ e = true ∧ ∀ x ∈ e.1, x ∈ A})
    let distinct := fun ω => Function.Injective (fun j => (shape ω j).1)
    let independent := fun (ω : Fin m → Bond → Bool) j => shape (ω j) j
    (∀ f : (Fin m → Set (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞, Monotone f →
      Measurable f →
      (∫⁻ ω in {ω | distinct ω}, f (shape ω) ∂μ) ≤
        ∫⁻ ω, f (independent ω) ∂Measure.pi (fun _ : Fin m => μ)) ∧
    (∀ f : Fin m → Set (Fin 6 → ℤ) × Set Bond → ℝ≥0∞,
      (∀ j, Monotone (f j)) → (∀ j, Measurable (f j)) →
      (∏ j, ∫⁻ ω, f j (shape ω j) ∂μ) ≤ ∫⁻ ω, ∏ j, f j (shape ω j) ∂μ) := by
  intro μ shape distinct independent
  constructor
  · intro f hf hm
    obtain ⟨hkill, hlaw⟩ := h_sequential_cluster_exposure_coupling L β hβ m D r hr
    simp only [hr, true_and, Set.ofPred_mem_eq] at hkill hlaw
    refine (hlaw f hm).symm.le.trans ?_
    exact lintegral_mono' Measure.restrict_le_self fun ω => hf (hkill ω)
  · intro f hf hm
    exact harris_lintegral_prod L β Finset.univ (fun j ω => f j (shape ω j))
      (fun j => (hf j).comp (shape_monotone_measurable D (r j)).1)
      (fun j => (hm j).comp (shape_monotone_measurable D (r j)).2)

end Z6
