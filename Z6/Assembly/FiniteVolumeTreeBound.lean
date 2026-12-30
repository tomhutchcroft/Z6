module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.FiniteVolumeTreeBound
public import Z6.Evolution.Generator
public import Z6.Foundations.ClusterConditioning

/-! # Assembly of the finite-volume first-derivative tree bound -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Finite-volume first-derivative tree bound, at every intensity.** In the free box `Λ_n`, with
`τ_n(x,y) = P(x ↔ y in Λ_n)`, `χ_n(x) = ∑_(y ∈ Λ_n) τ_n(x,y)` and `f_n = max_(x ∈ Λ_n) χ_n(x)`:
each `τ_n(x,y)` is `C¹` in `β ≥ 0` with `∂_β τ_n(x,y) ≤ ∑_(u,v ∈ Λ_n) τ_n(x,u) J(v-u) τ_n(v,y)`;
hence `∂_β χ_n(x) ≤ f_n χ_n(x) ≤ f_n²`, `f_n ≥ 1`, `β ↦ 1/f_n(β) + β` is nondecreasing, and
`f_n(β)` increases in `n` to `χ(β) ∈ [1, ∞]`. -/
theorem finite_volume_tree_bound (L : ℕ) :
    let box : ℕ → Finset (Fin 6 → ℤ) := fun n =>
      Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    let τn : ℕ → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ := fun n x y b =>
      (percolationMeasure L b.toNNReal {ω | y ∈ cluster (cfg n ω) x}).toReal
    let χn : ℕ → (Fin 6 → ℤ) → ℝ → ℝ := fun n x b => ∑ y ∈ box n, τn n x y b
    let fn : ℕ → ℝ → ℝ := fun n b => ⨆ x : box n, χn n x b
    (∀ n, ∀ x ∈ box n, ∀ y ∈ box n, ∃ d : ℝ → ℝ, ContinuousOn d (Set.Ici 0) ∧
      ∀ b, 0 ≤ b → HasDerivWithinAt (τn n x y) (d b) (Set.Ici 0) b ∧
        d b ≤ ∑ u ∈ box n, ∑ v ∈ box n, τn n x u b * interaction L (v - u) * τn n v y b) ∧
    (∀ n, ∀ x ∈ box n, ∀ b, 0 ≤ b →
      derivWithin (χn n x) (Set.Ici 0) b ≤ fn n b * χn n x b ∧
        fn n b * χn n x b ≤ fn n b ^ 2) ∧
    (∀ n, ∀ b, 0 ≤ b → 1 ≤ fn n b) ∧
    (∀ n, MonotoneOn (fun b => 1 / fn n b + b) (Set.Ici 0)) ∧
    (∀ b, 0 ≤ b → Monotone (fun n => fn n b) ∧
      Tendsto (fun n => ENNReal.ofReal (fn n b)) atTop (𝓝 (susceptibility L b.toNNReal))) := by
  exact finite_volume_tree_bound_of_inputs.{0}
    (fun Λ _ _ J hJ f β hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) L

end Z6
