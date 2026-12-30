module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import Z6.Proofs.IncreasingDistinctClusterComparison
import Z6.Assembly.SequentialClusterExposureCoupling

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-! # Increasing distinct-cluster comparison -/

public section

namespace Z6

/-- At fixed roots the tuple records the vertex set and its internal open bonds. Restriction to
distinct clusters gives a subprobability measure. -/
theorem increasing_distinct_cluster_comparison (L : ℕ) (β : ℝ≥0)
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
  exact increasing_distinct_cluster_comparison_of_inputs
    (fun L β hβ _m D r hr => sequential_cluster_exposure_coupling L β hβ D r hr)
    L β hβ D r hr

end Z6
