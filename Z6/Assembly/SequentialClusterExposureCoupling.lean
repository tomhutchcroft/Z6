module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SequentialClusterExposureCoupling
public import Z6.Proofs.PrescribedClustersProbabilityInVolume
public import Z6.Foundations.ClusterConditioning

/-! # Assembly of sequential cluster exposure coupling -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- Equality with the distinct-cluster sublaw is on survival of all roots. A killed root records the
empty shape, including its empty edge set. -/
theorem sequential_cluster_exposure_coupling (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ}
    (D : Set (Fin 6 → ℤ)) (r : Fin m → Fin 6 → ℤ) (hr : ∀ i, r i ∈ D) :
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
        ∫⁻ ω in {ω | Function.Injective fun i => (joint ω i).1}, f (joint ω) ∂μ) := by
  exact sequential_cluster_exposure_coupling_of_inputs
    (fun L β D m => prescribed_clusters_probability_in_volume L β D (m := m))
    (fun L β A x E hE => cluster_conditioning_indep L β A x (E := E) hE)
    L β hβ D r hr

end Z6
