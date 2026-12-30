module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ExteriorDomainChangeAtExposedVertex
import Z6.Foundations.ClusterConditioning

/-! # Domain change at an exposed vertex by cluster conditioning -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- The increasing observables vanish at a deleted root. Finite means and integrable exposure terms
are the domain of the real expectations. The three equalities record the mean, product, and
distinct-cluster changes for a single exposed vertex. -/
theorem exterior_domain_change_at_exposed_vertex
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ)) (w u v : Fin 6 → ℤ)
    (φ ψ : Finset (Fin 6 → ℤ) → ℝ) (hφ : Monotone φ) (hψ : Monotone ψ)
    (hφ₀ : φ ∅ = 0) (hψ₀ : ψ ∅ = 0) :
    let μ := percolationMeasure L β
    let obs (G : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) :=
      fun ω => finLift f (clusterOff G ω x)
    let m (G : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) :=
      ∫ ω, obs G x f ω ∂μ
    let distinct (G : Finset (Fin 6 → ℤ)) := fun ω =>
      if clusterOff G ω u ≠ clusterOff G ω v then obs G u φ ω * obs G v ψ ω else 0
    let D (G : Finset (Fin 6 → ℤ)) := ∫ ω, distinct G ω ∂μ
    let expose := fun (f : Finset (Fin 6 → ℤ) → ℝ) ω => finLift f (clusterOff F ω w)
    let inc (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) (C : Finset (Fin 6 → ℤ)) :=
      m F x f - m (F ∪ C) x f
    let hit (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) (C : Finset (Fin 6 → ℤ)) :=
      if x ∈ C then f C else 0
    let pair := fun C => inc u φ C * inc v ψ C
    let first := fun C => hit u φ C * inc v ψ C
    let second := fun C => hit v ψ C * inc u φ C
    (∀ C : Finset (Fin 6 → ℤ), Integrable (obs (F ∪ C) u φ) μ ∧
      Integrable (obs (F ∪ C) v ψ) μ ∧ Integrable (distinct (F ∪ C)) μ) →
    Integrable (expose pair) μ → Integrable (expose first) μ → Integrable (expose second) μ →
    Integrable (expose (fun C => D (F ∪ C))) μ →
    Integrable (expose (inc u φ)) μ ∧ Integrable (expose (inc v ψ)) μ ∧
    (∫ ω, expose (inc u φ) ω ∂μ) =
      (∫ ω in {ω | w ∈ clusterOff F ω u}, obs F u φ ω ∂μ) ∧
    (∫ ω, expose (inc v ψ) ω ∂μ) =
      (∫ ω in {ω | w ∈ clusterOff F ω v}, obs F v ψ ω ∂μ) ∧
    (∫ ω, expose (fun C => m F u φ * m F v ψ - m (F ∪ C) u φ * m (F ∪ C) v ψ) ω ∂μ) =
      m F v ψ * (∫ ω, expose (inc u φ) ω ∂μ) +
        m F u φ * (∫ ω, expose (inc v ψ) ω ∂μ) - (∫ ω, expose pair ω ∂μ) ∧
    D F - (∫ ω, expose (fun C => D (F ∪ C)) ω ∂μ) =
      (∫ ω, expose (fun C => hit u φ C * m (F ∪ C) v ψ +
        hit v ψ C * m (F ∪ C) u φ) ω ∂μ) ∧
    (∫ ω, expose (fun C => (m F u φ * m F v ψ - D F) -
      (m (F ∪ C) u φ * m (F ∪ C) v ψ - D (F ∪ C))) ω ∂μ) =
      (∫ ω, expose first ω ∂μ) + (∫ ω, expose second ω ∂μ) - (∫ ω, expose pair ω ∂μ) := by
  exact exterior_domain_change_at_exposed_vertex_of_inputs
    (fun L β A x E hE => cluster_conditioning_indep L β A x (E := E) hE)
    L β hβ F w u v φ ψ hφ hψ hφ₀ hψ₀

end Z6
