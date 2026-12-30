module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.AdditiveWeightedExteriorDomainChange
public import Z6.Assembly.ExteriorDomainChangeAtExposedVertex
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt

/-! # Additive weighted exterior domain change -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- Expand the three vertex weights before summing over the exposed cluster. For arbitrary
nonnegative weights the subtracted term is moved to the left in ℝ≥0∞. This is an equality whenever
the right-hand positive terms are finite. -/
theorem additive_weighted_exterior_domain_change
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ)) (j₁ j₂ j₃ : (Fin 6 → ℤ) → ℝ≥0) :
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let claim (q : Finset Site → Site → Site → ℝ)
        (a b d e : Finset Site → Site → ℝ) :=
      let summed (f : Finset Site → Site → Site → ℝ) :=
        ∑' u : Site, ∑' v : Site, ∑' w : Site,
          (j₁ u : ℝ≥0∞) * (j₂ v : ℝ≥0∞) * (j₃ w : ℝ≥0∞) *
            ∫⁻ ω, finLift (fun C => ENNReal.ofReal (f C u v)) (clusterOff F ω w) ∂μ
      let loss := summed (fun C u v => q F u v - q (F ∪ C) u v)
      let left := summed (fun C u v => a C u * e C v)
      let right := summed (fun C u v => b C v * d C u)
      let cross := summed (fun C u v => d C u * e C v)
      loss + cross = left + right ∧ loss ≤ left + right ∧
      (left + right < ⊤ → loss.toReal = left.toReal + right.toReal - cross.toReal)
    (∀ s p : ℕ+, claim (fun U => offDeficit L β U s p)
      (fun C u => if u ∈ C then (C.card : ℝ) ^ (s : ℕ) else 0)
      (fun C v => if v ∈ C then (C.card : ℝ) ^ (p : ℕ) else 0)
      (fun C => momentDeletionIncrement L β F C s)
      (fun C => momentDeletionIncrement L β F C p)) ∧
    ∀ z y : Site, claim (fun U u v => vertexDeficit L β U u z v y)
      (fun C u => if u ∈ C ∧ z ∈ C then 1 else 0)
      (fun C v => if v ∈ C ∧ y ∈ C then 1 else 0)
      (fun C u => (twoPointOff L β F u z).toReal - (twoPointOff L β (F ∪ C) u z).toReal)
      (fun C v => (twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ C) v y).toReal) := by
  exact additive_weighted_exterior_domain_change_of_inputs
    exterior_domain_change_at_exposed_vertex
    exterior_deficits_nonneg_and_domain_order
    L β hβ F j₁ j₂ j₃

end Z6
