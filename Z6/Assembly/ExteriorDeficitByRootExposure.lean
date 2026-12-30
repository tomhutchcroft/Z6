module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Foundations.ClusterConditioning

/-!
# Exterior deficit by root exposure

Cluster conditioning gives the independence needed after exposing the first root cluster.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- The exposed cluster uses the original exterior domain, with the empty cluster at a deleted root.
The two Fourier labels are summed absolutely. -/
theorem exterior_deficit_by_root_exposure
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (m : ℕ+)
    (k : EuclideanSpace ℝ (Fin 6)) :
    let μ := percolationMeasure L β
    let orderTest := fun ω => finLift
      (fun C => (C.card : ℝ) * momentDeletionIncrement L β U C m v) (clusterOff U ω u)
    let phaseTest := fun ω => finLift
      (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k) (clusterOff U ω u)
    let series := fun (z y : Fin 6 → ℤ) =>
      F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
    offMoment L β U m v < ⊤ ∧ Integrable orderTest μ ∧ Integrable phaseTest μ ∧
    Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => series p.1 p.2) ∧
    offDeficit L β U 1 m u v = (∫ ω, orderTest ω ∂μ) ∧
    (∑' z, ∑' y, series z y) = ∫ ω, phaseTest ω ∂μ := by
  exact exterior_deficit_by_root_exposure_of_inputs
    (fun L β A x E hE => cluster_conditioning_indep L β A x (E := E) hE)
    L β hβ U u v m k

end Z6
