module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.ExteriorSameEndDeletionIdentity
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ExteriorDeletionLossNonneg

/-!
# Assembly of the exterior same-end deletion identity

base:variance-evolution
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

theorem exterior_same_end_deletion_identity {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m) :
    let ℓ := fun C : Finset (Fin 6 → ℤ) => ∑' x,
      ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let right := ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 *
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β
    right < ⊤ ∧
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift ℓ C ∂percolationMeasure L β) =
      right := by
  exact exterior_same_end_deletion_identity_of_inputs
    (fun L β A x _E hE => cluster_conditioning_indep L β A x hE)
    (fun _L hL _β hβ => exterior_deletion_loss_nonneg hL hβ)
    hβ A m hm

end Z6
