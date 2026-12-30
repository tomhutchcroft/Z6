module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PathDeficitFamiliesNonnegAndReflection
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt

/-! # Positivity and reflection for deficit path families -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- The spatial measure is represented by its masses at lattice displacements. The normalized
conclusions apply at positive intensity, where the source units are positive. -/
theorem path_deficit_families_nonneg_and_reflection
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let mass (d : Fin 6 → ℤ) := rootBracket L β fun ω K =>
      ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
          (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω K},
        pathWeight L A.val *
          ∑' u : Fin 6 → ℤ, ∑' v : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ,
            ENNReal.ofReal (attachWeight L (A.val 0) u * attachWeight L (A.val (Fin.rev 0)) v *
              vertexDeficit L β (pathUnion A.val) u z v (z + d))
    (∑' d, mass d * ENNReal.ofReal (1 + ‖latticeEuclid d‖ ^ 2)) < ⊤ ∧
    (∀ d e, mass (Function.update d e (-d e)) = mass d) ∧
    (∀ k, phasedPathDeficit L β n k = ∑' d, (mass d).toReal * F16.latticePhase k d) ∧
    ContDiff ℝ 2 (phasedPathDeficit L β n) ∧
    0 ≤ pathDeficit L β n ∧ 0 ≤ secondMomentPathDeficit L β n ∧
    (∀ i, 0 ≤ markedPathDeficit L β n i) ∧
    (0 < β → 0 < cycleUnitU L β (n + 1) ∧ 0 < zetaReal L β ∧ 0 < xiSqReal L β ∧
      0 ≤ normalizedPathDeficit L β n ∧ 0 ≤ normalizedSecondMomentPathDeficit L β n ∧
      0 ≤ spatialPathDeficitCoeff L β n ∧ ∀ i, 0 ≤ normalizedMarkedPathDeficit L β n i) := by
  exact path_deficit_families_nonneg_and_reflection_of_inputs
    (fun L β hβ U U' hUU' =>
      exterior_deficits_nonneg_and_domain_order L β hβ U U' hUU')
    L hL β hβ n

end Z6
