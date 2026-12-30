module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PathDeficitsLeClosingCycle
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
public import Z6.Foundations.ClusterConditioning

/-! # Positive closure of path deficits -/

public section

open Classical MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

/-- Closing cluster is position zero, so the old path position i becomes i.succ. The curvature uses
physical frequencies. -/
theorem path_deficits_le_closing_cycle (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n] :
    let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
    let S := closingCycleFunctional L β (n + 1)
    let S₂ := S (fun A => ENNReal.ofReal (Z A ^ 2))
    let S₃ := S (fun A => ENNReal.ofReal (Z A ^ 3))
    let Sξ := S (fun A => ENNReal.ofReal (Z A ^ 2 * shapeSpread L β A))
    S₂ < ⊤ ∧ S₃ < ⊤ ∧ Sξ < ⊤ ∧
    ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
    pathDeficit L β n ≤ S₂.toReal ∧
    secondMomentPathDeficit L β n ≤ zetaReal L β * S₃.toReal ∧
    -(Laplacian.laplacian (phasedPathDeficit L β n) 0).re ≤ xiSqReal L β * Sξ.toReal ∧
    ∀ i : Fin n,
      let C := cycleSum L β (n + 1) (markVector [0, 0, i.succ])
      C < ⊤ ∧ markedPathDeficit L β n i ≤ C.toReal := by
  exact path_deficits_le_closing_cycle_of_inputs
    (fun L β hβ U U' hUU' =>
      exterior_deficits_nonneg_and_domain_order L β hβ U U' hUU')
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
    L β hβ n

end Z6
