module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.SigmaOffEqPivotalWeight
import Z6.Assembly.PivotalPathSwitching
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-! # Assembly of the deleted-cluster pivotal weight identity -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The exact identity uses positive subcritical intensity (the factor β is in the denominator). The
deleted-cluster event carries the integral. -/
theorem sigmaOff_eq_pivotal_weight {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) :
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    let e := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
      ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
        zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
    e < ⊤ ∧ sigmaOff L β U u v = flowB L β / ((β : ℝ) * chiReal L β) * e.toReal := by
  exact sigmaOff_eq_pivotal_weight_of_inputs
    (fun _L hL _β hβ0 => pivotal_path_switching hL hβ0)
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    hL hβ0 hβ U u v

end Z6
