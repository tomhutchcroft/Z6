module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.LastVisitExitWeightBounds
public import Z6.Foundations.ClusterConditioning

/-! # Assembly: bounds on the last-visit exit weight -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem last_visit_exit_weight_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
        let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
          (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
              offMoment L β C 1 x) / susceptibility L β
        ∀ C : Finset (Fin 6 → ℤ), C.Nonempty →
          (∀ w ∈ C, exitWeight C w ≤ ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ))) ∧
          (∑ w ∈ C, exitWeight C w) / C.card ≤
            ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ) * flowG L β * attachRate L β 1 C) :=
  last_visit_exit_weight_bounds_of_inputs
    (fun L β A x _E hE => cluster_conditioning_indep L β A x hE) hL hβ

end Z6

end
