module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.SmoothedPivotalGoodPartBound
public import Z6.Assembly.SigmaOffEqPivotalWeight
public import Z6.Assembly.GlobalPivotalExponentialAndCut
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the smoothed pivotal good part bound -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The good part is the Russo weight with the non-strict cutoff. The weak norm is the normed form
N_p; a bound for the current norm suffices in the interpolation, so in particular a past supremum
is admissible. -/
theorem smoothed_pivotal_good_part_bound (cut : ℝ) (hcut : 0 < cut) :
    ∃ C > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    let good := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) =>
      ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ pv U u v ω ≤ (cut * Real.log (1 / flowLambda L β))},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
    let G := fun x : (Fin 6 → ℤ) => (good ∅ 0 x).toReal
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    let Q := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * markedKernel L β (x - y))
    (∀ (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
      good U u v ≤ ENNReal.ofReal (C * M * (Real.log (1 / flowLambda L β)) *
        Real.sqrt ((twoPointOff L β U u v).toReal / chiReal L β * markedKernel L β (v - u)))) ∧
    (∀ x : (Fin 6 → ℤ), (∑' y : Fin 6 → ℤ, interaction L y * G (x - y)) ≤
      C * M * (Real.log (1 / flowLambda L β)) * Real.sqrt (F x * Q x)) ∧
    ∀ A : ℝ≥0∞, weakN (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) • Measure.count)
          (3 / 2) (fun x : (Fin 6 → ℤ) => corrLength L β ^ 6 * F x) ≤ A →
      weakN (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) • Measure.count)
          (12 / 7) (fun x : (Fin 6 → ℤ) => corrLength L β ^ 6 * Real.sqrt (F x * Q x)) ≤
        ENNReal.ofReal C * A ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((markedSquareIntegral L β) ^ (1 / 4 : ℝ)) := by
  exact smoothed_pivotal_good_part_bound_of_inputs
    (fun L hL β hβ0 hβ U u v => Z6.sigmaOff_eq_pivotal_weight hL hβ0 hβ U u v)
    Z6.global_pivotal_exponential_and_cut Z6.stopped_scale_window cut hcut

end Z6
