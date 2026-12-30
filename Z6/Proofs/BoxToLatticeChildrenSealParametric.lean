module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Common.RootScore
public import Z6.Common.RootScoreFlux
public import Z6.Common.ParametricScoreContinuous
public import Z6.Common.ParametricScoreDerivative
public import Z6.Common.AttachMomentDerivative

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
open Z6.Common.RootScore

namespace Z6.Common.ParametricScore

/-- Continuity of `t ↦ 𝔼_t F_t(K_x^U)` (percolation off a finite `U`, root `x ∉ U`; `U = ∅`, `x = 0`
is the root-cluster case) on a compact subcritical interval for a complex test that is continuous
in `t` at every finite set and polynomially bounded uniformly in `t`. The derivative `Tn`, `H`,
`Y` terms are finite sums over `y ∉ A` (`clustersOff` rewritten as a `y`-sum through
`attachWeight`) of exterior scores whose test is itself an exterior expectation; apply this
theorem twice: first at roots `y ∉ A` with `U = A` to get continuity of the inner test at each
finite `A` (the `hcont` premise of the outer use), then at `U = ∅`, `x = 0` for the outer score. -/
theorem rootScore_param_continuousOn {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    (F : ℝ → Set (Fin 6 → ℤ) → ℂ) (C : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hcont : ∀ A : Finset (Fin 6 → ℤ), ContinuousOn (fun t => F t A) (Set.Icc 0 (b : ℝ))) :
    ContinuousOn
      (fun t : ℝ => ∫ ω, F t (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (Set.Icc 0 (b : ℝ)) := by
  exact rootScore_param_continuousOn_of_inputs @rootScoreOff_flux_bound_continuous_integral hL p hp hb U x hx F C hF hcont

/-- Derivative of the exterior attachment moment `S_k(A)` at a fixed finite `A`, with a bound linear
in `|A|` uniform on `[0, b]`. -/
theorem attachMoment_hasDerivWithinAt {L : ℕ} (hL : 1 ≤ L) (k : ℕ) (hk : 1 ≤ k)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∃ C : ℝ, ∀ (A : Finset (Fin 6 → ℤ)),
      let flux := fun t : ℝ =>
        ∑' x : {x : Fin 6 → ℤ // x ∉ A}, attachWeight L A x *
          ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) //
                B ∈ clustersOff A ω ∧ B ≠ cluster (closeAt A ω) (x : Fin 6 → ℤ)},
              (mergeRate L (cluster (closeAt A ω) (x : Fin 6 → ℤ)) B).toReal *
                ((((cluster (closeAt A ω) (x : Fin 6 → ℤ) ∪ B).encard : ℝ≥0∞).toReal) ^ k -
                  (((cluster (closeAt A ω) (x : Fin 6 → ℤ)).encard : ℝ≥0∞).toReal) ^ k)
            ∂percolationMeasure L t.toNNReal
      (∀ β : ℝ≥0, β ≤ b →
        HasDerivWithinAt (fun t : ℝ => (attachMoment L t.toNNReal A k).toReal) (flux β)
          (Set.Ici 0) (β : ℝ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) b, ‖flux t‖ ≤ C * A.card) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) b, ‖(attachMoment L t.toNNReal A k).toReal‖ ≤ C * A.card) ∧
      ContinuousOn flux (Set.Icc 0 (b : ℝ)) := by
  exact attachMoment_hasDerivWithinAt_of_inputs @rootScoreOff_hasDerivWithinAt @rootScoreOff_flux_bound_continuous_integral hL k hk hb

end Z6.Common.ParametricScore
