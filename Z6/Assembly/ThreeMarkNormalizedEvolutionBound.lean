module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.ThreeMarkNormalizedEvolutionBound
public import Z6.Evolution.Generator
public import Z6.Assembly.MomentGenerator
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
public import Z6.Assembly.SigmaTransformEqRayleigh
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Assembly of the three-mark normalized evolution bound -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The sole quantitative premise is the second volume moment bound. Its constant is fixed before the
range. -/
theorem three_mark_normalized_evolution_bound (MZ : ℝ) :
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) ≤ ENNReal.ofReal MZ →
    ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    let denom (b : ℝ≥0) := ∏ i, phi L b (k i)
    let ratio (b : ℝ) := Q b.toNNReal / (denom b.toNNReal : ℂ)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    (∀ i, markVariance L β (k i) < ⊤) ∧
    ∃ D : ℂ, HasDerivWithinAt ratio (((derivWithin (flowTime L) (Set.Ici 0) (β : ℝ) : ℝ) : ℂ) * D)
      (Set.Ici 0) (β : ℝ) ∧
      ‖D‖ ≤ C * (|vRate L β| + ∑ i, Real.sqrt ((markVariance L β (k i)).toReal)) / denom β := by
  exact three_mark_normalized_evolution_bound_of_inputs.{0}
    (fun Λ _instF _instD J _hJ f β _hβ => Z6.merger_generator_deriv J _hJ f _hβ)
    (fun L _hL β _hβ => Z6.moment_generator _hL _hβ)
    (fun L _hL β _hβ θ => Z6.fourier_attachment_second_evolution _hL _hβ θ)
    (fun L β _hβ θ => Z6.sigma_transform_eq_rayleigh _hβ θ)
    Z6.box_truncation
    (fun L _hL β₂ _hβ₂ => Z6.subcritical_uniform_integrability _hL _hβ₂)
    MZ

end Z6
