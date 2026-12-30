module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Proofs.PhasedCycleLaplacianBeta
public import Z6.Foundations.UniformIntegrability
public import Z6.Assembly.BoxTruncation

/-! # Assembly of the phased cycle Laplacian in the intensity -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

/-- The intensity derivative of the phased cycle sum is twice continuously differentiable in the
frequency at zero, the frequency Laplacian at zero commutes with the intensity derivative, and the
denominator U_r xi^2 of the spatial coefficient is two-sided differentiable in the intensity. -/
theorem phased_cycle_laplacian_beta
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (i : Fin r) (hi : i ≠ 0) :
    let phase := fun (b : ℝ) => phasedCycleSum L b.toNNReal r i
    let dphase := fun w => derivWithin (fun b => phase b w) (Ici 0) (β : ℝ)
    ContDiffAt ℝ 2 dphase 0 ∧
    HasDerivAt (fun b => Laplacian.laplacian (phase b) 0)
      (Laplacian.laplacian dphase 0) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b : ℝ => cycleUnitU L b.toNNReal r) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b : ℝ => xiSqReal L (b.toNNReal : ℝ)) (β : ℝ) := by
  exact phased_cycle_laplacian_beta_of_inputs
    (fun L _hL β₂ _hβ₂ => Z6.subcritical_uniform_integrability _hL _hβ₂)
    Z6.box_truncation L hL β hpos hβ r hr i hi

end Z6
