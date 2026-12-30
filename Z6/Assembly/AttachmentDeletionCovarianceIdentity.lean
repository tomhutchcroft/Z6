module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.AttachmentDeletionCovarianceIdentity
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ExteriorDeletionLossNonneg

/-!
# Assembly of the attachment deletion covariance identity

The inputs are independence under cluster conditioning and nonnegativity of exterior deletion
loss.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The nonnegative shape test is on the finite-diagonal-integral carrier, where the covariance and
subtraction are defined. Both exterior roots are outside A. -/
theorem attachment_deletion_covariance_identity
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m) (f : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    let Site := Fin 6 → ℤ
    let j := attachWeight L A
    let ell (C : Finset Site) :=
      ∑' x : Site, ENNReal.ofReal (j x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let lhs := ∫⁻ ω, ∑' C : clustersOff A ω,
      mergeRate L A C * f C * finLift ell C ∂percolationMeasure L β
    let diag := ∫⁻ ω, ∑' C : clustersOff A ω,
      mergeRate L A C ^ 2 * f C * ((C : Set Site).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β
    let roots := {x : Site // x ∉ A ∧ 0 < j x}
    let cov (u v : roots) := j u * j v * covOff L β A f m u v
    diag < ⊤ →
      (∀ u v : roots,
        Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal) (percolationMeasure L β) ∧
        Integrable (fun ω => (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m)
          (percolationMeasure L β) ∧
        Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal *
          (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m) (percolationMeasure L β)) ∧
      (∀ u : roots, Summable (cov u)) ∧ Summable (fun u : roots => ∑' v : roots, cov u v) ∧
      lhs < ⊤ ∧ lhs.toReal = diag.toReal - ∑' u : roots, ∑' v : roots, cov u v := by
  exact attachment_deletion_covariance_identity_of_inputs
    (fun L β A x _E hE => cluster_conditioning_indep L β A x hE)
    (fun _L hL _β hβ => exterior_deletion_loss_nonneg hL hβ) hL hβ A m hm f

end Z6
