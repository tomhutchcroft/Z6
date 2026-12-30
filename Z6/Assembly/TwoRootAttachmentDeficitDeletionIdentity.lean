module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentity
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.ExteriorDeletionLossNonneg

/-!
# Two-root attachment deficit deletion identity

The conditional identity follows from cluster conditioning, deficit positivity and nonnegativity
of the exterior deletion loss.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The unnormalized identity applies to positive integer orders (the two normalized orders in use are
1 and 2). The second boundary contraction keeps the original weights J_A. -/
theorem two_root_attachment_deficit_deletion_identity
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    let Site := Fin 6 → ℤ
    let j := attachWeight L A
    let ell (m : ℕ) (C : Finset Site) :=
      ∑' x : Site, ENNReal.ofReal (j x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let B (C : Finset Site) :=
      ∑' u : Site, ∑' v : Site, j u * j v *
        (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)
    let lhs := fun ω => ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift B C
    let diag := ∫⁻ ω, ∑' C : clustersOff A ω,
      let c := ((C : Set Site).encard : ℝ≥0∞)
      mergeRate L A C ^ 2 * (c ^ s * finLift (ell p) C + c ^ p * finLift (ell s) C)
      ∂percolationMeasure L β
    let prodLoss := ∫⁻ ω, ∑' C : clustersOff A ω,
      mergeRate L A C * finLift (ell s) C * finLift (ell p) C ∂percolationMeasure L β
    (∀ᵐ ω ∂percolationMeasure L β, Summable (fun C : clustersOff A ω =>
      (mergeRate L A C).toReal * finLift B C)) ∧
    (∀ C : Finset Site,
      (∀ u : Site, Summable (fun v : Site => j u * j v *
        (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v))) ∧
      Summable (fun u : Site => ∑' v : Site, j u * j v *
        (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v))) ∧
    Integrable lhs (percolationMeasure L β) ∧ diag < ⊤ ∧ prodLoss < ⊤ ∧
    (∫ ω, lhs ω ∂percolationMeasure L β) = diag.toReal - prodLoss.toReal := by
  exact two_root_attachment_deficit_deletion_identity_of_inputs
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE)
    (fun _ hL _ hβ => deficit_positivity hL hβ)
    (fun _ hL _ hβ => exterior_deletion_loss_nonneg hL hβ)
    hL hβ A s p hs hp

end Z6
