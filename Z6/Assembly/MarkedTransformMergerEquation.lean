module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Combinatorics.ShapeCount
public import Z6.Proofs.MarkedTransformMergerEquation
import Z6.Evolution.Generator
import Z6.Assembly.MomentGenerator
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-!
# Assembly of the marked-transform merger equation

eq:marked-hierarchy
-/

public section

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6

/-- The side containing label zero represents the unordered partition. The ordered pair law uses the
per-site merger bracket divided by Gχ². The intensity derivative with fixed torus frequencies is
converted to a time derivative. -/
theorem marked_transform_merger_equation
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0) :
    let F := fun b : ℝ => markedTransform L b.toNNReal h hh
    let parts := (univ : Finset (Fin (n + 2))).powerset.filter
      (fun I => 0 ∈ I ∧ Iᶜ.Nonempty)
    let Site := Fin 6 → ℤ
    let side := fun I (hI : I.Nonempty) => finLift (markedClusterTest L β h I hI)
    let test := fun (I : parts) (A B : Set Site) =>
      let hp := (mem_filter.mp I.property).2
      side I.1 ⟨0, hp.1⟩ A * side (I.1)ᶜ hp.2 B
    let weight := fun (A B : Set Site) =>
      (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B
    let term := fun I : parts =>
      rootBracketComplex L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          ((weight A B).toReal : ℂ) * test I A B) / ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)
    (∀ I : parts, rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, weight A B * ‖test I A B‖ₑ) < ⊤) ∧
    volumeMoment L β (n + 3) < ⊤ ∧ 0 < flowG L β ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (β : ℝ) ∧
    HasDerivWithinAt F
      ((flowG L β * chiReal L β : ℝ) •
        ((∑ I : parts, term I) - (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * F β))
      (Set.Ici 0) (β : ℝ) := by
  exact marked_transform_merger_equation_of_inputs.{0}
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    (fun _L hL _β hβ => moment_generator hL hβ)
    box_truncation
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    hL hβ n h hh

end Z6
