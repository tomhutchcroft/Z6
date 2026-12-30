module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.AttachmentNormalization
public import Z6.Evolution.Generator
public import Z6.Foundations.ClusterConditioning

/-! # Assembly of the attachment normalization -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Attachment normalization.** Below `β_c`: `∂_β χ = ⟨∑_(B ≠ A) a b W(A,B)⟩` (finite), and
conditioning on `A` turns this bracket into `⟨a S₁(A)⟩`; hence `Ê D₁ = 1`, and the pair law `𝔼_p
F(A,B) = (Gχ²)⁻¹⟨∑_(B ≠ A) a b W(A,B) F(A,B)⟩` has both marginals `D₁ dP̂`: for every nonnegative
`f`, `⟨∑_(B ≠ A) a b W(A,B) f(A)⟩ = Gχ² Ê[D₁ f]`, and the same with `f(B)` for
translation-invariant `f`. -/
theorem attachment_normalization
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) < ⊤ ∧
    HasDerivWithinAt (chiReal L)
      (rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B)).toReal
      (Set.Ici 0) β ∧
    rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) =
      clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L β A 1) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) := by
  exact attachment_normalization_of_inputs.{0}
    (fun Λ _ _ J hJ f β hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE) hL hβ

end Z6
