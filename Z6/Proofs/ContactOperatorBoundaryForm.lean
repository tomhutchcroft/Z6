module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters

/-! # Contact operator boundary form -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The Sec. 2 alternating kernel is written with the unanchored volume-biased shape law.
Translating the representative of the second shape reindexes the full lattice sum, with its phase
canceled by covariance of `f`. -/
theorem contact_operator_boundary_form_of_inputs
    (h_alternating_exposure_boundary_identity :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
        (f : Set (Fin 6 → ℤ) → ℂ)
        (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
        (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤),
        let G := flowG L β
        let χ := chiReal L β
        let kernel (A B : Finset (Fin 6 → ℤ)) :=
          ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
            ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
              ENNReal.ofReal (attachWeight L B v)
        let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
          ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
        let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
          (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
        let 𝓑 := finLift fun A =>
          volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
        let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
        let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
        let diff (A : Set (Fin 6 → ℤ)) :=
          conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
        let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
          (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
        let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
            (ω : Bond → Bool) (B : clustersOff A ω) :=
          (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
            ((mergeRate L A B).toReal : ℂ) * g B
        (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
        (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
          ∀ A : Finset (Fin 6 → ℤ),
            (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
            Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
        (∀ A : Finset (Fin 6 → ℤ),
          Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
        Integrable (weighted diff) (percolationMeasure L β) ∧
        Integrable integrand (boundaryMeasure L β) ∧
        volumeBiasedComplex L β (fun _ A => diff A) =
          ∫ q, integrand q ∂boundaryMeasure L β)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
    (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    let G := flowG L β
    let χ := chiReal L β
    let kernel (A B : Finset (Fin 6 → ℤ)) :=
      ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
        ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
          ENNReal.ofReal (attachWeight L B v)
    let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
      ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
    let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
      (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
    let 𝓑 := finLift fun A =>
      volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
    let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
    let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
    let diff (A : Set (Fin 6 → ℤ)) :=
      conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
    let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
    let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
        (ω : Bond → Bool) (B : clustersOff A ω) :=
      (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B
    (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
    (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
      ∀ A : Finset (Fin 6 → ℤ),
        (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
        Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
    (∀ A : Finset (Fin 6 → ℤ),
      Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
    Integrable (weighted diff) (percolationMeasure L β) ∧
    Integrable integrand (boundaryMeasure L β) ∧
    (volumeBiasedComplex L β (fun _ A => diff A) =
      ∫ q, integrand q ∂boundaryMeasure L β) ∧
    boundaryMass L β =
      ∫⁻ q, ENNReal.ofReal (boundaryWeight q) ∂boundaryMeasure L β := by
  rcases h_alternating_exposure_boundary_identity L hL β hβ θ f hf hf₂ with
    ⟨hSummable, hContact, hKernel, hDiff, hIntegrand, hIdentity⟩
  exact ⟨hSummable, hContact, hKernel, hDiff, hIntegrand, hIdentity, rfl⟩

end Z6

end
