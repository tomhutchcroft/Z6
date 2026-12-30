module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FourierResidualEstimates
public import Z6.Evolution.FourierResidualSlope

/-! # Unnormalized Fourier residual derivative -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The two quadratic terms involving the complex attachment field are written in their real form,
using symmetry for the real Rayleigh coefficient and quadratic form. -/
theorem fourier_residual_unnormalized_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
    let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
    let s := fun b A => attach b A A
    let α := fun (b : ℝ≥0) =>
      rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
        (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
    let n := fun b A => s b A - α b * F A
    let ℓ := fun A C => s β A - attach β A (A ∪ C)
    let Hterm := fun A ω (C : clustersOff A ω) =>
      ((mergeRate L A C).toReal : ℂ) * finLift (fun C => ℓ A C + 2 * ℓ C A) C
    let H := fun A => ∫ ω, ∑' C : clustersOff A ω, Hterm A ω C ∂percolationMeasure L β
    let Tterm := fun A ω (C : clustersOff A ω) =>
      ((mergeRate L A C).toReal : ℂ) * finLift (n β) C
    let Tn := fun A => ∫ ω, ∑' C : clustersOff A ω, Tterm A ω C ∂percolationMeasure L β
    let μ := percolationMeasure L β
    let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
    let Y := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
    let V := fun b => clusterAverageReal L b (finLift fun A => ‖n b A‖ ^ 2)
    (∀ A,
      (∀ᵐ ω ∂μ, Summable (Hterm A ω) ∧ Summable (Tterm A ω)) ∧
      Integrable (fun ω => ∑' C, Hterm A ω C) μ ∧ Integrable (fun ω => ∑' C, Tterm A ω C) μ) ∧
    Integrable (fun ω => finLift (fun A => ‖n β A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
    Integrable (fun ω => finLift (fun A => ‖F A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
    Integrable (fun ω => (conj (finLift F (cluster ω 0)) * finLift (s β) (cluster ω 0)) /
      (a (cluster ω 0) : ℂ)) μ ∧
    Integrable (fun ω => (conj (finLift (n β) (cluster ω 0)) * finLift F (cluster ω 0)) /
      (a (cluster ω 0) : ℂ)) μ ∧
    (∀ f ∈ ({H, Tn} : Set (Finset Site → ℂ)),
      Integrable (fun ω => (conj (finLift (n β) (cluster ω 0)) * finLift f (cluster ω 0)) /
        (a (cluster ω 0) : ℂ)) μ) ∧
    rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift F A) = 0 ∧
    Y < ⊤ ∧
    HasDerivWithinAt (fun b : ℝ => V b.toNNReal)
      (2 * (α β).re * V β +
        3 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift Tn A)).re -
        2 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift H A)).re +
        Y.toReal / 2) (Set.Ici 0) (β : ℝ) := by
  exact ⟨
    fourier_residual_unnormalized_derivative_c1 hL hβ θ,
    fourier_residual_unnormalized_derivative_c2 hL hβ θ,
    fourier_residual_unnormalized_derivative_c3 hL hβ θ,
    fourier_residual_unnormalized_derivative_c4 hL hβ θ,
    fourier_residual_unnormalized_derivative_c5 hL hβ θ,
    fourier_residual_unnormalized_derivative_c6 hL hβ θ,
    fourier_residual_unnormalized_derivative_c7 hL hβ θ,
    fourier_residual_unnormalized_derivative_c8 hL hβ θ,
    fourier_residual_unnormalized_derivative_c9 hL hβ θ⟩

end Z6
