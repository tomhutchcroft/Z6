module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FourierAttachmentFixedSetDerivative
public import Z6.Evolution.Generator
public import Z6.Foundations.ClusterConditioning
public import Z6.Assembly.ExteriorDeletionLossNonneg

/-! # Fixed-set derivative of the Fourier attachment field -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- Intensity derivatives at zero are right derivatives, as in FlowVariables. The subcritical sums use
the additive Fourier mark on a finite cluster. -/
theorem fourier_attachment_fixed_set_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
    let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
    let s := fun b A => attach b A A
    let ℓ := fun A C => s β A - attach β A (A ∪ C)
    let T := fun A (f : Finset Site → ℂ) ω =>
      ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift f C
    let α := (clusterAverageReal L β (finLift fun A => ‖F A‖ ^ 2) : ℂ)⁻¹ *
      rootBracketComplex L β (fun _ A => conj (finLift F A) * finLift (s β) A)
    let n := fun A => s β A - α * F A
    let μ := percolationMeasure L β
    let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
    Integrable (fun ω => finLift (fun A => ‖F A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
    Integrable (fun ω => (conj (finLift F (cluster ω 0)) * finLift (s β) (cluster ω 0)) /
      (a (cluster ω 0) : ℂ)) μ ∧
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → ∀ A U,
      (∀ x : Site, Summable (fun z : Site => ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
      Summable (fun x : Site => (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
    (∀ A C, Disjoint A C →
      n (A ∪ C) = n A + n C - ℓ A C - ℓ C A ∧
      ‖ℓ A C‖ ≤ (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)).toReal) ∧
    ∀ A,
      (∀ᵐ ω ∂percolationMeasure L β,
        ∀ f ∈ ({s β, fun C => ℓ C A} : Set (Finset Site → ℂ)),
          Summable (fun C : clustersOff A ω => ((mergeRate L A C).toReal : ℂ) * finLift f C)) ∧
      Integrable (T A (s β)) (percolationMeasure L β) ∧
      Integrable (T A (fun C => ℓ C A)) (percolationMeasure L β) ∧
      HasDerivWithinAt (fun b : ℝ => s b.toNNReal A)
        ((∫ ω, T A (s β) ω ∂percolationMeasure L β) -
          ∫ ω, T A (fun C => ℓ C A) ω ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ) := by
  exact fourier_attachment_fixed_set_derivative_of_inputs.{0}
    (fun Λ _ _ J hJ f β hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE)
    (fun L hL β hβ A C hAC m hm => exterior_deletion_loss_nonneg hL hβ A C hAC m hm)
    hL hβ θ

end Z6
