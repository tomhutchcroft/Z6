module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.FiniteExteriorDeficitIntensityDerivative
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning

/-!
# Intensity derivative and domain order for the finite exterior deficit

The merger generator formula and cluster conditioning independence discharge
the two premises of the conditional theorem.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

/-- Use the finite product weights and unordered bonds of the finite merger generator, now with
arbitrary initial intensities and a nonnegative intensity direction. The active vertex set is
reduced in the domain comparison, and a removed root contributes zero. -/
theorem finite_exterior_deficit_intensity_derivative
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (I H : Sym2 Λ → ℝ)
    (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) (u v : Λ) :
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun t ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(I e.1 + t * H e.1))
        else Real.exp (-(I e.1 + t * H e.1))
    let K : Finset Λ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Λ → Finset Λ := fun S ω x =>
      S.filter fun y =>
        x ∈ S ∧ Relation.ReflTransGen
          (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ h : ¬ (s(a, b)).IsDiag, ω ⟨s(a, b), h⟩ = true) x y
    let W (A B : Finset Λ) := ∑ a ∈ A, ∑ b ∈ B, H s(a, b)
    let claim (f g : Finset Λ → ℝ) :=
      let mean (t : ℝ) (S : Finset Λ) (x : Λ) (F : Finset Λ → ℝ) :=
        ∑ ω, weight t ω * F (K S ω x)
      let q (t : ℝ) (S : Finset Λ) :=
        mean t S u f * mean t S v g -
          ∑ ω, weight t ω * (if K S ω u ≠ K S ω v then f (K S ω u) * g (K S ω v) else 0)
      ∀ S : Finset Λ,
        let part (ω : {e : Sym2 Λ // ¬ e.IsDiag} → Bool) := S.image (K S ω)
        let a₁ := ∑ ω, weight 0 ω *
          ∑ F ∈ (part ω).erase (K S ω u),
            W (K S ω u) F * (f (K S ω u ∪ F) - f (K S ω u)) *
              (mean 0 S v g - if K S ω v ≠ K S ω u ∧ K S ω v ≠ F then g (K S ω v) else 0)
        let a₂ := ∑ ω, weight 0 ω *
          ∑ F ∈ (part ω).erase (K S ω v),
            W (K S ω v) F * (g (K S ω v ∪ F) - g (K S ω v)) *
              (mean 0 S u f - if K S ω u ≠ K S ω v ∧ K S ω u ≠ F then f (K S ω u) else 0)
        let a₃ := ∑ ω, weight 0 ω *
          (if K S ω u ≠ K S ω v then W (K S ω u) (K S ω v) * f (K S ω u) * g (K S ω v)
            else 0)
        0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧
        HasDerivWithinAt (fun t => q t S) (a₁ + a₂ + a₃) (Ici 0) 0 ∧
        ∀ S' ⊆ S, q 0 S' ≤ q 0 S
    (∀ p q : ℕ+, claim (fun A => (A.card : ℝ) ^ (p : ℕ))
      (fun A => (A.card : ℝ) ^ (q : ℕ))) ∧
    ∀ z y : Λ, claim (fun A => if z ∈ A then 1 else 0) (fun A => if y ∈ A then 1 else 0) := by
  exact finite_exterior_deficit_intensity_derivative_of_inputs.{0, _}
    (fun Λ _ _ J hJ f β hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) I H hI hH u v

end Z6
