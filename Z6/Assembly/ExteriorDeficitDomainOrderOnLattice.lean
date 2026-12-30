module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ExteriorDeficitDomainOrderOnLattice
import Z6.Assembly.FiniteExteriorDeficitIntensityDerivative
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability

/-! The finite-volume domain order passes to the lattice by box truncation and
subcritical uniform integrability. -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6

universe w

private theorem finiteDeficitInput
    (Λ : Type w) (instF : Fintype Λ) (instD : DecidableEq Λ) (I H : Sym2 Λ → ℝ)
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
    ∀ z y : Λ, claim (fun A => if z ∈ A then 1 else 0) (fun A => if y ∈ A then 1 else 0) :=
  @finite_exterior_deficit_intensity_derivative Λ instF instD I H hI hH u v

private theorem boxTruncationInput (L : ℕ) :
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)) :=
  box_truncation L

/-- This records the lattice order obtained by exhaustion, with both kinds of root kernel. -/
theorem exterior_deficit_domain_order_on_lattice
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U U' : Finset (Fin 6 → ℤ)) (hUU' : U ⊆ U') :
    (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ, offDeficit L β U' p q u v ≤ offDeficit L β U p q u v) ∧
    ∀ u z v y : Fin 6 → ℤ, vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y := by
  exact exterior_deficit_domain_order_on_lattice_of_inputs.{0}
    finiteDeficitInput boxTruncationInput
    (fun _L hL _β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    L β hβ U U' hUU'

end Z6
