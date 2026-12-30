module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import Z6.Evolution.GeneratorAux

/-! # The finite merger generator -/

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

public section
noncomputable section
namespace Z6

/-- **Merger generator (finite volume).** On a finite vertex set `Λ` with symmetric rates `J(a,b) =
J(b,a) ≥ 0` (a function on unordered pairs `Sym2 Λ`; only non-diagonal pairs are bonds), each bond
is open at intensity `β` with probability `1 - e^(-β J)` independently. Let `π(ω)` be the
partition into open clusters, `W(A,B) = ∑_(a ∈ A, b ∈ B) J(a,b)` and, for a function `f` of
partitions, `𝓛f(π) = ∑_(unordered pairs A ≠ B of blocks of π) W(A,B)[f(π^(A∪B)) - f(π)]` (the sum
over unordered pairs of distinct blocks is half the sum over ordered pairs). Then `∂_β 𝔼_β f(π) =
𝔼_β 𝓛f(π)` at every `β ≥ 0`. -/
theorem merger_generator_deriv {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β := by
  classical
  have _hJ := hJ
  have _hβ := hβ
  simp only [← Auxiliary27.partition_eq_draft]
  let w : ℝ → (Auxiliary27.Bond Λ → Bool) → ℝ := fun b ω =>
    ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else
      Real.exp (-(b * J e.1))
  let F : (Auxiliary27.Bond Λ → Bool) → ℝ := fun ω => f (Auxiliary27.partition ω)
  let G : Finset (Finset Λ) → ℝ := fun π =>
    (1 / 2) * ∑ p ∈ π.offDiag,
      (∑ a ∈ p.1, ∑ b ∈ p.2, J s(a,b)) *
        (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
  change HasDerivAt (fun b => ∑ ω, w b ω * F ω)
    (∑ ω, w β ω * G (Auxiliary27.partition ω)) β
  have hw (b : ℝ) (ω : Auxiliary27.Bond Λ → Bool) :
      w b ω = PercLib.Probability.FiniteProfile.weight
        (fun e => 1 - Real.exp (-b * J e.1)) ω := by
    unfold w PercLib.Probability.FiniteProfile.weight
    apply Finset.prod_congr rfl
    intro e he
    cases h : ω e <;> simp [neg_mul]
  have hF : (fun b => ∑ ω, w b ω * F ω) =
      (fun b => PercLib.Probability.FiniteProfile.expectation
        (fun e : Auxiliary27.Bond Λ => 1 - Real.exp (-b * J e.1)) F) := by
    funext b
    simp only [PercLib.Probability.FiniteProfile.expectation]
    simp_rw [← hw b]
    simp only [mul_comm]
    exact Finset.sum_congr (by ext x; simp) (by intro x hx; rfl)
  have hG (ω : Auxiliary27.Bond Λ → Bool) :
      (∑ e : Auxiliary27.Bond Λ, J e.1 *
        (F (PercLib.Probability.FiniteProfile.force e true ω) - F ω)) =
        G (Auxiliary27.partition ω) := by
    exact Auxiliary27.opening_sum_eq_block_generator J f ω
  have hval :
      PercLib.Probability.FiniteProfile.expectation
        (fun e : Auxiliary27.Bond Λ => 1 - Real.exp (-β * J e.1))
        (fun ω => ∑ e : Auxiliary27.Bond Λ, J e.1 *
          (F (PercLib.Probability.FiniteProfile.force e true ω) - F ω)) =
        ∑ ω, w β ω * G (Auxiliary27.partition ω) := by
    simp only [PercLib.Probability.FiniteProfile.expectation]
    simp_rw [hG, ← hw β]
    simp only [mul_comm]
    exact Finset.sum_congr (by ext x; simp) (by intro x hx; rfl)
  rw [hF, ← hval]
  exact Auxiliary27.expectation_opening_deriv
    (fun e : Auxiliary27.Bond Λ => J e.1) β F

end Z6
