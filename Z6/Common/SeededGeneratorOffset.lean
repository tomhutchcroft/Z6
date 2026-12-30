module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
import Z6.Evolution.GeneratorAux

/-! # The finite merger generator with offsets and forced-open bonds -/

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

public section
noncomputable section

namespace Z6
namespace Common.SeededGenerator

open PercLib.Probability.FiniteProfile

/-- Merger generator with per-bond intensity offsets `o` and forced-open bonds. `forced ≡ False`, `o ≡
0` is `Z6.merger_generator_deriv`. -/
theorem merger_generator_deriv_offset {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (J o : Sym2 Λ → ℝ) (forced : Sym2 Λ → Prop) [DecidablePred forced]
    (f : Finset (Finset Λ) → ℝ) (β : ℝ) :
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if forced e.1 then (if ω e = true then 1 else 0) else
        if ω e = true then 1 - Real.exp (-((b - o e.1) * J e.1))
        else Real.exp (-((b - o e.1) * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β := by
  intro weight part W gen
  classical
  let q (e : Auxiliary27.Bond Λ) (b : ℝ) : ℝ :=
    if forced e.1 then 1 else 1 - Real.exp (-((b - o e.1) * J e.1))
  let F : (Auxiliary27.Bond Λ → Bool) → ℝ := fun ω => f (Auxiliary27.partition ω)
  have hpart (ω : Auxiliary27.Bond Λ → Bool) : Auxiliary27.partition ω = part ω :=
    Auxiliary27.partition_eq_draft ω
  have hw (b : ℝ) (ω : Auxiliary27.Bond Λ → Bool) :
      weight b ω = PercLib.Probability.FiniteProfile.weight (fun e => q e b) ω := by
    dsimp only [weight, PercLib.Probability.FiniteProfile.weight]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : forced e.1 <;> cases ω e <;> simp [q, he]
  have hF : (fun b => ∑ ω, weight b ω * f (part ω)) =
      (fun b => expectation (fun e => q e b) F) := by
    funext b
    simp only [expectation, ← hw, F, hpart]
    exact Finset.sum_congr (by ext ω; simp) fun _ _ => mul_comm _ _
  -- Forced bonds have both zero derivative and zero closed-bond factor.
  have hq (e : Auxiliary27.Bond Λ) : HasDerivAt (q e) (J e.1 * (1 - q e β)) β := by
    by_cases he : forced e.1
    · simpa [q, he] using (hasDerivAt_const β (1 : ℝ))
    · have hlinear := (((hasDerivAt_id β).sub_const (o e.1)).mul_const (J e.1)).neg
      simpa [q, he, mul_comm] using hlinear.exp.const_sub 1
  have hG (ω : Auxiliary27.Bond Λ → Bool) :
      (∑ e : Auxiliary27.Bond Λ, J e.1 * (F (force e true ω) - F ω)) = gen (part ω) := by
    rw [← hpart ω]
    exact Auxiliary27.opening_sum_eq_block_generator J f ω
  have hval :
      (∑ e : Auxiliary27.Bond Λ, (J e.1 * (1 - q e β)) *
        expectation (fun j => q j β) (difference e F)) =
      ∑ ω, weight β ω * gen (part ω) := by
    calc
      _ = ∑ e : Auxiliary27.Bond Λ, J e.1 *
          expectation (fun j => q j β) (fun ω => F (force e true ω) - F ω) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Auxiliary27.expectation_increment, mul_assoc]
      _ = expectation (fun j => q j β)
          (fun ω => ∑ e : Auxiliary27.Bond Λ, J e.1 * (F (force e true ω) - F ω)) := by
        simp only [expectation, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := by
        simp only [expectation, hG, ← hw]
        exact Finset.sum_congr (by ext ω; simp) fun _ _ => mul_comm _ _
  rw [hF, ← hval]
  exact expectation_hasDerivAt q (fun e => J e.1 * (1 - q e β)) β hq F

end Common.SeededGenerator
end Z6
