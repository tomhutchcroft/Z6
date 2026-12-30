module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockFiniteOpenBondExpectationDerivative
import Z6.Evolution.Generator
import Z6.Assembly.SwitchingLemma

/-! Assembly of the finite configuration derivative in open-bond form. -/

public section

open MeasureTheory
open scoped NNReal ENNReal Topology

namespace Z6

private theorem merger_generator_deriv_adapter
    (Λ : Type*) (instFintype : Fintype Λ) (instDecidableEq : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β) :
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
  exact @merger_generator_deriv Λ instFintype instDecidableEq J hJ f β hβ

private theorem switching_lemma_adapter
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ := by
  exact @switching_lemma L hL β hβ0 hβ

/-- Use the configuration-level generator on a finite set of allowed bonds, with the common positive
rate j. The open-bond form is at β > 0. -/
theorem clock_finite_open_bond_expectation_derivative {L : ℕ} (hL : 1 ≤ L)
    (E : Finset Bond) (hE : ∀ e ∈ E, bondRate L e = entryJ L)
    (f : (E → Bool) → ℝ) {β : ℝ≥0} (hβ : 0 < β) :
    let w (r : ℝ) (ω : E → Bool) : ℝ :=
      ∏ e : E, if ω e = true then 1 - Real.exp (-(r * entryJ L))
        else Real.exp (-(r * entryJ L))
    HasDerivAt (fun r : ℝ => ∑ ω : E → Bool, w r ω * f ω)
      (switchingFactor L β * ∑ e : E, ∑ ω : E → Bool,
        w (β : ℝ) ω * (if ω e = true then f ω - f (Function.update ω e false) else 0))
      (β : ℝ) := by
  exact clock_finite_open_bond_expectation_derivative_of_inputs.{0}
    merger_generator_deriv_adapter switching_lemma_adapter hL E hE f hβ

end Z6
