module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
import Z6.Bridge.Law

/-!
# Relabelling invariance of the exposure measures

A contact graph isomorphism (a bijection of positions, a bijection of contacts and an orientation
flag per contact) leaves the exposure sums of shape tests unchanged.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2113

theorem count_labels {ι X : Type*} [Fintype ι] (a : ι → ℕ) (A : ι → Finset X) :
    (∑' t : (i : ι) → Fin (a i) → X, ∏ i, ∏ j, if t i j ∈ A i then (1 : ℝ≥0∞) else 0) =
    ∏ i, (↑(A i).card : ℝ≥0∞) ^ a i := by
  let V := Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (a i) => A i
  rw [tsum_eq_sum (s := V)]
  · have he (t) (ht : t ∈ V) :
        (∏ i, ∏ j, if t i j ∈ A i then (1 : ℝ≥0∞) else 0) = 1 := by
      simp only [V, Fintype.mem_piFinset] at ht
      simp [ht]
    rw [Finset.sum_congr rfl he]
    simp [V]
  · intro t ht
    simp only [V, Fintype.mem_piFinset, not_forall] at ht
    obtain ⟨i, j, hj⟩ := ht
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))

noncomputable def edgeW (L : ℕ) (g : ContactGraph)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ),
    ∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
      ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0

theorem lw_eq (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (f : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    labelledWeight L g a (fun _ B _ _ => f B) η A =
      edgeW L g A * (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * f A := by
  unfold labelledWeight edgeW
  beta_reduce
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  congr 2
  convert count_labels a A

/-- A contact graph isomorphism from `g` to `g'`. -/
structure GraphIso (g g' : ContactGraph) where
  /-- The bijection of positions. -/
  pos : Fin g.n ≃ Fin g'.n
  /-- The bijection of contacts. -/
  con : Fin g.m ≃ Fin g'.m
  /-- Whether a contact changes orientation. -/
  flip : Fin g.m → Bool
  ends_eq : ∀ j, g'.ends (con j) =
    if flip j then (pos (g.ends j).2, pos (g.ends j).1) else (pos (g.ends j).1, pos (g.ends j).2)

/-- In a connected graph with a contact, every position has positive degree. -/
theorem degree_pos {v s : ℕ} (hs : 0 < s) (u w : Fin s → Fin v)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) (i : Fin v) :
    0 < (Finset.univ.filter fun j => u j = i ∨ w j = i).card := by
  rw [Finset.card_pos]
  rcases (connected i (u ⟨0, hs⟩)).cases_head with h | ⟨c, ⟨k, hk⟩, _⟩
  · exact ⟨⟨0, hs⟩, by simp [h]⟩
  · refine ⟨k, ?_⟩
    rcases hk with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp [h1]
    · simp [h2]

/-- Without a position of degree one, maximal degree two means every degree is two. -/
theorem degree_eq_two {v s : ℕ} (hs : 0 < s) (u w : Fin s → Fin v)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (hdeg : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2)
    (hleaf : ¬ ∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) (i : Fin v) :
    (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 2 := by
  have h0 := degree_pos hs u w connected i
  have h1 : (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≠ 1 := fun h => hleaf ⟨i, h⟩
  have h2 := hdeg i
  omega

end Auxiliary2113
end Z6
