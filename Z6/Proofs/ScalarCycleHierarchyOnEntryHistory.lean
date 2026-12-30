module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.VolumeMarkedPathMarkedDerivative

/-!
# Scalar cycle hierarchy on the entry history

The four stopped-interval inputs are not needed: on the half-entry interval the corresponding
estimates are supplied by (H5). Use the fixed-rank approximations to bound the coefficient
perturbations uniformly, even for large crude-bound exponents.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary409

private theorem normalize_rotate {r L : ℕ} [NeZero r] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ) (j : Fin r) :
    normalizedCycleSum L β r a = normalizedCycleSum L β r (a ∘ Auxiliary155.rotate j) := by
  have hs : ∑ i, (a ∘ Auxiliary155.rotate j) i = ∑ i, a i := Equiv.sum_comp _ _
  have hm := Auxiliary155.mass_rotate L β j (Auxiliary155.markedWeight L a)
    (Auxiliary155.markedWeight L (a ∘ Auxiliary155.rotate j))
    (fun z A => Auxiliary155.markedWeight_shift L a A z) (Auxiliary155.markedWeight_rotate j L a)
  rw [normalizedCycleSum, normalizedCycleSum, hs, Auxiliary890.cyc_mass hβ, Auxiliary890.cyc_mass hβ, hm]

/-- The lower source of a doubled mark is a rooted two-mark value after rotation. -/
private theorem lower_source {r L : ℕ} [NeZero r] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : Fin 3 → Fin r)
    (hm : 2 ≤ (Finset.univ.image m).card) (hn : ¬ Function.Injective m) :
    ∃ i : Fin r, i ≠ 0 ∧
      normalizedCycleSum L β r (fun j => if 0 < markVector (List.ofFn m) j then 1 else 0) =
        normalizedCycleSum L β r (markVector [0, i]) := by
  have hc : (Finset.univ.image m).card = 2 := by
    have hle := Finset.card_image_le (s := Finset.univ) (f := m)
    have hne : (Finset.univ.image m).card ≠ (Finset.univ : Finset (Fin 3)).card := by
      intro he
      exact hn (fun _ _ h => Finset.card_image_iff.mp he (Finset.mem_univ _)
        (Finset.mem_univ _) h)
    rw [Finset.card_univ, Fintype.card_fin] at hle hne
    omega
  obtain ⟨j, k, hjk, he⟩ := Finset.card_eq_two.mp hc
  let e := Auxiliary155.rotate j
  have he0 : e 0 = j := by simp [e, Auxiliary155.rotate]
  have hi : e.symm k ≠ 0 := fun h => hjk (he0.symm.trans (e.symm_apply_eq.mp h).symm)
  refine ⟨e.symm k, hi, ?_⟩
  rw [normalize_rotate hβ _ j]
  congr 1
  funext x
  have hx : 0 < markVector (List.ofFn m) (e x) ↔ x = 0 ∨ x = e.symm k := by
    have hmem : e x ∈ Finset.univ.image m ↔ ∃ i, m i = e x := by simp
    rw [markVector, List.count_pos_iff, List.mem_ofFn, ← hmem, he]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← he0, e.injective.eq_iff,
      Equiv.eq_symm_apply]
  change (if 0 < markVector (List.ofFn m) (e x) then 1 else 0) = _
  rw [if_congr hx rfl rfl]
  by_cases hx0 : x = 0
  · subst x
    simp [markVector, hi]
  by_cases hxk : x = e.symm k
  · subst x
    simp [markVector, hi.symm]
  simp [markVector, hx0, hxk, Ne.symm hx0, Ne.symm hxk]

end Auxiliary409

end Z6
