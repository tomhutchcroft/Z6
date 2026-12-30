module

public import Z6.External.ProductBernoulli
public import PercLib.Probability.CountableBK

/-!
# The van den Berg-Kesten inequality for product Bernoulli measures on `ι → Bool`

`Z6.DisjointOccurrence A B` is the event that `A` and `B` occur with disjoint finite sets of open
coordinates as witnesses. The BK inequality `P(A ◻ B) ≤ P(A) P(B)` holds for increasing events
on a countable index set under any independent product Bernoulli measure; it is transported from
PercLib's `countable_profile_bk` along the measurable equivalence `(ι → Bool) ≃ᵐ Set ι`.
-/

@[expose] public section

open MeasureTheory

namespace Z6

variable {ι : Type*}

/-- Disjoint occurrence of `A` and `B` on `ι → Bool`: there are disjoint finite sets `F`, `H`
of open coordinates of `ω` such that opening every coordinate of `F` forces `A`, and opening
every coordinate of `H` forces `B`. -/
def DisjointOccurrence (A B : Set (ι → Bool)) : Set (ι → Bool) :=
  {ω | ∃ F H : Finset ι, Disjoint F H ∧ (∀ i ∈ F, ω i = true) ∧ (∀ i ∈ H, ω i = true) ∧
    (∀ η : ι → Bool, (∀ i ∈ F, η i = true) → η ∈ A) ∧
    (∀ η : ι → Bool, (∀ i ∈ H, η i = true) → η ∈ B)}

theorem image_openSetEquiv_disjointOccurrence_subset (A B : Set (ι → Bool)) :
    openSetEquiv ι '' DisjointOccurrence A B ⊆
      PercLib.Probability.disjointOccurrence (openSetEquiv ι '' A) (openSetEquiv ι '' B) := by
  rintro _ ⟨ω, ⟨F, H, hFH, hF, hH, hA, hB⟩, rfl⟩
  have key : ∀ (C : Set (ι → Bool)) (G : Finset ι), (∀ i ∈ G, ω i = true) →
      (∀ η : ι → Bool, (∀ i ∈ G, η i = true) → η ∈ C) →
      PercLib.Probability.ForcesOn (openSetEquiv ι '' C) (openSetEquiv ι ω) (G : Set ι) := by
    intro C G hG hC η hη
    refine ⟨(openSetEquiv ι).symm η, hC _ fun i hi => ?_, by simp⟩
    have h1 := hη i hi
    rw [← (openSetEquiv ι).apply_symm_apply η, mem_openSetEquiv, mem_openSetEquiv] at h1
    exact h1.2 (hG i hi)
  exact ⟨F, H, F.finite_toSet, H.finite_toSet, by simpa using hFH, key A F hF hA, key B H hH hB⟩

/-- **BK inequality** for increasing events (no measurability needed; measures are outer measures)
under an independent product Bernoulli measure on a countable index set. -/
theorem bernoulliPi_bk [Countable ι] (p : ι → unitInterval) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bernoulliPi p (DisjointOccurrence A B) ≤ bernoulliPi p A * bernoulliPi p B := by
  rw [bernoulliPi_apply, bernoulliPi_apply, bernoulliPi_apply]
  exact (measure_mono (image_openSetEquiv_disjointOccurrence_subset A B)).trans
    (PercLib.Probability.countable_profile_bk p (isUpperSet_image_openSetEquiv hA) (isUpperSet_image_openSetEquiv hB))

/-- BK for `Z6.percolationMeasure` (the bond set is countable). -/
theorem percolationMeasure_bk (L : ℕ) (β : NNReal) {A B : Set (Bond → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    percolationMeasure L β (DisjointOccurrence A B) ≤
      percolationMeasure L β A * percolationMeasure L β B := by
  rw [percolationMeasure_eq_bernoulliPi]
  exact bernoulliPi_bk _ hA hB

end Z6
