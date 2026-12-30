module

public import Mathlib

/-! # Order transfer for chosen subsets -/

public section

open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2986
namespace SeedSwitch
noncomputable section

theorem image_inj_of_injOn {α : Type*} [DecidableEq α] {s : Finset α} {κ : α → ℕ}
    (hκ : Set.InjOn κ s) {E F : Finset α} (hE : E ⊆ s) (hF : F ⊆ s)
    (h : E.image κ = F.image κ) : E = F := by
  ext a
  constructor
  · intro ha
    have : κ a ∈ F.image κ := h ▸ Finset.mem_image_of_mem κ ha
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this
    exact (hκ (hF hb) (hE ha) hba) ▸ hb
  · intro ha
    have : κ a ∈ E.image κ := h.symm ▸ Finset.mem_image_of_mem κ ha
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this
    exact (hκ (hE hb) (hF ha) hba) ▸ hb

/-- Transfer of a rank count along an injective key. -/
theorem transfer_key {α : Type*} [DecidableEq α] (q : ℕ) (s : Finset α) (κ : α → ℕ)
    (hκ : Set.InjOn κ s) {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ E ∈ s.powersetCard q, G ((s.filter fun e => e ∉ E ∧
        (E.filter fun e' => κ e' < κ e).card = 3).card) =
      ∑ E ∈ (s.image κ).powersetCard q, G (((s.image κ).filter fun e => e ∉ E ∧
        (E.filter fun e' => e' < e).card = 3).card) := by
  refine Finset.sum_bij (fun E _ => E.image κ) ?_ ?_ ?_ ?_
  · intro E hE
    rw [Finset.mem_powersetCard] at hE ⊢
    exact ⟨Finset.image_subset_image hE.1, (Finset.card_image_of_injOn (hκ.mono hE.1)).trans hE.2⟩
  · intro E hE F hF h
    rw [Finset.mem_powersetCard] at hE hF
    exact image_inj_of_injOn hκ hE.1 hF.1 h
  · intro E' hE'
    rw [Finset.mem_powersetCard] at hE'
    refine ⟨s.filter (fun e : α => κ e ∈ E'), ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      have himg : (s.filter fun e : α => κ e ∈ E').image κ = E' := by
        ext a
        constructor
        · intro ha
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp hb).2
        · intro ha
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hE'.1 ha)
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ha⟩, rfl⟩
      have hc := Finset.card_image_of_injOn
        (hκ.mono (Finset.filter_subset (fun e : α => κ e ∈ E') s))
      rw [himg] at hc
      exact hc.symm.trans hE'.2
    · ext a
      constructor
      · intro ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hb).2
      · intro ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hE'.1 ha)
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ha⟩, rfl⟩
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    congr 2
    have hEs := hE.1
    -- the rank count is preserved
    have key : ((s.image κ).filter fun e' => e' ∉ E.image κ ∧
        ((E.image κ).filter fun e'' => e'' < e').card = 3) =
        (s.filter fun e => e ∉ E ∧ (E.filter fun e' => κ e' < κ e).card = 3).image κ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, h1, h2⟩
        refine ⟨b, ⟨hb, fun hbE => h1 ⟨b, hbE, rfl⟩, ?_⟩, rfl⟩
        rw [← h2, Finset.filter_image, Finset.card_image_of_injOn (hκ.mono ?_)]
        intro x hx
        exact hEs (Finset.mem_filter.mp hx).1
      · rintro ⟨b, ⟨hb, h1, h2⟩, rfl⟩
        refine ⟨⟨b, hb, rfl⟩, fun h => h1 ?_, ?_⟩
        · obtain ⟨c, hc, hcb⟩ := h
          exact (hκ (hEs hc) hb hcb) ▸ hc
        · rw [← h2, Finset.filter_image, Finset.card_image_of_injOn (hκ.mono ?_)]
          intro x hx
          exact hEs (Finset.mem_filter.mp hx).1
    rw [key, Finset.card_image_of_injOn (hκ.mono (Finset.filter_subset _ _))]

/-- Transfer of the rank count from `range N` to a finite set of naturals of size `N`. -/
theorem transfer_range (q : ℕ) (T : Finset ℕ) {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ E ∈ (Finset.range T.card).powersetCard q, G (((Finset.range T.card).filter fun e =>
        e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card) =
      ∑ E ∈ T.powersetCard q, G ((T.filter fun e => e ∉ E ∧
        (E.filter fun e' => e' < e).card = 3).card) := by
  let f : ℕ → ℕ := fun i => if h : i < T.card then T.orderEmbOfFin rfl ⟨i, h⟩ else 0
  have hf : ∀ i j, i < T.card → j < T.card → (f i < f j ↔ i < j) := by
    intro i j hi hj
    simp only [f, hi, hj, dite_true]
    rw [OrderEmbedding.lt_iff_lt]
    exact Fin.mk_lt_mk
  have hinj : Set.InjOn f ((Finset.range T.card : Finset ℕ) : Set ℕ) := by
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hf i j hi hj).mpr h' |>.ne h
    · exact (hf j i hj hi).mpr h' |>.ne h.symm
  have himg : (Finset.range T.card).image f = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hi' := Finset.mem_range.mp hi
      simp only [f, hi', dite_true]
      exact T.orderEmbOfFin_mem rfl _
    · intro ha
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin T rfl ▸ (ha : a ∈ T) : a ∈ Set.range (T.orderEmbOfFin rfl))
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, by
        simp only [f, i.isLt, dite_true]; exact hi⟩
  have h := transfer_key q (Finset.range T.card) f hinj G
  rw [himg] at h
  rw [← h]
  refine Finset.sum_congr rfl fun E hE => ?_
  congr 2
  rw [Finset.mem_powersetCard] at hE
  refine Finset.filter_congr fun e he => ?_
  have he' := Finset.mem_range.mp he
  refine and_congr Iff.rfl ?_
  rw [show (E.filter fun e' => f e' < f e) = E.filter fun e' => e' < e from
    Finset.filter_congr fun e' he'' => hf e' e (Finset.mem_range.mp (hE.1 he'')) he']

/-- The rank sum over `range N` equals the rank sum over a finite set with an injective key. -/
theorem rank_sum {α : Type*} [DecidableEq α] (q : ℕ) (s : Finset α) (κ : α → ℕ)
    (hκ : Set.InjOn κ s) {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ E ∈ (Finset.range s.card).powersetCard q, G (((Finset.range s.card).filter fun e =>
        e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card) =
      ∑ E ∈ s.powersetCard q, G ((s.filter fun e => e ∉ E ∧
        (E.filter fun e' => κ e' < κ e).card = 3).card) := by
  have hc : (s.image κ).card = s.card := Finset.card_image_of_injOn hκ
  have h := transfer_range q (s.image κ) G
  rw [hc] at h
  rw [h, transfer_key q s κ hκ G]

end
end SeedSwitch
end Auxiliary2986
end Z6
