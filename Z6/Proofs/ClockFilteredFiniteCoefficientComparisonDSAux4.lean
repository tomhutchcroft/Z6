module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9

/-! # Filtered finite coefficients: positions of the decorated cycles -/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

/-- The first piece of segment `l`: one more than the number of cuts before it. -/
def segFirst (o c : ℕ → ℕ) (l : ℕ) : ℕ := 1 + ∑ t ∈ range l, (o t + c t)

/-- The offset of the tested piece inside its segment: three or four, whichever is odd. -/
def testOff (f : ℕ) : ℕ := if f % 2 = 0 then 3 else 4

/-- The tested piece of segment `l`. -/
def testPos (o c : ℕ → ℕ) (l : ℕ) : ℕ := segFirst o c l + testOff (segFirst o c l)

theorem testPos_odd (o c : ℕ → ℕ) (l : ℕ) : testPos o c l % 2 = 1 := by
  unfold testPos testOff; split_ifs <;> omega

theorem testPos_ge (o c : ℕ → ℕ) (l : ℕ) : segFirst o c l + 3 ≤ testPos o c l := by
  unfold testPos testOff; split_ifs <;> omega

theorem testPos_le (o c : ℕ → ℕ) (l : ℕ) : testPos o c l ≤ segFirst o c l + 4 := by
  unfold testPos testOff; split_ifs <;> omega

theorem rot_val {N : ℕ} (x : Fin N) : (finRotate N x).val = (x.val + 1) % N := by
  have : NeZero N := ⟨by have := x.2; omega⟩
  rw [finRotate_apply, Fin.val_add]
  simp [Nat.add_mod]

theorem rot_val_eq (N : ℕ) (x : Fin N) (y : ℕ) (h : (finRotate N x).val = y) :
    (x.val + 1) % N = y := by rw [← h, rot_val]

/-- Positions in a cycle of rank `2 kk`: the side conditions of the terminal transfer follow
from separation of the tested positions from each other, from the root and from the marks. -/
theorem cycle_side_conditions (kk i dd : ℕ) (vp : Fin i → ℕ) (tp : Fin dd → ℕ)
    (htp_odd : ∀ t, tp t % 2 = 1) (htp_lo : ∀ t, 4 ≤ tp t) (htp_hi : ∀ t, tp t + 4 ≤ 2 * kk)
    (hsep : ∀ t s, tp t + 3 ≤ vp s ∨ vp s + 3 ≤ tp t)
    (htt : ∀ t t', t ≠ t' → tp t + 6 ≤ tp t' ∨ tp t' + 6 ≤ tp t) :
    let a : Fin (ContactGraph.cycle kk).n → ℕ := fun l =>
      (if l.val = 0 then 2 else 0) + (univ.filter fun s => vp s = l.val).card
    ∃ pos : Fin dd ↪ Fin (ContactGraph.cycle kk).n, (∀ t, (pos t).val = tp t) ∧
      (∀ t, (ContactGraph.cycle kk).odd (pos t) = true ∧ a (pos t) = 0) ∧
      (∀ t e l, (ContactGraph.cycle kk).ends e = (pos t, l) ∨
        (ContactGraph.cycle kk).ends e = (l, pos t) → a l = 0) ∧
      (∀ t t', t ≠ t' → pos t' ≠ finRotate (2 * kk) (finRotate (2 * kk) (pos t))) := by
  intro a
  have hlt : ∀ t, tp t < 2 * kk := fun t => by have := htp_hi t; omega
  have hinj : Function.Injective fun t : Fin dd => (⟨tp t, hlt t⟩ : Fin (2 * kk)) := by
    intro t t' h
    by_contra hne
    have := htt t t' hne
    have h' : tp t = tp t' := congrArg Fin.val h
    omega
  have ha0 : ∀ l : Fin (2 * kk), l.val ≠ 0 → (∀ s, vp s ≠ l.val) → a l = 0 := by
    intro l hl hv
    simp only [a, hl, ite_false, zero_add, card_eq_zero, filter_eq_empty_iff]
    exact fun s _ => hv s
  refine ⟨⟨fun t => ⟨tp t, hlt t⟩, hinj⟩, fun t => rfl, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ha0 ⟨tp t, hlt t⟩ (by have := htp_lo t; simp only; omega) ?_⟩
    · show (tp t % 2 == 1) = true
      simp [htp_odd t]
    · intro s h; have := hsep t s; simp only at h; omega
  · intro t e l h
    replace h : ((e : Fin (2 * kk)), finRotate (2 * kk) e) =
        ((⟨tp t, hlt t⟩ : Fin (2 * kk)), (l : Fin (2 * kk))) ∨
        ((e : Fin (2 * kk)), finRotate (2 * kk) e) = ((l : Fin (2 * kk)), ⟨tp t, hlt t⟩) := h
    have hk := htp_hi t
    have hlo := htp_lo t
    rcases h with h | h
    · have h1 : e.val = tp t := congrArg (fun x => x.1.val) h
      have h2 : (finRotate (2 * kk) e).val = l.val := congrArg (fun x => x.2.val) h
      replace h2 := rot_val_eq (2 * kk) e _ h2
      rw [h1, Nat.mod_eq_of_lt (by omega)] at h2
      refine ha0 l (by omega) fun s hs => ?_
      have := hsep t s; omega
    · have h1 : e.val = l.val := congrArg (fun x => x.1.val) h
      have h2 : (finRotate (2 * kk) e).val = tp t := congrArg (fun x => x.2.val) h
      replace h2 := rot_val_eq (2 * kk) e _ h2
      rw [h1] at h2
      have hl2 : l.val < 2 * kk := l.2
      have h3 : l.val + 1 < 2 * kk := by
        by_contra hc
        have : l.val + 1 = 2 * kk := by omega
        rw [this, Nat.mod_self] at h2; omega
      rw [Nat.mod_eq_of_lt h3] at h2
      refine ha0 l (by omega) fun s hs => ?_
      have := hsep t s; omega
  · intro t t' hne h
    have h3 : tp t' = (finRotate (2 * kk) (finRotate (2 * kk)
        (⟨tp t, hlt t⟩ : Fin (2 * kk)))).val := congrArg Fin.val h
    rw [rot_val, rot_val] at h3
    have hk := htp_hi t
    rw [Nat.mod_eq_of_lt (a := tp t + 1) (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    have := htt t t' (Ne.symm hne |>.symm)
    omega

end Auxiliary2574

end Z6

end

/-!
# Filtered finite coefficients: splitting cut sets at a seed vertex or at a cut

Rank counts and interior piece lengths of the union are those of the two parts.
-/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

/-- The number of cuts below `t`. -/
def cntBelow (S : Finset ℕ) (t : ℕ) : ℕ := (S.filter fun e => e < t).card

/-- The number of non-cut bonds of `range M` with exactly `r` cuts below them. -/
def gapCnt (M : ℕ) (S : Finset ℕ) (r : ℕ) : ℕ :=
  ((range M).filter fun x => x ∉ S ∧ cntBelow S x = r).card

/-- Translation of a finite set of naturals. -/
def shiftBy (T : Finset ℕ) (s : ℕ) : Finset ℕ := T.map (addRightEmbedding s)

theorem mem_shiftBy {T : Finset ℕ} {s x : ℕ} : x ∈ shiftBy T s ↔ s ≤ x ∧ x - s ∈ T := by
  simp only [shiftBy, mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · rintro ⟨h1, h2⟩; exact ⟨x - s, h2, by omega⟩

theorem card_shiftBy (T : Finset ℕ) (s : ℕ) : (shiftBy T s).card = T.card := card_map _

theorem cntBelow_shiftBy (T : Finset ℕ) (s t : ℕ) :
    cntBelow (shiftBy T s) t = cntBelow T (t - s) := by
  unfold cntBelow shiftBy
  rw [filter_map, card_map]
  congr 1
  ext y; simp only [mem_filter, Function.comp_apply, addRightEmbedding_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

theorem disjoint_shiftBy {S₁ T : Finset ℕ} {s : ℕ} (h : S₁ ⊆ range s) :
    Disjoint S₁ (shiftBy T s) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have := mem_range.1 (h hx)
  have := (mem_shiftBy.1 hx').1
  omega

theorem cntBelow_le_card (S : Finset ℕ) (t : ℕ) : cntBelow S t ≤ S.card :=
  card_filter_le _ _

theorem cntBelow_union (S₁ T : Finset ℕ) (s t : ℕ) (h : S₁ ⊆ range s) :
    cntBelow (S₁ ∪ shiftBy T s) t =
      if t ≤ s then cntBelow S₁ t else S₁.card + cntBelow T (t - s) := by
  have hd := disjoint_shiftBy (T := T) h
  unfold cntBelow
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  have := cntBelow_shiftBy T s t
  unfold cntBelow at this
  rw [this]
  split_ifs with hts
  · have : t - s = 0 := by omega
    rw [this]; simp
  · congr 1
    rw [filter_true_of_mem]
    intro x hx; have := mem_range.1 (h hx); omega

theorem mem_union_shiftBy {S₁ T : Finset ℕ} {s x : ℕ} (h : S₁ ⊆ range s) :
    x ∈ S₁ ∪ shiftBy T s ↔ (x < s ∧ x ∈ S₁) ∨ (s ≤ x ∧ x - s ∈ T) := by
  rw [mem_union, mem_shiftBy]
  constructor
  · rintro (hx | hx)
    · exact Or.inl ⟨mem_range.1 (h hx), hx⟩
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl hx.2
    · exact Or.inr hx

/-- Interior pieces of the first part. -/
theorem gapCnt_union_left (M s : ℕ) (S₁ T : Finset ℕ) (h : S₁ ⊆ range s) (hs : s ≤ M) (r : ℕ)
    (hr : r < S₁.card) : gapCnt M (S₁ ∪ shiftBy T s) r = gapCnt s S₁ r := by
  unfold gapCnt
  congr 1
  ext x
  simp only [mem_filter, mem_range, cntBelow_union S₁ T s x h, mem_union_shiftBy h]
  constructor
  · rintro ⟨hxM, hxS, hc⟩
    split_ifs at hc with hxs
    · by_cases hxs' : x < s
      · exact ⟨hxs', fun h1 => hxS (Or.inl ⟨hxs', h1⟩), hc⟩
      · exfalso
        have : x = s := by omega
        subst this
        have : cntBelow S₁ x = S₁.card := by
          unfold cntBelow; rw [filter_true_of_mem]; intro y hy; exact mem_range.1 (h hy)
        omega
    · omega
  · rintro ⟨hxs, hxS, hc⟩
    have hle : x ≤ s := hxs.le
    refine ⟨by omega, ?_, by rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]; exact hc⟩
    · rintro (⟨_, h1⟩ | ⟨h1, _⟩)
      · exact hxS h1
      · omega

/-- Pieces of the second part, past the first. -/
theorem gapCnt_union_right (M s : ℕ) (S₁ T : Finset ℕ) (h : S₁ ⊆ range s) (hs : s ≤ M)
    (r : ℕ) (hr : S₁.card < r) :
    gapCnt M (S₁ ∪ shiftBy T s) r = gapCnt (M - s) T (r - S₁.card) := by
  unfold gapCnt
  symm
  refine Finset.card_bij (fun y _ => y + s) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_range] at hy ⊢
    obtain ⟨hyM, hyT, hc⟩ := hy
    refine ⟨by omega, ?_, ?_⟩
    · rw [mem_union_shiftBy h]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · omega
      · exact hyT (by simpa using h2)
    · rw [cntBelow_union S₁ T s _ h]
      split_ifs with h1
      · have : y = 0 := by omega
        subst this
        have : cntBelow T 0 = 0 := by simp [cntBelow]
        omega
      · simp only [Nat.add_sub_cancel]; omega
  · intro y _ y' _ hyy; omega
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    obtain ⟨hxM, hxS, hc⟩ := hx
    rw [cntBelow_union S₁ T s _ h] at hc
    split_ifs at hc with h1
    · have := cntBelow_le_card S₁ x; omega
    · refine ⟨x - s, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      refine ⟨by omega, fun h2 => hxS ((mem_union_shiftBy h).2 (Or.inr ⟨by omega, h2⟩)), by omega⟩

/-- Pieces after a leading cut at zero. -/
theorem gapCnt_insert_zero (L : ℕ) (S₂ : Finset ℕ) (r : ℕ) :
    gapCnt (L + 1) (insert 0 (shiftBy S₂ 1)) (r + 1) = gapCnt L S₂ r := by
  unfold gapCnt
  symm
  have hc : ∀ x, cntBelow (insert 0 (shiftBy S₂ 1)) (x + 1) = cntBelow S₂ x + 1 := by
    intro x
    unfold cntBelow
    rw [filter_insert, ite_eq_left_of_eq_true _ _ (eq_true (Nat.succ_pos x)), card_insert_of_notMem]
    · have := cntBelow_shiftBy S₂ 1 (x + 1); unfold cntBelow at this; rw [this]; simp
    · simp [mem_shiftBy]
  refine Finset.card_bij (fun y _ => y + 1) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_range, mem_insert, mem_shiftBy] at hy ⊢
    refine ⟨by omega, ?_, by rw [hc]; omega⟩
    rintro (h1 | ⟨_, h2⟩)
    · omega
    · exact hy.2.1 (by simpa using h2)
  · intro y _ y' _ hyy; omega
  · intro x hx
    simp only [mem_filter, mem_range, mem_insert, mem_shiftBy] at hx
    obtain ⟨hxL, hxS, hcx⟩ := hx
    have hx0 : x ≠ 0 := fun h0 => hxS (Or.inl h0)
    refine ⟨x - 1, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, fun h2 => hxS (Or.inr ⟨by omega, h2⟩), ?_⟩
    have := hc (x - 1)
    rw [show x - 1 + 1 = x by omega] at this
    omega

/-- Splitting a cut set at a fixed position (a labelled seed vertex). -/
theorem sum_split_vertex (M s m₁ m₂ : ℕ) (hs : s ≤ M) (f : Finset ℕ → ℝ) :
    ∑ S ∈ (range M).powersetCard (m₁ + m₂), (if cntBelow S s = m₁ then f S else 0) =
      ∑ S₁ ∈ (range s).powersetCard m₁, ∑ T ∈ (range (M - s)).powersetCard m₂,
        f (S₁ ∪ shiftBy T s) := by
  rw [← sum_filter, ← sum_product']
  have hcardA : ∀ S : Finset ℕ, (S.filter fun e => e < s).card = cntBelow S s := fun S => rfl
  refine sum_nbij' (fun S => (S.filter (fun e => e < s), (S.filter (fun e => s ≤ e)).image
      (fun x => x - s))) (fun x => x.1 ∪ shiftBy x.2 s) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hSM, hSc⟩, hcnt⟩ := hS
    have hinj : Set.InjOn (fun x => x - s) (S.filter fun e => s ≤ e : Finset ℕ) := by
      intro x hx y hy hxy
      simp only [coe_filter] at hx hy
      change _ ∧ _ at hx; change _ ∧ _ at hy
      simp only at hxy; omega
    have hsplit := card_filter_add_card_filter_not (s := S) (fun e => e < s)
    have hneg : (S.filter fun e => ¬ e < s) = S.filter fun e => s ≤ e := by
      congr 1; ext x; simp
    rw [hneg] at hsplit
    simp only [mem_product, mem_powersetCard]
    refine ⟨⟨fun x hx => ?_, by rw [hcardA]; exact hcnt⟩, ⟨fun x hx => ?_, ?_⟩⟩
    · exact mem_range.2 (mem_filter.1 hx).2
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      have := mem_range.1 (hSM (mem_filter.1 hy).1)
      have := (mem_filter.1 hy).2
      exact mem_range.2 (by omega)
    · rw [card_image_of_injOn hinj]; rw [hcardA] at hsplit; omega
  · intro x hx
    simp only [mem_product, mem_powersetCard] at hx
    obtain ⟨⟨hA, hAc⟩, ⟨hT, hTc⟩⟩ := hx
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨fun y hy => ?_, ?_⟩, ?_⟩
    · rcases (mem_union_shiftBy hA).1 hy with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact mem_range.2 (by omega)
      · have := mem_range.1 (hT h2); exact mem_range.2 (by omega)
    · rw [card_union_of_disjoint (disjoint_shiftBy hA), card_shiftBy, hAc, hTc]
    · rw [cntBelow_union _ _ _ _ hA, ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
      unfold cntBelow; rw [filter_true_of_mem fun y hy => mem_range.1 (hA hy), hAc]
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    ext x
    rw [mem_union_shiftBy (fun y hy => mem_range.2 (mem_filter.1 hy).2)]
    simp only [mem_filter, mem_image]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨h1, y, ⟨hy, hsy⟩, hyx⟩)
      · exact h
      · have : y = x := by omega
        rw [← this]; exact hy
    · intro hx
      by_cases hxs : x < s
      · exact Or.inl ⟨hxs, hx, hxs⟩
      · exact Or.inr ⟨by omega, x, ⟨hx, by omega⟩, rfl⟩
  · intro x hx
    simp only [mem_product, mem_powersetCard] at hx
    obtain ⟨⟨hA, _⟩, _⟩ := hx
    ext1
    · ext y
      simp only [mem_filter, mem_union_shiftBy hA]
      constructor
      · rintro ⟨(⟨_, h⟩ | ⟨h1, _⟩), h2⟩
        · exact h
        · omega
      · intro hy; have := mem_range.1 (hA hy); exact ⟨Or.inl ⟨this, hy⟩, this⟩
    · ext y
      simp only [mem_image, mem_filter, mem_union_shiftBy hA]
      constructor
      · rintro ⟨z, ⟨(⟨h1, _⟩ | ⟨_, h2⟩), h3⟩, rfl⟩
        · omega
        · exact h2
      · intro hy; exact ⟨y + s, ⟨Or.inr ⟨by omega, by simpa using hy⟩, by omega⟩, by omega⟩
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    congr 1
    ext x
    rw [mem_union_shiftBy (fun y hy => mem_range.2 (mem_filter.1 hy).2)]
    simp only [mem_filter, mem_image]
    constructor
    · intro hx
      by_cases hxs : x < s
      · exact Or.inl ⟨hxs, hx, hxs⟩
      · exact Or.inr ⟨by omega, x, ⟨hx, by omega⟩, rfl⟩
    · rintro (⟨_, h, _⟩ | ⟨h1, y, ⟨hy, hsy⟩, hyx⟩)
      · exact h
      · have : y = x := by omega
        rw [← this]; exact hy

/-- Exactly one element of a set has a given rank below its cardinality. -/
theorem card_filter_cntBelow_eq_one (S : Finset ℕ) (j : ℕ) (hj : j < S.card) :
    (S.filter fun e => cntBelow S e = j).card = 1 := by
  have hlt : ∀ e ∈ S, ∀ e' ∈ S, e < e' → cntBelow S e < cntBelow S e' := by
    intro e he e' he' hee'
    unfold cntBelow
    refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
    · have := h (mem_filter.2 ⟨he, hee'⟩); simp at this
  have hinj : Set.InjOn (cntBelow S) S := by
    intro e he e' he' h
    rcases lt_trichotomy e e' with h1 | h1 | h1
    · have := hlt e he e' he' h1; omega
    · exact h1
    · have := hlt e' he' e he h1; omega
  have hmaps : ∀ e ∈ S, cntBelow S e ∈ range S.card := by
    intro e he
    refine mem_range.2 (card_lt_card ⟨filter_subset _ _, fun h => ?_⟩)
    have := h he; simp at this
  obtain ⟨e, he, hej⟩ := surj_on_of_inj_on_of_card_le (s := S) (t := range S.card)
    (fun e _ => cntBelow S e) hmaps (fun a b ha hb h => hinj ha hb h) (by simp) j (mem_range.2 hj)
  rw [card_eq_one]
  refine ⟨e, ?_⟩
  ext x
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hx, hxj⟩; exact hinj hx he (hxj.trans hej)
  · rintro rfl; exact ⟨he, hej.symm⟩

/-- Sets of size `m + 1` in `range L` containing zero. -/
theorem sum_powersetCard_zero_mem (L m : ℕ) (g : Finset ℕ → ℝ) :
    ∑ T ∈ (range (L + 1)).powersetCard (m + 1), (if 0 ∈ T then g T else 0) =
      ∑ S₂ ∈ (range L).powersetCard m, g (insert 0 (shiftBy S₂ 1)) := by
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun S₂ => insert 0 (shiftBy S₂ 1))
    (fun T => (T.erase 0).image (fun x => x - 1)) ?_ ?_ ?_ ?_ ?_
  · intro S₂ hS
    simp only [mem_powersetCard] at hS
    simp only [mem_filter, mem_powersetCard, mem_insert, true_or, and_true]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · simp
      · have := mem_shiftBy.1 hx; have := mem_range.1 (hS.1 this.2); exact mem_range.2 (by omega)
    · rw [card_insert_of_notMem (by simp [mem_shiftBy]), card_shiftBy, hS.2]
  · intro T hT
    simp only [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hTL, hTc⟩, h0⟩ := hT
    have hinj : Set.InjOn (fun x => x - 1) (T.erase 0 : Finset ℕ) := by
      intro x hx y hy hxy
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hx hy
      simp only at hxy; omega
    simp only [mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      have := mem_range.1 (hTL (mem_of_mem_erase hy))
      have := ne_of_mem_erase hy
      exact mem_range.2 (by omega)
    · rw [card_image_of_injOn hinj, card_erase_of_mem h0, hTc]; rfl
  · intro S₂ _
    ext x
    simp only [mem_image, mem_erase, mem_insert, mem_shiftBy]
    constructor
    · rintro ⟨y, ⟨hy0, (rfl | ⟨_, hy⟩)⟩, rfl⟩
      · exact absurd rfl hy0
      · exact hy
    · intro hx; exact ⟨x + 1, ⟨by omega, Or.inr ⟨by omega, by simpa using hx⟩⟩, by omega⟩
  · intro T hT
    simp only [mem_filter] at hT
    ext x
    simp only [mem_insert, mem_shiftBy, mem_image, mem_erase]
    constructor
    · rintro (rfl | ⟨h1, y, ⟨hy0, hy⟩, hyx⟩)
      · exact hT.2
      · have : y = x := by omega
        rw [← this]; exact hy
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨by omega, x, ⟨hx0, hx⟩, by omega⟩
  · intro _ _; rfl

/-- Splitting a cut set at its element of rank `m₁` (a definite cut). -/
theorem sum_split_cut (M m₁ m₂ : ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ (range M).powersetCard (m₁ + (m₂ + 1)), f S =
      ∑ e ∈ range M, ∑ S₁ ∈ (range e).powersetCard m₁,
        ∑ S₂ ∈ (range (M - e - 1)).powersetCard m₂,
          f (S₁ ∪ shiftBy (insert 0 (shiftBy S₂ 1)) e) := by
  have h1 : ∀ S ∈ (range M).powersetCard (m₁ + (m₂ + 1)),
      f S = ∑ e ∈ range M, (if cntBelow S e = m₁ then (if e ∈ S then f S else 0) else 0) := by
    intro S hS
    simp only [mem_powersetCard] at hS
    have hc := card_filter_cntBelow_eq_one S m₁ (by omega)
    have : ∑ e ∈ range M, (if cntBelow S e = m₁ then (if e ∈ S then f S else 0) else 0) =
        ∑ e ∈ S.filter (fun e => cntBelow S e = m₁), f S := by
      rw [sum_filter]
      rw [← sum_subset hS.1]
      · exact sum_congr rfl fun e he => by simp [he]
      · intro e _ he; simp [he]
    rw [this, sum_const, hc, one_smul]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun e he => ?_
  have heM := mem_range.1 he
  rw [sum_split_vertex M e m₁ (m₂ + 1) heM.le]
  refine sum_congr rfl fun S₁ hS₁ => ?_
  have hA : S₁ ⊆ range e := (mem_powersetCard.1 hS₁).1
  obtain ⟨L, hL⟩ : ∃ L, M - e = L + 1 := ⟨M - e - 1, by omega⟩
  have hL1 : M - e - 1 = L := by omega
  rw [hL1, hL, ← sum_powersetCard_zero_mem L m₂ (fun T => f (S₁ ∪ shiftBy T e))]
  refine sum_congr rfl fun T _ => ?_
  have : e ∈ S₁ ∪ shiftBy T e ↔ 0 ∈ T := by
    rw [mem_union_shiftBy hA]; simp
  simp only [this]

end Auxiliary2574

end Z6

end

/-!
# Filtered finite coefficients: segment patterns

A pattern records the order of the breaks; the configurations of a pattern are its definite cut
positions, and the segment lengths add up to the clock minus the definite cuts. For each number of
seed vertices and of definite cuts the configurations of all patterns are counted by the binomial
coefficient.
-/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

/-- The break patterns: `C` a definite cut, `V` the seed vertex `0`, `W` the seed vertex `1`. -/
inductive Code
  | P0 | PC | PCC | PV | PVC | PCV | PVV | PWV
  deriving DecidableEq

instance : Fintype Code :=
  ⟨{.P0, .PC, .PCC, .PV, .PVC, .PCV, .PVV, .PWV}, by intro x; cases x <;> simp⟩

/-- The number of seed vertices. -/
def Code.i : Code → ℕ
  | .P0 | .PC | .PCC => 0
  | .PV | .PVC | .PCV => 1
  | .PVV | .PWV => 2

/-- The number of definite cuts. -/
def Code.d : Code → ℕ
  | .P0 | .PV | .PVV | .PWV => 0
  | .PC | .PVC | .PCV => 1
  | .PCC => 2

/-- The number of segments. -/
def Code.k (c : Code) : ℕ := c.i + c.d + 1

/-- Whether break `l` (after segment `l`) is a definite cut. -/
def Code.cut : Code → ℕ → ℕ
  | .PC, 0 => 1
  | .PCC, 0 => 1
  | .PCC, 1 => 1
  | .PVC, 1 => 1
  | .PCV, 0 => 1
  | _, _ => 0

/-- The break of each seed vertex. -/
def Code.vb : Code → ℕ → ℕ
  | .PCV, 0 => 1
  | .PVV, 1 => 1
  | .PWV, 0 => 1
  | _, _ => 0

/-- The configurations: positions of the definite cuts relative to the segment starts. -/
def Code.cfgs (c : Code) (N : ℕ) (p : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  match c with
  | .P0 | .PV => {(0, 0)}
  | .PC => range N ×ˢ {0}
  | .PCC => (range N ×ˢ range N).filter fun x => x.2 < N - x.1 - 1
  | .PVC => range (N - p 0) ×ˢ {0}
  | .PCV => (range N).filter (fun e => e < p 0) ×ˢ {0}
  | .PVV => if p 0 ≤ p 1 then {(0, 0)} else ∅
  | .PWV => if p 1 < p 0 then {(0, 0)} else ∅

/-- The segment lengths of a configuration. -/
def Code.len (c : Code) (N : ℕ) (p : ℕ → ℕ) (x : ℕ × ℕ) (l : ℕ) : ℕ :=
  match c, l with
  | .P0, _ => N
  | .PC, 0 => x.1
  | .PC, _ => N - x.1 - 1
  | .PCC, 0 => x.1
  | .PCC, 1 => x.2
  | .PCC, _ => N - x.1 - 1 - x.2 - 1
  | .PV, 0 => p 0
  | .PV, _ => N - p 0
  | .PVC, 0 => p 0
  | .PVC, 1 => x.1
  | .PVC, _ => N - p 0 - x.1 - 1
  | .PCV, 0 => x.1
  | .PCV, 1 => p 0 - x.1 - 1
  | .PCV, _ => N - p 0
  | .PVV, 0 => p 0
  | .PVV, 1 => p 1 - p 0
  | .PVV, _ => N - p 1
  | .PWV, 0 => p 1
  | .PWV, 1 => p 0 - p 1
  | .PWV, _ => N - p 0

/-- The sum over configurations of a product of segment functions. -/
noncomputable def Code.conf (c : Code) (N : ℕ) (p : ℕ → ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ c.cfgs N p, ∏ l ∈ range c.k, f l (c.len N p x l)

/-- Admissible vertex positions: on the chain. -/
def VAdm (N i : ℕ) (p : ℕ → ℕ) : Prop := ∀ s < i, p s ≤ N

/-- Segment lengths add up to the clock minus the definite cuts. -/
theorem Code.len_sum (c : Code) (N : ℕ) (p : ℕ → ℕ) (hp : VAdm N c.i p) (x : ℕ × ℕ)
    (hx : x ∈ c.cfgs N p) : ∑ l ∈ range c.k, c.len N p x l + c.d = N := by
  cases c <;>
    simp only [Code.k, Code.i, Code.d, Code.cfgs, Code.len, VAdm, sum_range_succ,
      sum_range_zero, zero_add, mem_singleton, mem_product, mem_filter, mem_range] at hp hx ⊢
  · rfl
  · omega
  · omega
  · have := hp 0 (by omega); omega
  · have := hp 0 (by omega); omega
  · have := hp 0 (by omega); omega
  · split_ifs at hx with h
    · have := hp 1 (by omega); omega
    · simp at hx
  · split_ifs at hx with h
    · have := hp 0 (by omega); omega
    · simp at hx

/-- The codes with a given number of seed vertices and definite cuts. -/
noncomputable def codesOf (i d : ℕ) : Finset Code := univ.filter fun c => c.i = i ∧ c.d = d

theorem sum_card_cfgs (i d : ℕ) (hid : i + d ≤ 2) (N : ℕ) (p : ℕ → ℕ) (hp : VAdm N i p) :
    ∑ c ∈ codesOf i d, ((c.cfgs N p).card : ℝ) = (N.choose d : ℝ) := by
  have hcodes : codesOf i d =
      if i = 0 ∧ d = 0 then {Code.P0} else if i = 0 ∧ d = 1 then {Code.PC}
      else if i = 0 ∧ d = 2 then {Code.PCC} else if i = 1 ∧ d = 0 then {Code.PV}
      else if i = 1 ∧ d = 1 then {Code.PVC, Code.PCV} else if i = 2 ∧ d = 0 then
        {Code.PVV, Code.PWV} else ∅ := by
    ext c
    simp only [codesOf, mem_filter, mem_univ, true_and]
    cases c <;> split_ifs <;> simp_all [Code.i, Code.d] <;> omega
  rw [hcodes]
  unfold VAdm at hp
  split_ifs with h1 h2 h3 h4 h5 h6
  · obtain ⟨rfl, rfl⟩ := h1; simp [Code.cfgs]
  · obtain ⟨rfl, rfl⟩ := h2; simp [Code.cfgs]
  · obtain ⟨rfl, rfl⟩ := h3
    simp only [sum_singleton, Code.cfgs]
    have : ((range N ×ˢ range N).filter fun x : ℕ × ℕ => x.2 < N - x.1 - 1) =
        ((range N).sigma (fun e => range (N - e - 1))).map
          ⟨fun x => (x.1, x.2), fun a b h => by
            simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩ := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_range, mem_map, mem_sigma]
      constructor
      · rintro ⟨⟨ha, _⟩, hb⟩; exact ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨⟨a', b'⟩, ⟨ha, hb⟩, h⟩
        have h1 : a' = a := congrArg Prod.fst h
        have h2 : b' = b := congrArg Prod.snd h
        subst h1 h2
        dsimp only at ha hb ⊢
        exact ⟨⟨ha, by omega⟩, by omega⟩
    rw [this, card_map, card_sigma]
    simp only [card_range]
    have h2 : ∑ e ∈ range N, (N - e - 1) = ∑ e ∈ range N, e := by
      rw [← sum_range_reflect]; exact sum_congr rfl fun e he => by
        have := mem_range.1 he; omega
    rw [h2, sum_range_id, Nat.choose_two_right]
  · obtain ⟨rfl, rfl⟩ := h4; simp [Code.cfgs]
  · obtain ⟨rfl, rfl⟩ := h5
    rw [sum_pair (by decide)]
    simp only [Code.cfgs, card_product, card_range, card_singleton, mul_one, Nat.choose_one_right]
    have hp0 := hp 0 (by omega)
    have : ((range N).filter fun e => e < p 0).card = p 0 := by
      rw [show (range N).filter (fun e => e < p 0) = range (p 0) by
        ext e; simp only [mem_filter, mem_range]; omega, card_range]
    rw [this]; push_cast [Nat.cast_sub hp0]; ring
  · obtain ⟨rfl, rfl⟩ := h6
    rw [sum_pair (by decide)]
    simp only [Code.cfgs]
    split_ifs <;> simp <;> omega
  · omega

end Auxiliary2574

end Z6

end
