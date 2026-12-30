module

public import Mathlib
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux5
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux4
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux3

/-!
# Filtered finite coefficients: pattern sums as decorated cycle sums

The cycle has rank `2 + d + Σ o`; the seed vertex at break `b` sits at the first piece of segment
`b + 1`, and the tested pieces sit at the odd positions `testPos`.
-/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

/-- The piece of a chain position, as in the closure-cycle identification. -/
def seedPosF (kk : ℕ) (hk : 0 < 2 * kk) (S : Finset ℕ) (t : ℕ) : Fin (2 * kk) :=
  ⟨((S.filter fun e => e < t).card + 1) % (2 * kk), Nat.mod_lt _ hk⟩

/-- The clock of a seed piece, as in the closure-cycle identification. -/
def seedGapsF (kk N : ℕ) (S : Finset ℕ) (p : Fin (2 * kk)) : ℕ :=
  if p.val = 0 then 0 else
    ((range N).filter fun e => e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card

theorem seedGapsF_eq (kk N : ℕ) (S : Finset ℕ) (p : Fin (2 * kk)) (r : ℕ) (hp : p.val = r + 1) :
    seedGapsF kk N S p = gapCnt N S r := by
  unfold seedGapsF gapCnt cntBelow
  rw [hp, itn (by omega)]
  congr 1

theorem Code.cut_sum (c : Code) : ∑ t ∈ range c.k, c.cut t = c.d := by
  cases c <;> simp [Code.k, Code.i, Code.d, Code.cut, sum_range_succ]

theorem Code.vb_lt (c : Code) (s : ℕ) (hs : s < c.i) : c.vb s + 1 < c.k := by
  cases c <;> simp only [Code.k, Code.i, Code.d, Code.vb] at hs ⊢ <;>
    interval_cases s <;> simp_all

theorem Code.off_mono (c : Code) (o : ℕ → ℕ) {l m : ℕ} (h : l ≤ m) : c.off o l ≤ c.off o m := by
  unfold Code.off
  exact sum_le_sum_of_subset (range_subset_range.2 h)

theorem Code.off_k (c : Code) (o : ℕ → ℕ) : c.off o c.k = c.total o := by
  unfold Code.off Code.total
  rw [sum_add_distrib, Code.cut_sum, add_comm]

theorem Code.off_succ (c : Code) (o : ℕ → ℕ) (l : ℕ) :
    c.off o (l + 1) = c.off o l + o l + c.cut l := by
  unfold Code.off; rw [sum_range_succ]; ring

theorem segFirst_eq_off (c : Code) (o : ℕ → ℕ) (l : ℕ) :
    segFirst o c.cut l = 1 + c.off o l := rfl

/-- The prescribed pieces of the seed vertices. -/
def Code.piv (c : Code) (o : ℕ → ℕ) (kk : ℕ) (hkk : 2 * kk = c.total o + 2) (s : Fin c.i) :
    Fin (2 * kk) :=
  ⟨c.off o (c.vb s + 1) + 1, by
    have := c.off_mono o (c.vb_lt s s.2).le
    rw [c.off_k] at this; omega⟩

theorem Code.cons_iff (c : Code) (o : ℕ → ℕ) (kk : ℕ) (hkk : 2 * kk = c.total o + 2)
    (p : ℕ → ℕ) (S : Finset ℕ) (hS : S.card = c.total o) :
    (∀ s : Fin c.i, seedPosF kk (by omega) S (p s) = c.piv o kk hkk s) ↔ c.cons o p S := by
  unfold Code.cons
  constructor
  · intro h s hs
    have := congrArg Fin.val (h ⟨s, hs⟩)
    simp only [seedPosF, Code.piv] at this
    have hle : (S.filter fun e => e < p s).card ≤ S.card := card_filter_le _ _
    rw [Nat.mod_eq_of_lt (by omega)] at this
    unfold cntBelow; omega
  · intro h s
    apply Fin.ext
    simp only [seedPosF, Code.piv]
    have hle : (S.filter fun e => e < p s).card ≤ S.card := card_filter_le _ _
    rw [Nat.mod_eq_of_lt (by omega)]
    have := h s s.2
    unfold cntBelow at this; omega

/-- The tested segments of a premise term, enumerated. -/
noncomputable def enumT {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) (t : Fin a.2.card) :
    Fin k := (a.2.equivFin.symm t).val

theorem enumT_mem {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) (t : Fin a.2.card) :
    enumT a t ∈ a.2 := (a.2.equivFin.symm t).2

theorem enumT_inj {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) :
    Function.Injective (enumT a) := by
  intro t t' h
  exact a.2.equivFin.symm.injective (Subtype.ext h)

/-- The cycle position of a tested piece. -/
noncomputable def tposN (c : Code) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (t : Fin a.2.card) : ℕ := testPos (ordOf a) c.cut (enumT a t).val

theorem ordOf_tested {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) (l : Fin k)
    (_hl : l ∈ a.2) : ordOf a l.val = (a.1 l).val := by
  simp [ordOf]

theorem off_tested_succ (c : Code) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (l : Fin c.k) (hl : l ∈ a.2) :
    c.off (ordOf a) l.val + (a.1 l).val ≤ c.off (ordOf a) (l.val + 1) := by
  rw [c.off_succ, ordOf_tested a l hl]; omega

theorem tposN_bounds (c : Code) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (t : Fin a.2.card) :
    1 + c.off (ordOf a) (enumT a t).val + 3 ≤ tposN c a t ∧
      tposN c a t ≤ 1 + c.off (ordOf a) (enumT a t).val + 4 ∧
      tposN c a t + 3 ≤ 1 + c.off (ordOf a) ((enumT a t).val + 1) ∧
      tposN c a t % 2 = 1 := by
  have h1 := testPos_ge (ordOf a) c.cut (enumT a t).val
  have h2 := testPos_le (ordOf a) c.cut (enumT a t).val
  have h3 := off_tested_succ c a (enumT a t) (enumT_mem a t)
  have h4 := h7 _ (enumT_mem a t)
  have h5 := testPos_odd (ordOf a) c.cut (enumT a t).val
  rw [segFirst_eq_off] at h1 h2
  unfold tposN
  refine ⟨h1, h2, by omega, h5⟩

theorem tposN_lt (c : Code) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2)
    (t : Fin a.2.card) : tposN c a t + 4 ≤ 2 * kk := by
  obtain ⟨-, h2, -, -⟩ := tposN_bounds c a h7 t
  have h3 := off_tested_succ c a (enumT a t) (enumT_mem a t)
  have h4 := h7 _ (enumT_mem a t)
  have h5 := c.off_mono (ordOf a) (show (enumT a t).val + 1 ≤ c.k from (enumT a t).isLt)
  rw [c.off_k] at h5
  omega

/-- The tested pieces as cycle positions. -/
noncomputable def tposF (c : Code) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2)
    (t : Fin a.2.card) : Fin (2 * kk) :=
  ⟨tposN c a t, by have := tposN_lt c a h7 kk hkk t; omega⟩

theorem prod_pf_eq (c : Code) (n z : ℝ) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2)
    (N : ℕ) (S : Finset ℕ) :
    ∏ l ∈ range c.k, (datOf c n z a l).pf N S (c.off (ordOf a) l) =
      ∏ t : Fin a.2.card, clockTest n z (seedGapsF kk N S (tposF c a h7 kk hkk t)) := by
  classical
  rw [← Fin.prod_univ_eq_prod_range (fun l => (datOf c n z a l).pf N S (c.off (ordOf a) l))]
  rw [← prod_subset (subset_univ a.2)]
  · rw [← prod_coe_sort a.2, ← Equiv.prod_comp a.2.equivFin.symm]
    refine prod_congr rfl fun t _ => ?_
    have hm := enumT_mem a t
    simp only [SegDatum.pf, pf, datOf, testedOf, Fin.eta]
    rw [itp (by simp)]
    rw [seedGapsF_eq kk N S _ (c.off (ordOf a) (enumT a t).val +
      testOff (segFirst (ordOf a) c.cut (enumT a t).val))]
    · rfl
    · simp only [tposF, tposN, testPos, segFirst_eq_off]; ring
  · intro l _ hl
    simp only [SegDatum.pf, pf, datOf, testedOf, l.isLt, dite_true, Fin.eta]
    rw [itn (by simpa using hl)]

theorem sside_eq_ident (c : Code) (n z : ℝ) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2)
    (N : ℕ) (p : ℕ → ℕ) :
    c.sside N p (datOf c n z a) = ∑ S ∈ (range N).powersetCard (2 * kk - 2),
      if (∀ s : Fin c.i, seedPosF kk (by omega) S (p s) = c.piv (ordOf a) kk hkk s) then
        ∏ t : Fin a.2.card, clockTest n z (seedGapsF kk N S (tposF c a h7 kk hkk t)) else 0 := by
  classical
  unfold Code.sside
  have ho : (fun l => (datOf c n z a l).o) = ordOf a := rfl
  rw [ho, show c.total (ordOf a) = 2 * kk - 2 by omega]
  refine sum_congr rfl fun S hS => ?_
  have hc := (mem_powersetCard.1 hS).2
  have hiff := c.cons_iff (ordOf a) kk hkk p S (by omega)
  by_cases h : c.cons (ordOf a) p S
  · rw [itp h, itp (hiff.2 h), prod_pf_eq c n z a h7 kk hkk N S]
  · rw [itn h, itn (fun h' => h (hiff.1 h'))]

/-- The side conditions of the terminal transfer for a tested pattern term. -/
theorem member_side (c : Code) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2) :
    let am : Fin (ContactGraph.cycle kk).n → ℕ := fun l =>
      (if l.val = 0 then 2 else 0) +
        (univ.filter fun s => (c.piv (ordOf a) kk hkk s).val = l.val).card
    ∃ pos : Fin a.2.card ↪ Fin (ContactGraph.cycle kk).n, (∀ t, (pos t).val = tposN c a t) ∧
      (∀ t, (ContactGraph.cycle kk).odd (pos t) = true ∧ am (pos t) = 0) ∧
      (∀ t e l, (ContactGraph.cycle kk).ends e = (pos t, l) ∨
        (ContactGraph.cycle kk).ends e = (l, pos t) → am l = 0) ∧
      (∀ t t', t ≠ t' → pos t' ≠ finRotate (2 * kk) (finRotate (2 * kk) (pos t))) := by
  intro am
  refine cycle_side_conditions kk c.i a.2.card (fun s => (c.piv (ordOf a) kk hkk s).val)
    (tposN c a) (fun t => (tposN_bounds c a h7 t).2.2.2)
    (fun t => by have := (tposN_bounds c a h7 t).1; omega)
    (fun t => tposN_lt c a h7 kk hkk t) ?_ ?_
  · intro t s
    obtain ⟨h1, h2, h3, -⟩ := tposN_bounds c a h7 t
    simp only [Code.piv]
    rcases le_or_gt (c.vb s + 1) (enumT a t).val with hb | hb
    · have := c.off_mono (ordOf a) hb; right; omega
    · have := c.off_mono (ordOf a) (show (enumT a t).val + 1 ≤ c.vb s + 1 by omega); left; omega
  · intro t t' htt
    have hne : (enumT a t).val ≠ (enumT a t').val := fun h => htt (enumT_inj a (Fin.ext h))
    obtain ⟨h1, h2, h3, -⟩ := tposN_bounds c a h7 t
    obtain ⟨h1', h2', h3', -⟩ := tposN_bounds c a h7 t'
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := c.off_mono (ordOf a) (show (enumT a t).val + 1 ≤ (enumT a t').val by omega)
      left; omega
    · have := c.off_mono (ordOf a) (show (enumT a t').val + 1 ≤ (enumT a t).val by omega)
      right; omega

theorem piv_pos (c : Code) (o : ℕ → ℕ) (kk : ℕ) (hkk : 2 * kk = c.total o + 2) (s : Fin c.i) :
    1 ≤ (c.piv o kk hkk s).val := by simp [Code.piv]

theorem Code.i_le (c : Code) : c.i ≤ 2 := by cases c <;> simp [Code.i]

end Auxiliary2574

end Z6

end

/-!
# Filtered finite coefficients: the tested terms as a family of cut-set sums

For two seed vertices with no cut between them the two orders give the same cut sets, and the term
is counted once, under the order `V, W`.
-/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

theorem cntBelow_mono (S : Finset ℕ) {t t' : ℕ} (h : t ≤ t') : cntBelow S t ≤ cntBelow S t' := by
  unfold cntBelow
  exact card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩

/-- Canonical terms: two seed vertices in the order `W, V` need a cut between them. -/
def Canon {κ : ℕ} (c : Code) (a : (Fin c.k → Fin κ) × Finset (Fin c.k)) : Prop :=
  c = .PWV → ordOf a 1 ≠ 0

instance {κ : ℕ} (c : Code) (a : (Fin c.k → Fin κ) × Finset (Fin c.k)) : Decidable (Canon c a) :=
  by unfold Canon; infer_instance

theorem datOf_PVV_PWV (n z : ℝ) {κ : ℕ} (a : (Fin 3 → Fin κ) × Finset (Fin 3)) :
    datOf .PVV n z (κ := κ) a = datOf .PWV n z (κ := κ) a := by
  funext l
  simp only [datOf]
  congr 3

/-- The two orders of two seed vertices. -/
theorem two_vertex_canon (n z : ℝ) {κ : ℕ} (a : (Fin 3 → Fin κ) × Finset (Fin 3)) (N : ℕ)
    (p : ℕ → ℕ) (hp : VAdm N 2 p) (hD : ∀ l, (datOf .PVV n z (κ := κ) a l).Adm) :
    Code.PVV.conf N p (fun l M => (datOf .PVV n z (κ := κ) a l).blk M) +
      Code.PWV.conf N p (fun l M => (datOf .PWV n z (κ := κ) a l).blk M) =
    Code.PVV.sside N p (datOf .PVV n z (κ := κ) a) +
      (if ordOf a 1 = 0 then 0 else Code.PWV.sside N p (datOf .PWV n z (κ := κ) a)) := by
  classical
  have hD' : ∀ l, (datOf .PWV n z (κ := κ) a l).Adm := by
    rw [← datOf_PVV_PWV]; exact hD
  rcases le_or_gt (p 0) (p 1) with h01 | h10
  · have hc : Code.PWV.conf N p (fun l M => (datOf .PWV n z (κ := κ) a l).blk M) = 0 := by
      simp [Code.conf, Code.cfgs, not_lt.2 h01]
    rw [hc, add_zero, Code.sside_eq_conf .PVV N p _ hD hp (fun _ => h01) (fun h => by cases h)]
    split_ifs with ho
    · rw [add_zero]
    · have : Code.PWV.sside N p (datOf .PWV n z (κ := κ) a) = 0 := by
        unfold Code.sside
        refine sum_eq_zero fun S _ => itn ?_
        intro h
        have h1 := h 0 (by simp [Code.i])
        have h2 := h 1 (by simp [Code.i])
        have := cntBelow_mono S h01
        simp only [Code.vb, Code.off, Code.cut, sum_range_succ, sum_range_zero, zero_add,
          add_zero] at h1 h2
        have ho' : ordOf a 1 = (datOf .PWV n z (κ := κ) a 1).o := rfl
        omega
      rw [this, add_zero]
  · have hc : Code.PVV.conf N p (fun l M => (datOf .PVV n z (κ := κ) a l).blk M) = 0 := by
      simp [Code.conf, Code.cfgs, not_le.2 h10]
    rw [hc, zero_add, ← Code.sside_eq_conf .PWV N p _ hD' hp (fun h => by cases h) (fun _ => h10)]
    split_ifs with ho
    · rw [add_zero, datOf_PVV_PWV]
      unfold Code.sside
      refine sum_congr ?_ fun S _ => ?_
      · rfl
      · congr 1
        simp only [Code.cons, forall_lt_two', Code.vb, Code.off, Code.cut, Code.i, sum_range_succ,
          sum_range_zero, zero_add, add_zero]
        have ho' : (datOf .PWV n z (κ := κ) a 1).o = 0 := ho
        rw [ho', add_zero]
    · have : Code.PVV.sside N p (datOf .PVV n z (κ := κ) a) = 0 := by
        unfold Code.sside
        refine sum_eq_zero fun S _ => itn ?_
        intro h
        have h1 := h 0 (by simp [Code.i])
        have h2 := h 1 (by simp [Code.i])
        have := cntBelow_mono S h10.le
        simp only [Code.vb, Code.off, Code.cut, sum_range_succ, sum_range_zero, zero_add,
          add_zero] at h1 h2
        have ho' : ordOf a 1 = (datOf .PVV n z (κ := κ) a 1).o := rfl
        omega
      rw [this, zero_add]

end Auxiliary2574

end Z6

end

/-! # Filtered finite coefficients: the pointwise expansion over the family -/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

/-- The codes with `i` seed vertices and at most `j` definite cuts. -/
noncomputable def codesUp (i j : ℕ) : Finset Code := univ.filter fun c => c.i = i ∧ c.d ≤ j

theorem sum_codesOf (i j : ℕ) (F : Code → ℝ) :
    ∑ d ∈ range (j + 1), ∑ c ∈ codesOf i d, F c = ∑ c ∈ codesUp i j, F c := by
  classical
  unfold codesOf codesUp
  rw [← sum_biUnion]
  · congr 1
    ext c
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨c.d, by omega, h1, rfl⟩
  · intro d _ d' _ hdd'
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro c _ h1 h2
    exact hdd' (h1.2.symm.trans h2.2)

theorem codesUp_two (j : ℕ) (hj : j = 0) : codesUp 2 j = {Code.PVV, Code.PWV} := by
  subst hj
  ext c
  simp only [codesUp, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  cases c <;> simp [Code.i, Code.d]

theorem PVV_PWV_not_mem (i j : ℕ) (hi : i ≠ 2) (c : Code) (hc : c ∈ codesUp i j) :
    c ≠ .PVV ∧ c ≠ .PWV := by
  simp only [codesUp, mem_filter, mem_univ, true_and] at hc
  constructor <;> rintro rfl <;> simp [Code.i] at hc <;> omega

/-- The tested terms written as cut-set sums of the canonical family. -/
theorem tested_rearrange (n z : ℝ) {κ : ℕ} (i j : ℕ) (hij : i + j ≤ 2)
    (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k)))
    (w : (c : Code) → (Fin c.k → Fin κ) × Finset (Fin c.k) → ℝ)
    (hw : ∀ a : (Fin 3 → Fin κ) × Finset (Fin 3), w .PVV a = w .PWV a)
    (hadm : ∀ (c : Code) (a : (Fin c.k → Fin κ) × Finset (Fin c.k)), a ∈ Tg c.i c.d c.k →
      ∀ l, (datOf c n z a l).Adm)
    (N : ℕ) (p : ℕ → ℕ) (hp : VAdm N i p) :
    ∑ c ∈ codesUp i j, ∑ a ∈ (Tg c.i c.d c.k).filter (fun a => a.2.Nonempty),
        w c a * c.conf N p (fun l M => (datOf c n z a l).blk M) =
      ∑ c ∈ codesUp i j, ∑ a ∈ (Tg c.i c.d c.k).filter (fun a => a.2.Nonempty ∧ Canon c a),
        w c a * c.sside N p (datOf c n z a) := by
  classical
  by_cases hi : i = 2
  · subst hi
    have hj : j = 0 := by omega
    rw [codesUp_two j hj, sum_pair (by decide), sum_pair (by decide)]
    have hcan1 : ∀ a : (Fin Code.PVV.k → Fin κ) × Finset (Fin Code.PVV.k), Canon Code.PVV a :=
      fun a h => by cases h
    simp only [hcan1, and_true]
    show ∑ a ∈ (Tg 2 0 3).filter (fun a => a.2.Nonempty),
        w .PVV a * Code.PVV.conf N p (fun l M => (datOf .PVV n z a l).blk M) +
      ∑ a ∈ (Tg 2 0 3).filter (fun a => a.2.Nonempty),
        w .PWV a * Code.PWV.conf N p (fun l M => (datOf .PWV n z a l).blk M) =
      ∑ a ∈ (Tg 2 0 3).filter (fun a => a.2.Nonempty),
        w .PVV a * Code.PVV.sside N p (datOf .PVV n z a) +
      ∑ a ∈ (Tg 2 0 3).filter (fun a => a.2.Nonempty ∧ Canon .PWV a),
        w .PWV a * Code.PWV.sside N p (datOf .PWV n z a)
    have e2 : ∑ a ∈ (Tg 2 0 3).filter (fun a => a.2.Nonempty ∧ Canon .PWV a),
        w .PWV a * Code.PWV.sside N p (datOf .PWV n z a) =
        ∑ a ∈ (Tg 2 0 3).filter (fun a => a.2.Nonempty),
          (if ordOf a 1 ≠ 0 then w .PWV a * Code.PWV.sside N p (datOf .PWV n z a) else 0) := by
      rw [← sum_filter, filter_filter]
      rfl
    rw [e2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have hmem : a ∈ Tg 2 0 3 := (mem_filter.1 ha).1
    rw [← hw a, ← mul_add, two_vertex_canon n z a N p hp (hadm .PVV a hmem)]
    by_cases ho : ordOf a 1 = 0
    · rw [itp ho, itn (not_not.2 ho)]; ring
    · rw [itn ho, itp ho]; ring
  · refine sum_congr rfl fun c hc => ?_
    obtain ⟨h1, h2⟩ := PVV_PWV_not_mem i j hi c hc
    have hci : c.i = i := (mem_filter.1 hc).2.1
    have hcan : ∀ a : (Fin c.k → Fin κ) × Finset (Fin c.k), Canon c a := fun _ h => absurd h h2
    simp only [hcan, and_true]
    refine sum_congr rfl fun a ha => ?_
    rw [c.sside_eq_conf N p _ (hadm c a (mem_filter.1 ha).1) (hci ▸ hp) (fun h => absurd h h1)
      (fun h => absurd h h2)]

end Auxiliary2574

end Z6

end

/-! # Filtered finite coefficients: the family and the resolvent coefficients by patterns -/

@[expose] public section

open Finset Polynomial
open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Topology

namespace Z6

namespace Auxiliary2574

/-- A family member: a pattern and a premise term on its segments. -/
abbrev Mem (κ : ℕ) := Σ c : Code, (Fin c.k → Fin κ) × Finset (Fin c.k)

/-- The canonical tested members. -/
noncomputable def Fam {κ : ℕ} (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k)))
    (i j : ℕ) : Finset (Mem κ) :=
  (codesUp i j).sigma fun c => (Tg c.i c.d c.k).filter fun a => a.2.Nonempty ∧ Canon c a

/-- The untested members. -/
noncomputable def Unt {κ : ℕ} (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k)))
    (i j : ℕ) : Finset (Mem κ) :=
  (codesUp i j).sigma fun c => (Tg c.i c.d c.k).filter fun a => ¬ a.2.Nonempty

/-- The total segment order of a premise term. -/
def osum {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) : ℕ := ∑ l, (a.1 l).val

/-- The polynomial of a premise term, `(1 - z/n)^d ∏ (-z)^o`. -/
noncomputable def polyR (n : ℝ) (d : ℕ) {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) :
    Polynomial ℝ :=
  (1 - Polynomial.C n⁻¹ * X) ^ d * ∏ l, (-X) ^ (a.1 l).val

theorem polyR_eval (n : ℝ) (d : ℕ) {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) (z : ℝ) :
    (polyR n d a).eval z = (1 - z / n) ^ d * ∏ l, (-z) ^ (a.1 l).val := by
  simp only [polyR, eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X, eval_prod, eval_neg]
  ring

theorem polyR_natDegree (n : ℝ) (d : ℕ) {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) :
    (polyR n d a).natDegree ≤ d + osum a := by
  unfold polyR osum
  refine (natDegree_mul_le).trans (add_le_add ?_ ?_)
  · refine natDegree_pow_le.trans ?_
    have : (1 - Polynomial.C n⁻¹ * X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    calc d * (1 - Polynomial.C n⁻¹ * X : Polynomial ℝ).natDegree ≤ d * 1 := Nat.mul_le_mul_left _ this
      _ = d := mul_one d
  · refine (natDegree_prod_le _ _).trans (sum_le_sum fun l _ => ?_)
    refine natDegree_pow_le.trans ?_
    rw [natDegree_neg, natDegree_X, mul_one]

/-- The scalar coefficient of a pattern with `d` definite cuts. -/
noncomputable def scal (n : ℝ) (i j d : ℕ) : ℝ :=
  stir j d * n ^ d / (n ^ j * ((i.factorial : ℝ) * (j.factorial : ℝ)))

theorem scal_nonneg (n : ℝ) (hn : 0 ≤ n) (i j d : ℕ) : 0 ≤ scal n i j d := by
  unfold scal
  have := stir_nonneg j d
  positivity

theorem scal_le (n : ℝ) (hn : 1 ≤ n) (i j d : ℕ) (hd : d ≤ j) : scal n i j d ≤ 2 := by
  unfold scal
  have h0 : (0 : ℝ) < n := by linarith
  have hf : (1 : ℝ) ≤ (i.factorial : ℝ) * (j.factorial : ℝ) := by
    have h1 : (1 : ℝ) ≤ i.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i)
    have h2 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
    nlinarith
  have hpow : n ^ d ≤ n ^ j := pow_le_pow_right₀ hn hd
  have hs := stir_le j d
  have hs0 := stir_nonneg j d
  rw [div_le_iff₀ (by positivity)]
  calc stir j d * n ^ d ≤ 2 * n ^ j := by
        have : 0 ≤ n ^ d := by positivity
        nlinarith
    _ ≤ 2 * (n ^ j * ((i.factorial : ℝ) * (j.factorial : ℝ))) := by
        have : 0 ≤ n ^ j := by positivity
        nlinarith

/-- The vertex marks of a member: one mark per seed vertex, doubled on a common piece. -/
noncomputable def vmark {κ : ℕ} (x : Mem κ) (r : ℝ) : ℝ :=
  if x.1.i = 2 ∧ ordOf x.2 1 = 0 then clockMarkWeight 2 r else r ^ x.1.i

theorem sum_codesUp (i j : ℕ) (F : Code → ℝ) :
    ∑ c ∈ codesUp i j, F c =
      (if Code.P0.i = i ∧ Code.P0.d ≤ j then F .P0 else 0) +
      (if Code.PC.i = i ∧ Code.PC.d ≤ j then F .PC else 0) +
      (if Code.PCC.i = i ∧ Code.PCC.d ≤ j then F .PCC else 0) +
      (if Code.PV.i = i ∧ Code.PV.d ≤ j then F .PV else 0) +
      (if Code.PVC.i = i ∧ Code.PVC.d ≤ j then F .PVC else 0) +
      (if Code.PCV.i = i ∧ Code.PCV.d ≤ j then F .PCV else 0) +
      (if Code.PVV.i = i ∧ Code.PVV.d ≤ j then F .PVV else 0) +
      (if Code.PWV.i = i ∧ Code.PWV.d ≤ j then F .PWV else 0) := by
  unfold codesUp
  rw [sum_filter]
  show ∑ c ∈ ({.P0, .PC, .PCC, .PV, .PVC, .PCV, .PVV, .PWV} : Finset Code), _ = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ring

/-- The resolvent coefficients as sums over the patterns. The second term for two seed vertices is the
difference between the doubled mark and two single marks. -/
theorem code_identity (n r x : ℝ) (hn : 1 ≤ n) (i j : ℕ) (hij : i + j ≤ 2) :
    r ^ 2 * clockMarkWeight 2 r * resCoeff n r x i j =
      ∑ c ∈ codesUp i j, scal n i j c.d * (r ^ (2 + c.d + c.i) * clockMarkWeight 2 r) *
        ((1 - x / n) ^ c.d * ((1 + x * r)⁻¹) ^ c.k) +
      (if i = 2 then 1 / 2 * (r ^ 3 * clockMarkWeight 2 r) * ((1 + x * r)⁻¹) ^ 2 else 0) := by
  have hn0 : n ≠ 0 := by positivity
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  rw [sum_codesUp]
  dsimp only [resCoeff]
  generalize (1 + x * r)⁻¹ = K
  generalize clockMarkWeight 2 r = w
  interval_cases i <;> interval_cases j <;> (try omega) <;>
    simp [scal, stir, Code.i, Code.d, Code.k] <;> field_simp <;> ring

end Auxiliary2574

end Z6

end
