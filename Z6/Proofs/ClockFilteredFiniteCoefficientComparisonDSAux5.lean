module

public import Mathlib
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux4
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux3

/-!
# Filtered finite coefficients: cut sets of a segmented chain

Each segment carries a factor of the clock of one interior piece (tested) or no factor.
-/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

theorem itp {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem itn {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- The factor of a segment whose interior piece `h` past rank `r` is tested by `g`. -/
noncomputable def pf (t : Bool) (g : ℕ → ℝ) (h M : ℕ) (S : Finset ℕ) (r : ℕ) : ℝ :=
  if t then g (gapCnt M S (r + h)) else 1

/-- The sum over the cuts of one segment of length `M`. -/
noncomputable def blk (o : ℕ) (t : Bool) (g : ℕ → ℝ) (h M : ℕ) : ℝ :=
  ∑ E ∈ (range M).powersetCard o, pf t g h M E 0

theorem pf_left (t : Bool) (g : ℕ → ℝ) (h M s : ℕ) (S₁ T : Finset ℕ) (hS : S₁ ⊆ range s)
    (hs : s ≤ M) (hh : t = true → h < S₁.card) :
    pf t g h M (S₁ ∪ shiftBy T s) 0 = pf t g h s S₁ 0 := by
  unfold pf
  cases t
  · rfl
  · simp only [ite_true, zero_add]
    rw [gapCnt_union_left M s S₁ T hS hs h (hh rfl)]

theorem pf_right (t : Bool) (g : ℕ → ℝ) (h M s : ℕ) (S₁ T : Finset ℕ) (hS : S₁ ⊆ range s)
    (hs : s ≤ M) (r : ℕ) (hr : S₁.card ≤ r) (hh : t = true → 1 ≤ h) :
    pf t g h M (S₁ ∪ shiftBy T s) r = pf t g h (M - s) T (r - S₁.card) := by
  unfold pf
  cases t
  · rfl
  · simp only [ite_true]
    have := hh rfl
    rw [gapCnt_union_right M s S₁ T hS hs (r + h) (by omega)]
    congr 2; omega

theorem pf_ins (t : Bool) (g : ℕ → ℝ) (h L : ℕ) (S₂ : Finset ℕ) (r : ℕ) :
    pf t g h (L + 1) (insert 0 (shiftBy S₂ 1)) (r + 1) = pf t g h L S₂ r := by
  unfold pf
  cases t
  · rfl
  · simp only [ite_true]
    rw [show r + 1 + h = (r + h) + 1 by omega, gapCnt_insert_zero]

/-- Peeling the first segment at a seed vertex. -/
theorem peel_vertex (M p o m : ℕ) (hp : p ≤ M) (F : Finset ℕ → ℝ) (φ Rest : Finset ℕ → ℝ)
    (hF : ∀ E ∈ (range p).powersetCard o, ∀ T ∈ (range (M - p)).powersetCard m,
      F (E ∪ shiftBy T p) = φ E * Rest T) :
    ∑ S ∈ (range M).powersetCard (o + m), (if cntBelow S p = o then F S else 0) =
      (∑ E ∈ (range p).powersetCard o, φ E) * ∑ T ∈ (range (M - p)).powersetCard m, Rest T := by
  rw [sum_split_vertex M p o m hp, sum_mul_sum]
  exact sum_congr rfl fun E hE => sum_congr rfl fun T hT => hF E hE T hT

/-- Peeling the first segment at a definite cut. -/
theorem peel_cut (M o m : ℕ) (F : Finset ℕ → ℝ) (φ : ℕ → Finset ℕ → ℝ)
    (Rest : ℕ → Finset ℕ → ℝ)
    (hF : ∀ e ∈ range M, ∀ E ∈ (range e).powersetCard o,
      ∀ S₂ ∈ (range (M - e - 1)).powersetCard m,
      F (E ∪ shiftBy (insert 0 (shiftBy S₂ 1)) e) = φ e E * Rest e S₂) :
    ∑ S ∈ (range M).powersetCard (o + (m + 1)), F S =
      ∑ e ∈ range M, (∑ E ∈ (range e).powersetCard o, φ e E) *
        ∑ S₂ ∈ (range (M - e - 1)).powersetCard m, Rest e S₂ := by
  rw [sum_split_cut M o m]
  refine sum_congr rfl fun e he => ?_
  rw [sum_mul_sum]
  exact sum_congr rfl fun E hE => sum_congr rfl fun T hT => hF e he E hE T hT

theorem card_of_mem_pc {M o : ℕ} {E : Finset ℕ} (hE : E ∈ (range M).powersetCard o) :
    E ⊆ range M ∧ E.card = o := mem_powersetCard.1 hE

/-- Datum of one segment: its number of cuts, whether it is tested, the test and the offset. -/
structure SegDatum where
  o : ℕ
  t : Bool
  g : ℕ → ℝ
  h : ℕ

/-- Admissible: a tested segment has its tested piece strictly inside. -/
def SegDatum.Adm (D : SegDatum) : Prop := D.t = true → 1 ≤ D.h ∧ D.h < D.o

/-- The factor of a segment datum on a global cut set, past rank `r`. -/
noncomputable def SegDatum.pf (D : SegDatum) (M : ℕ) (S : Finset ℕ) (r : ℕ) : ℝ :=
  Auxiliary2574.pf D.t D.g D.h M S r

/-- The segment sum of a segment datum. -/
noncomputable def SegDatum.blk (D : SegDatum) (M : ℕ) : ℝ := Auxiliary2574.blk D.o D.t D.g D.h M

/-- One segment. -/
theorem shape_one (D : SegDatum) (N : ℕ) :
    ∑ S ∈ (range N).powersetCard D.o, D.pf N S 0 = D.blk N := by
  unfold SegDatum.blk SegDatum.pf blk; rfl

theorem pf_vert (D : SegDatum) (hD : D.Adm) (N p : ℕ) (hp : p ≤ N) (E T : Finset ℕ)
    (hE : E ⊆ range p) (r : ℕ) (hr : E.card ≤ r) :
    D.pf N (E ∪ shiftBy T p) r = D.pf (N - p) T (r - E.card) :=
  pf_right D.t D.g D.h N p E T hE hp r hr (fun ht => (hD ht).1)

theorem pf_cut (D : SegDatum) (hD : D.Adm) (N e : ℕ) (he : e < N) (E S₂ : Finset ℕ)
    (hE : E ⊆ range e) (r : ℕ) (hr : E.card + 1 ≤ r) :
    D.pf N (E ∪ shiftBy (insert 0 (shiftBy S₂ 1)) e) r = D.pf (N - e - 1) S₂ (r - E.card - 1) := by
  rw [pf_vert D hD N e he.le E _ hE r (by omega)]
  have h1 : N - e = (N - e - 1) + 1 := by omega
  have h2 : r - E.card = (r - E.card - 1) + 1 := by omega
  rw [h1, h2]
  exact pf_ins D.t D.g D.h _ S₂ _

theorem pf_first (D : SegDatum) (hD : D.Adm) (N s : ℕ) (hs : s ≤ N) (E T : Finset ℕ)
    (hE : E ⊆ range s) (hEc : E.card = D.o) : D.pf N (E ∪ shiftBy T s) 0 = D.pf s E 0 :=
  pf_left D.t D.g D.h N s E T hE hs (fun ht => hEc ▸ (hD ht).2)

theorem cnt_cut (E S₂ : Finset ℕ) (e t : ℕ) (hE : E ⊆ range e) :
    cntBelow (E ∪ shiftBy (insert 0 (shiftBy S₂ 1)) e) t =
      if t ≤ e then cntBelow E t else E.card + 1 + cntBelow S₂ (t - e - 1) := by
  rw [cntBelow_union _ _ _ _ hE]
  split_ifs with h
  · rfl
  · have : cntBelow (insert 0 (shiftBy S₂ 1)) (t - e) = 1 + cntBelow S₂ (t - e - 1) := by
      unfold cntBelow
      rw [filter_insert, itp (show 0 < t - e by omega), card_insert_of_notMem (by simp [mem_shiftBy])]
      have := cntBelow_shiftBy S₂ 1 (t - e); unfold cntBelow at this; rw [this, add_comm]
    rw [this]; ring

theorem cntBelow_of_le_card (E : Finset ℕ) (e t : ℕ) (hE : E ⊆ range e) (ht : e ≤ t) :
    cntBelow E t = E.card := by
  unfold cntBelow; rw [filter_true_of_mem]; intro x hx; have := mem_range.1 (hE hx); omega

/-- One definite cut. -/
theorem pattern_C (D0 D1 : SegDatum) (hD0 : D0.Adm) (hD1 : D1.Adm) (N : ℕ) :
    ∑ S ∈ (range N).powersetCard (D0.o + (D1.o + 1)), D0.pf N S 0 * D1.pf N S (D0.o + 1) =
      ∑ e ∈ range N, D0.blk e * D1.blk (N - e - 1) := by
  refine peel_cut N D0.o D1.o _ (fun e E => D0.pf e E 0) (fun e S₂ => D1.pf (N - e - 1) S₂ 0) ?_
  intro e he E hE S₂ _
  have hEe := card_of_mem_pc hE
  rw [pf_first D0 hD0 N e (mem_range.1 he).le E _ hEe.1 hEe.2,
    pf_cut D1 hD1 N e (mem_range.1 he) E S₂ hEe.1 _ (by omega)]
  congr 2; omega

/-- Two definite cuts. -/
theorem pattern_CC (D0 D1 D2 : SegDatum) (hD0 : D0.Adm) (hD1 : D1.Adm) (hD2 : D2.Adm) (N : ℕ) :
    ∑ S ∈ (range N).powersetCard (D0.o + ((D1.o + (D2.o + 1)) + 1)),
      D0.pf N S 0 * (D1.pf N S (D0.o + 1) * D2.pf N S (D0.o + 1 + D1.o + 1)) =
      ∑ e ∈ range N, D0.blk e * ∑ e' ∈ range (N - e - 1), D1.blk e' *
        D2.blk (N - e - 1 - e' - 1) := by
  refine peel_cut N D0.o (D1.o + (D2.o + 1)) _ (fun e E => D0.pf e E 0)
    (fun e S₂ => D1.pf (N - e - 1) S₂ 0 * D2.pf (N - e - 1) S₂ (D1.o + 1)) ?_ |>.trans ?_
  · intro e he E hE S₂ _
    have hEe := card_of_mem_pc hE
    rw [pf_first D0 hD0 N e (mem_range.1 he).le E _ hEe.1 hEe.2,
      pf_cut D1 hD1 N e (mem_range.1 he) E S₂ hEe.1 _ (by omega),
      pf_cut D2 hD2 N e (mem_range.1 he) E S₂ hEe.1 _ (by omega)]
    congr 3 <;> omega
  · refine sum_congr rfl fun e _ => ?_
    rw [shape_one, pattern_C D1 D2 hD1 hD2 (N - e - 1)]

/-- One seed vertex. -/
theorem pattern_V (D0 D1 : SegDatum) (hD0 : D0.Adm) (hD1 : D1.Adm) (N p : ℕ) (hp : p ≤ N) :
    ∑ S ∈ (range N).powersetCard (D0.o + D1.o),
      (if cntBelow S p = D0.o then D0.pf N S 0 * D1.pf N S D0.o else 0) =
      D0.blk p * D1.blk (N - p) := by
  refine peel_vertex N p D0.o D1.o hp _ (fun E => D0.pf p E 0) (fun T => D1.pf (N - p) T 0) ?_
  intro E hE T _
  have hEe := card_of_mem_pc hE
  rw [pf_first D0 hD0 N p hp E T hEe.1 hEe.2, pf_vert D1 hD1 N p hp E T hEe.1 _ (by omega)]
  congr 2; omega

/-- A seed vertex, then a definite cut. -/
theorem pattern_VC (D0 D1 D2 : SegDatum) (hD0 : D0.Adm) (hD1 : D1.Adm) (hD2 : D2.Adm)
    (N p : ℕ) (hp : p ≤ N) :
    ∑ S ∈ (range N).powersetCard (D0.o + (D1.o + (D2.o + 1))),
      (if cntBelow S p = D0.o then
        D0.pf N S 0 * (D1.pf N S D0.o * D2.pf N S (D0.o + D1.o + 1)) else 0) =
      D0.blk p * ∑ e ∈ range (N - p), D1.blk e * D2.blk (N - p - e - 1) := by
  refine (peel_vertex N p D0.o (D1.o + (D2.o + 1)) hp _ (fun E => D0.pf p E 0)
    (fun T => D1.pf (N - p) T 0 * D2.pf (N - p) T (D1.o + 1)) ?_).trans ?_
  · intro E hE T _
    have hEe := card_of_mem_pc hE
    rw [pf_first D0 hD0 N p hp E T hEe.1 hEe.2, pf_vert D1 hD1 N p hp E T hEe.1 _ (by omega),
      pf_vert D2 hD2 N p hp E T hEe.1 _ (by omega)]
    congr 3 <;> omega
  · rw [shape_one, pattern_C D1 D2 hD1 hD2 (N - p)]

/-- A definite cut, then a seed vertex. -/
theorem pattern_CV (D0 D1 D2 : SegDatum) (hD0 : D0.Adm) (hD1 : D1.Adm) (hD2 : D2.Adm)
    (N p : ℕ) (hp : p ≤ N) :
    ∑ S ∈ (range N).powersetCard (D0.o + ((D1.o + D2.o) + 1)),
      (if cntBelow S p = D0.o + 1 + D1.o then
        D0.pf N S 0 * (D1.pf N S (D0.o + 1) * D2.pf N S (D0.o + 1 + D1.o)) else 0) =
      ∑ e ∈ range N, (if e < p then D0.blk e * (D1.blk (p - e - 1) * D2.blk (N - p)) else 0) := by
  refine (peel_cut N D0.o (D1.o + D2.o) _ (fun e E => D0.pf e E 0)
    (fun e S₂ => if e < p ∧ cntBelow S₂ (p - e - 1) = D1.o then
      D1.pf (N - e - 1) S₂ 0 * D2.pf (N - e - 1) S₂ D1.o else 0) ?_).trans ?_
  · intro e he E hE S₂ _
    have hEe := card_of_mem_pc hE
    have heN := mem_range.1 he
    rw [cnt_cut E S₂ e p hEe.1]
    by_cases hep : e < p
    · rw [itn (show ¬ p ≤ e by omega)]
      by_cases hc : cntBelow S₂ (p - e - 1) = D1.o
      · rw [itp (show E.card + 1 + cntBelow S₂ (p - e - 1) = D0.o + 1 + D1.o by omega),
          itp ⟨hep, hc⟩, pf_first D0 hD0 N e heN.le E _ hEe.1 hEe.2,
          pf_cut D1 hD1 N e heN E S₂ hEe.1 _ (by omega),
          pf_cut D2 hD2 N e heN E S₂ hEe.1 _ (by omega)]
        congr 3 <;> omega
      · rw [itn (show ¬ E.card + 1 + cntBelow S₂ (p - e - 1) = D0.o + 1 + D1.o by omega),
          itn (fun h => hc h.2), mul_zero]
    · have hle : p ≤ e := by omega
      have := cntBelow_le_card E p
      rw [itp hle, itn (show ¬ cntBelow E p = D0.o + 1 + D1.o by omega),
        itn (fun h : e < p ∧ _ => hep h.1), mul_zero]
  · refine sum_congr rfl fun e he => ?_
    by_cases hep : e < p
    · rw [itp hep]
      congr 1
      have hq : p - e - 1 ≤ N - e - 1 := by omega
      have := pattern_V D1 D2 hD1 hD2 (N - e - 1) (p - e - 1) hq
      rw [show N - e - 1 - (p - e - 1) = N - p by omega] at this
      rw [← this]
      exact sum_congr rfl fun S₂ _ => by simp only [hep, true_and]
    · rw [itn hep]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun S₂ _ => ?_)
      rw [itn (fun h => hep h.1)]

/-- Two seed vertices in order. -/
theorem pattern_VV (D0 D1 D2 : SegDatum) (hD0 : D0.Adm) (hD1 : D1.Adm) (hD2 : D2.Adm)
    (N p0 p1 : ℕ) (h01 : p0 ≤ p1) (hp : p1 ≤ N) :
    ∑ S ∈ (range N).powersetCard (D0.o + (D1.o + D2.o)),
      (if cntBelow S p0 = D0.o ∧ cntBelow S p1 = D0.o + D1.o then
        D0.pf N S 0 * (D1.pf N S D0.o * D2.pf N S (D0.o + D1.o)) else 0) =
      D0.blk p0 * (D1.blk (p1 - p0) * D2.blk (N - p1)) := by
  have hsplit : ∀ S : Finset ℕ, (if cntBelow S p0 = D0.o ∧ cntBelow S p1 = D0.o + D1.o then
      D0.pf N S 0 * (D1.pf N S D0.o * D2.pf N S (D0.o + D1.o)) else 0) =
      if cntBelow S p0 = D0.o then (if cntBelow S p1 = D0.o + D1.o then
        D0.pf N S 0 * (D1.pf N S D0.o * D2.pf N S (D0.o + D1.o)) else 0) else 0 := by
    intro S
    by_cases h1 : cntBelow S p0 = D0.o <;> by_cases h2 : cntBelow S p1 = D0.o + D1.o <;>
      simp [h1, h2]
  simp only [hsplit]
  refine (peel_vertex N p0 D0.o (D1.o + D2.o) (h01.trans hp) _ (fun E => D0.pf p0 E 0)
    (fun T => if cntBelow T (p1 - p0) = D1.o then
      D1.pf (N - p0) T 0 * D2.pf (N - p0) T D1.o else 0) ?_).trans ?_
  · intro E hE T _
    have hEe := card_of_mem_pc hE
    have hcnt : cntBelow (E ∪ shiftBy T p0) p1 = D0.o + cntBelow T (p1 - p0) := by
      rw [cntBelow_union _ _ _ _ hEe.1]
      split_ifs with h
      · have : p1 = p0 := le_antisymm h h01
        subst this
        rw [cntBelow_of_le_card E p1 p1 hEe.1 le_rfl, hEe.2, Nat.sub_self]; simp [cntBelow]
      · rw [hEe.2]
    rw [hcnt]
    by_cases hc : cntBelow T (p1 - p0) = D1.o
    · rw [itp (by omega), itp hc, pf_first D0 hD0 N p0 (h01.trans hp) E T hEe.1 hEe.2,
        pf_vert D1 hD1 N p0 (h01.trans hp) E T hEe.1 _ (by omega),
        pf_vert D2 hD2 N p0 (h01.trans hp) E T hEe.1 _ (by omega)]
      congr 3 <;> omega
    · rw [itn (by omega), itn hc, mul_zero]
  · congr 1
    have := pattern_V D1 D2 hD1 hD2 (N - p0) (p1 - p0) (by omega)
    rw [show N - p0 - (p1 - p0) = N - p1 by omega] at this
    rw [← this]

end Auxiliary2574

end Z6

end

/-! # Filtered finite coefficients: one cut set for a whole pattern -/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

/-- The number of cuts before segment `l`. -/
def Code.off (c : Code) (o : ℕ → ℕ) (l : ℕ) : ℕ := ∑ t ∈ range l, (o t + c.cut t)

/-- The total number of cuts. -/
def Code.total (c : Code) (o : ℕ → ℕ) : ℕ := c.d + ∑ l ∈ range c.k, o l

/-- The ranks at the seed vertices. -/
def Code.cons (c : Code) (o : ℕ → ℕ) (p : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ s < c.i, cntBelow S (p s) = c.off o (c.vb s + 1)

/-- The cut-set side of a pattern. -/
noncomputable def Code.sside (c : Code) (N : ℕ) (p : ℕ → ℕ) (D : ℕ → SegDatum) : ℝ :=
  open Classical in
  ∑ S ∈ (range N).powersetCard (c.total fun l => (D l).o),
    if c.cons (fun l => (D l).o) p S then
      ∏ l ∈ range c.k, (D l).pf N S (c.off (fun l => (D l).o) l) else 0

theorem forall_lt_zero' (P : ℕ → Prop) : (∀ s < 0, P s) ↔ True :=
  ⟨fun _ => trivial, fun _ s hs => absurd hs (Nat.not_lt_zero s)⟩

theorem forall_lt_one' (P : ℕ → Prop) : (∀ s < 1, P s) ↔ P 0 :=
  ⟨fun h => h 0 Nat.one_pos, fun h s hs => by rwa [Nat.lt_one_iff.1 hs]⟩

theorem forall_lt_two' (P : ℕ → Prop) : (∀ s < 2, P s) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩, fun h s hs => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | rfl
    · rw [Nat.lt_one_iff.1 h']; exact h.1
    · exact h.2⟩

theorem Code.sside_eq_conf (c : Code) (N : ℕ) (p : ℕ → ℕ) (D : ℕ → SegDatum)
    (hD : ∀ l, (D l).Adm) (hp : VAdm N c.i p) (hvv : c = .PVV → p 0 ≤ p 1)
    (hwv : c = .PWV → p 1 < p 0) :
    c.sside N p D = c.conf N p (fun l M => (D l).blk M) := by
  classical
  cases c
  · simp only [Code.sside, Code.conf, Code.cfgs, Code.len, Code.k, Code.i, Code.d, Code.total,
      Code.cons, Code.off, forall_lt_zero', ite_true, sum_singleton, prod_range_one, sum_range_one,
      sum_range_zero, zero_add]
    exact shape_one (D 0) N
  · simp only [Code.sside, Code.conf, Code.cfgs, Code.len, Code.k, Code.i, Code.d, Code.total,
      Code.cons, Code.off, Code.cut, forall_lt_zero', ite_true, sum_range_succ, sum_range_zero,
      prod_range_succ, prod_range_zero, zero_add, one_mul]
    rw [show 1 + ((D 0).o + (D 1).o) = (D 0).o + ((D 1).o + 1) by omega,
      pattern_C (D 0) (D 1) (hD 0) (hD 1) N, sum_product, sum_congr rfl fun e _ => sum_singleton _ _]
  · simp only [Code.sside, Code.conf, Code.cfgs, Code.len, Code.k, Code.i, Code.d, Code.total,
      Code.cons, Code.off, Code.cut, forall_lt_zero', ite_true, sum_range_succ, sum_range_zero,
      prod_range_succ, prod_range_zero, zero_add, one_mul]
    rw [show 2 + ((D 0).o + (D 1).o + (D 2).o) = (D 0).o + (((D 1).o + ((D 2).o + 1)) + 1) by omega,
      show (D 0).o + 1 + ((D 1).o + 1) = (D 0).o + 1 + (D 1).o + 1 by omega]
    simp only [mul_assoc]
    rw [pattern_CC (D 0) (D 1) (D 2) (hD 0) (hD 1) (hD 2) N, sum_filter, sum_product]
    refine sum_congr rfl fun e he => ?_
    have heN := mem_range.1 he
    rw [mul_sum, ← sum_subset (show range (N - e - 1) ⊆ range N from range_subset_range.2 (by omega))]
    · exact sum_congr rfl fun e' he' => by rw [itp (mem_range.1 he')]
    · intro e' _ he'; rw [itn (fun h => he' (mem_range.2 h))]
  · simp only [Code.sside, Code.conf, Code.cfgs, Code.len, Code.k, Code.i, Code.d, Code.total,
      Code.cons, Code.off, Code.cut, Code.vb, forall_lt_one', sum_range_succ, sum_range_zero,
      prod_range_succ, prod_range_zero, zero_add, one_mul, add_zero, sum_singleton]
    exact pattern_V (D 0) (D 1) (hD 0) (hD 1) N (p 0) (hp 0 (by simp [Code.i]))
  · simp only [Code.sside, Code.conf, Code.cfgs, Code.len, Code.k, Code.i, Code.d, Code.total,
      Code.cons, Code.off, Code.cut, Code.vb, forall_lt_one', sum_range_succ, sum_range_zero,
      prod_range_succ, prod_range_zero, zero_add, one_mul, add_zero]
    rw [show 1 + ((D 0).o + (D 1).o + (D 2).o) = (D 0).o + ((D 1).o + ((D 2).o + 1)) by omega]
    simp only [mul_assoc, Nat.reduceAdd]
    rw [show (D 0).o + ((D 1).o + 1) = (D 0).o + (D 1).o + 1 by omega]
    rw [pattern_VC (D 0) (D 1) (D 2) (hD 0) (hD 1) (hD 2) N (p 0) (hp 0 (by simp [Code.i])),
      sum_product, mul_sum]
    exact sum_congr rfl fun e _ => by rw [sum_singleton]
  · simp only [Code.sside, Code.conf, Code.cfgs, Code.len, Code.k, Code.i, Code.d, Code.total,
      Code.cons, Code.off, Code.cut, Code.vb, forall_lt_one', sum_range_succ, sum_range_zero,
      prod_range_succ, prod_range_zero, zero_add, one_mul, add_zero]
    rw [show 1 + ((D 0).o + (D 1).o + (D 2).o) = (D 0).o + (((D 1).o + (D 2).o) + 1) by omega,
      show (D 0).o + 1 + (D 1).o = (D 0).o + 1 + (D 1).o from rfl]
    simp only [mul_assoc]
    rw [pattern_CV (D 0) (D 1) (D 2) (hD 0) (hD 1) (hD 2) N (p 0) (hp 0 (by simp [Code.i])),
      sum_product, sum_filter]
    exact sum_congr rfl fun e _ => by rw [sum_singleton]
  · simp only [Code.sside, Code.conf, Code.cfgs, Code.len, Code.k, Code.i, Code.d, Code.total,
      Code.cons, Code.off, Code.cut, Code.vb, forall_lt_two', sum_range_succ, sum_range_zero,
      prod_range_succ, prod_range_zero, zero_add, one_mul, add_zero]
    have h01 := hvv rfl
    rw [itp h01, sum_singleton]
    simp only [mul_assoc]
    rw [show (D 0).o + (D 1).o + (D 2).o = (D 0).o + ((D 1).o + (D 2).o) by omega]
    exact pattern_VV (D 0) (D 1) (D 2) (hD 0) (hD 1) (hD 2) N (p 0) (p 1) h01
      (hp 1 (by simp [Code.i]))
  · simp only [Code.sside, Code.conf, Code.cfgs, Code.len, Code.k, Code.i, Code.d, Code.total,
      Code.cons, Code.off, Code.cut, Code.vb, forall_lt_two', sum_range_succ, sum_range_zero,
      prod_range_succ, prod_range_zero, zero_add, one_mul, add_zero]
    have h10 := hwv rfl
    rw [itp h10, sum_singleton]
    simp only [mul_assoc]
    rw [show (D 0).o + (D 1).o + (D 2).o = (D 0).o + ((D 1).o + (D 2).o) by omega]
    rw [← pattern_VV (D 0) (D 1) (D 2) (hD 0) (hD 1) (hD 2) N (p 1) (p 0) h10.le
      (hp 0 (by simp [Code.i]))]
    refine sum_congr rfl fun S _ => ?_
    congr 1
    exact propext and_comm

end Auxiliary2574

end Z6

end

/-! # Filtered finite coefficients: expanding every segment of a pattern -/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

/-- The order of segment `l` of a premise term, extended by zero. -/
def ordOf {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) (l : ℕ) : ℕ :=
  if hl : l < k then (a.1 ⟨l, hl⟩).val else 0

/-- Whether segment `l` of a premise term is tested. -/
def testedOf {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) (l : ℕ) : Bool :=
  if hl : l < k then decide ((⟨l, hl⟩ : Fin k) ∈ a.2) else false

/-- The segment data of a premise term in a pattern: the tested piece sits three or four pieces
into its segment, at an odd cycle position. -/
noncomputable def datOf (c : Code) (n z : ℝ) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (l : ℕ) : SegDatum :=
  ⟨ordOf a l, testedOf a l, fun M => clockTest n z M, testOff (segFirst (ordOf a) c.cut l)⟩

theorem datOf_adm (c : Code) (n z : ℝ) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (hord : ∀ l ∈ a.2, 5 ≤ (a.1 l).val) (l : ℕ) : (datOf c n z a l).Adm := by
  intro ht
  simp only [datOf, testedOf] at ht ⊢
  split_ifs at ht with hl
  · have h5 := hord ⟨l, hl⟩ (by simpa using ht)
    have h1 := testPos_ge (ordOf a) c.cut l
    have h2 := testPos_le (ordOf a) c.cut l
    unfold testPos at h1 h2
    simp only [ordOf, hl, dite_true]
    omega

theorem conf_multilinear (c : Code) (N : ℕ) (p : ℕ → ℕ) {α : Type*} (s : Finset α) (w : α → ℝ)
    (Y : ℕ → ℕ → ℝ) (X : α → ℕ → ℕ → ℝ) (c0 : ℝ)
    (h : ∀ M : ℕ → ℕ, c0 * ∏ l ∈ range c.k, Y l (M l) =
      ∑ a ∈ s, w a * ∏ l ∈ range c.k, X a l (M l)) :
    c0 * c.conf N p Y = ∑ a ∈ s, w a * c.conf N p (X a) := by
  unfold Code.conf
  rw [mul_sum, sum_congr rfl fun x _ => h (c.len N p x), sum_comm]
  exact sum_congr rfl fun a _ => by rw [mul_sum]

theorem conf_smul (c : Code) (N : ℕ) (p : ℕ → ℕ) (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    c.conf N p (fun l M => u l * f l M) = (∏ l ∈ range c.k, u l) * c.conf N p f := by
  unfold Code.conf
  rw [mul_sum]
  exact sum_congr rfl fun x _ => prod_mul_distrib

theorem segRem_eq_blk (n z : ℝ) (o h M : ℕ) :
    segRem n z o h M = (n ^ o)⁻¹ * blk o true (fun M => clockTest n z M) h M := by
  simp only [segRem, blk, pf, ite_true, zero_add, gapCnt, cntBelow]

theorem choose_eq_blk (o h M : ℕ) (g : ℕ → ℝ) : (M.choose o : ℝ) = blk o false g h M := by
  simp [blk, pf]

theorem code_expansion (n z : ℝ) (hn : 0 < n) (hz0 : 0 < z) (hzn : z ≤ n) {κ : ℕ} (c : Code)
    (terms : Finset ((Fin c.k → Fin κ) × Finset (Fin c.k)))
    (poly : (Fin c.k → Fin κ) × Finset (Fin c.k) → ℝ)
    (hord : ∀ a ∈ terms, ∀ l ∈ a.2, 5 ≤ (a.1 l).val)
    (hid : ∀ N : Fin c.k → ℕ, (1 - z / n) ^ c.d * ∏ l, clockTest n z (N l) =
      ∑ a ∈ terms, poly a * ∏ l, (if l ∈ a.2 then segRem n z (a.1 l).val 0 (N l)
        else (n ^ (a.1 l).val)⁻¹ * ((N l).choose (a.1 l).val : ℝ)))
    (N : ℕ) (p : ℕ → ℕ) :
    (1 - z / n) ^ c.d * c.conf N p (fun _ M => clockTest n z M) =
      ∑ a ∈ terms, poly a * ((n ^ (∑ l ∈ range c.k, ordOf a l))⁻¹ *
        c.conf N p (fun l M => (datOf c n z a l).blk M)) := by
  rw [conf_multilinear c N p terms poly (fun _ M => clockTest n z M)
    (fun a l M => (n ^ ordOf a l)⁻¹ * (datOf c n z a l).blk M) _ ?_]
  · refine sum_congr rfl fun a _ => ?_
    rw [conf_smul c N p (fun l => (n ^ ordOf a l)⁻¹) (fun l M => (datOf c n z a l).blk M),
      prod_inv_distrib, prod_pow_eq_pow_sum]
  · intro M
    have := hid (fun l => M l)
    rw [Fin.prod_univ_eq_prod_range (fun l => clockTest n z (M l))] at this
    rw [this]
    refine sum_congr rfl fun a ha => ?_
    congr 1
    rw [← Fin.prod_univ_eq_prod_range (fun l => (n ^ ordOf a l)⁻¹ * (datOf c n z a l).blk (M l))]
    refine prod_congr rfl fun l _ => ?_
    simp only [datOf, ordOf, testedOf, l.isLt, dite_true, Fin.eta]
    by_cases hl : l ∈ a.2
    · simp only [hl, ite_true, decide_true]
      rw [segRem_indep n z hn hz0 hzn _ 0 (testOff (segFirst (ordOf a) c.cut l)) _ (by have := hord a ha l hl; omega) (Nat.zero_le _)
        (by
          have h2 := testPos_le (ordOf a) c.cut l
          have := hord a ha l hl
          unfold testPos at h2
          omega), segRem_eq_blk]
      rfl
    · simp only [hl, ite_false, decide_false]
      rw [choose_eq_blk _ 0 _ (fun M => clockTest n z M)]
      rfl

end Auxiliary2574

end Z6

end

/-! # Filtered finite coefficients: the pointwise expansion of a closure test -/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

/-- The coefficients of `N^j` in binomial coefficients, `j ≤ 2`. -/
def stir (j d : ℕ) : ℝ :=
  if j = 0 ∧ d = 0 then 1 else if j = 1 ∧ d = 1 then 1 else if j = 2 ∧ d = 1 then 1
  else if j = 2 ∧ d = 2 then 2 else 0

theorem pow_stir (N j : ℕ) (hj : j ≤ 2) :
    (N : ℝ) ^ j = ∑ d ∈ range (j + 1), stir j d * (N.choose d : ℝ) := by
  interval_cases j
  · simp [stir]
  · simp [stir]
  · simp only [stir, sum_range_succ, sum_range_zero, Nat.cast_choose_two]
    norm_num
    ring

theorem stir_nonneg (j d : ℕ) : 0 ≤ stir j d := by
  unfold stir; split_ifs <;> norm_num

theorem stir_le (j d : ℕ) : stir j d ≤ 2 := by
  unfold stir; split_ifs <;> norm_num

theorem test_choose_conf (n z : ℝ) (i d : ℕ) (hid : i + d ≤ 2) (N : ℕ) (p : ℕ → ℕ)
    (hp : VAdm N i p) :
    clockTest n z N * (N.choose d : ℝ) =
      ∑ c ∈ codesOf i d, (1 - z / n) ^ d * c.conf N p (fun _ M => clockTest n z M) := by
  have h1 : ∀ c ∈ codesOf i d, (1 - z / n) ^ d * c.conf N p (fun _ M => clockTest n z M) =
      ((c.cfgs N p).card : ℝ) * clockTest n z N := by
    intro c hc
    simp only [codesOf, mem_filter, mem_univ, true_and] at hc
    obtain ⟨hci, hcd⟩ := hc
    unfold Code.conf
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    simp only [clockTest_real]
    rw [prod_pow_eq_pow_sum, ← pow_add, add_comm, ← hcd,
      c.len_sum N p (hci ▸ hp) x hx]
  rw [sum_congr rfl h1, ← sum_mul, sum_card_cfgs i d hid N p hp, mul_comm]

/-- The pointwise expansion. -/
theorem pointwise_expansion (n z : ℝ) (hn : 0 < n) (hz0 : 0 < z) (hzn : z ≤ n) (κ : ℕ)
    (i j : ℕ) (hij : i + j ≤ 2)
    (T : (c : Code) → Finset ((Fin c.k → Fin κ) × Finset (Fin c.k)))
    (poly : (c : Code) → (Fin c.k → Fin κ) × Finset (Fin c.k) → ℝ)
    (hord : ∀ c, ∀ a ∈ T c, ∀ l ∈ a.2, 5 ≤ (a.1 l).val)
    (hid : ∀ c : Code, c.i = i → c.d ≤ j → ∀ N : Fin c.k → ℕ,
      (1 - z / n) ^ c.d * ∏ l, clockTest n z (N l) =
        ∑ a ∈ T c, poly c a * ∏ l, (if l ∈ a.2 then segRem n z (a.1 l).val 0 (N l)
          else (n ^ (a.1 l).val)⁻¹ * ((N l).choose (a.1 l).val : ℝ)))
    (N : ℕ) (p : ℕ → ℕ) (hp : VAdm N i p) :
    clockTest n z N * (N : ℝ) ^ j / (n ^ j * ((i.factorial : ℝ) * (j.factorial : ℝ))) =
      ∑ d ∈ range (j + 1), ∑ c ∈ codesOf i d, ∑ a ∈ T c,
        stir j d / (n ^ j * ((i.factorial : ℝ) * (j.factorial : ℝ))) * poly c a *
          ((n ^ (∑ l ∈ range c.k, ordOf a l))⁻¹ *
            c.conf N p (fun l M => (datOf c n z a l).blk M)) := by
  rw [pow_stir N j (by omega), mul_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hdj : d ≤ j := by have := mem_range.1 hd; omega
  rw [show clockTest n z N * (stir j d * (N.choose d : ℝ)) / (n ^ j * ((i.factorial : ℝ) *
      (j.factorial : ℝ))) = stir j d / (n ^ j * ((i.factorial : ℝ) * (j.factorial : ℝ))) *
      (clockTest n z N * (N.choose d : ℝ)) by ring,
    test_choose_conf n z i d (by omega) N p hp, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  simp only [codesOf, mem_filter, mem_univ, true_and] at hc
  obtain ⟨hci, hcd⟩ := hc
  rw [← hcd, code_expansion n z hn hz0 hzn c (T c) (poly c) (hord c) (hid c hci (hcd ▸ hdj)) N p,
    mul_sum]
  exact sum_congr rfl fun a _ => by ring

end Auxiliary2574

end Z6

end
