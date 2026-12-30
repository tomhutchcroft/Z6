module

public import Mathlib
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux6
public import Z6.Combinatorics.PivotalMonotone

/-!
# Filtered finite coefficients: the model side over the family

Each pattern factor `(1 - z/n)^d (1 + z r)^(-k)` is expanded by the geometric transform of the
segment identity; the doubled mark of two seed vertices on one piece uses the transform with the
middle radius set to zero.
-/

@[expose] public section

open Finset Polynomial
open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Topology

namespace Z6

namespace Auxiliary2574

theorem mw2 (r : ℝ) : clockMarkWeight 2 r = r + 2 * r ^ 2 := by
  simp [clockMarkWeight]

/-- The premise data used on both sides: tested orders and the segment identity. -/
structure Prem (n : ℝ) (q : ℕ) {κ : ℕ}
    (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (i j : ℕ) : Prop where
  q7 : 7 ≤ q
  ord : ∀ c : Code, ∀ a ∈ Tg c.i c.d c.k, ∀ l ∈ a.2, (a.1 l).val = q ∨ (a.1 l).val = q + 1
  ide : ∀ z : ℝ, ∀ c : Code, c.i = i → c.d ≤ j → ∀ N : Fin c.k → ℕ,
    (1 - z / n) ^ c.d * ∏ l, clockTest n z (N l) =
      ∑ a ∈ Tg c.i c.d c.k, (polyR n c.d a).eval z * ∏ l, (if l ∈ a.2 then
        segRem n z (a.1 l).val 0 (N l)
        else (n ^ (a.1 l).val)⁻¹ * ((N l).choose (a.1 l).val : ℝ))

theorem Prem.ge7 {n : ℝ} {q : ℕ} {κ : ℕ} {Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))}
    {i j : ℕ} (hP : Prem n q Tg i j) (c : Code) (a) (ha : a ∈ Tg c.i c.d c.k) (l) (hl : l ∈ a.2) :
    7 ≤ (a.1 l).val := by
  rcases hP.ord c a ha l hl with h | h <;> have := hP.q7 <;> omega

theorem prod_tested_const {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) (r K : ℝ) :
    ∏ l, (if l ∈ a.2 then r ^ (a.1 l).val * K else r ^ (a.1 l).val) =
      r ^ osum a * K ^ a.2.card := by
  have : ∀ l, (if l ∈ a.2 then r ^ (a.1 l).val * K else r ^ (a.1 l).val) =
      r ^ (a.1 l).val * (if l ∈ a.2 then K else 1) := fun l => by split_ifs <;> simp
  simp only [this, prod_mul_distrib, prod_pow_eq_pow_sum, osum, prod_ite_mem, prod_const,
    univ_inter]

/-- One pattern factor expanded at constant radius. -/
theorem pattern_continuum (n : ℝ) (hn : 1 ≤ n) (q : ℕ) {κ : ℕ}
    (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (i j : ℕ)
    (hP : Prem n q Tg i j) (c : Code) (hci : c.i = i) (hcd : c.d ≤ j) (r x : ℝ) (hr : 0 ≤ r)
    (hx0 : 0 < x) (hxn : x ≤ n) :
    (1 - x / n) ^ c.d * ((1 + x * r)⁻¹) ^ c.k = ∑ a ∈ Tg c.i c.d c.k,
      (polyR n c.d a).eval x * (r ^ osum a * ((1 + x * r)⁻¹) ^ a.2.card) := by
  have h := segment_continuum n x (by linarith) hx0 hxn (Tg c.i c.d c.k)
    (fun a => (polyR n c.d a).eval x) ((1 - x / n) ^ c.d)
    (fun a ha l hl => by have := hP.ge7 c a ha l hl; omega) (hP.ide x c hci hcd)
    (fun _ => r) (fun _ => hr)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_tested_const]

/-- The doubled-mark correction: the middle radius set to zero keeps the terms without cuts
between the two seed vertices. -/
theorem pattern_continuum_mid (n : ℝ) (hn : 1 ≤ n) (q : ℕ) {κ : ℕ}
    (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (j : ℕ)
    (hP : Prem n q Tg 2 j) (r x : ℝ) (hr : 0 ≤ r) (hx0 : 0 < x) (hxn : x ≤ n) :
    ((1 + x * r)⁻¹) ^ 2 = ∑ a ∈ (Tg 2 0 3).filter (fun a => ordOf a 1 = 0),
      (polyR n 0 a).eval x * (r ^ osum a * ((1 + x * r)⁻¹) ^ a.2.card) := by
  have h := segment_continuum n x (by linarith) hx0 hxn (Tg Code.PVV.i Code.PVV.d Code.PVV.k)
    (fun a => (polyR n Code.PVV.d a).eval x) ((1 - x / n) ^ Code.PVV.d)
    (fun a ha l hl => by have := hP.ge7 .PVV a ha l hl; omega)
    (hP.ide x .PVV rfl (Nat.zero_le _)) (fun l => if l.val = 1 then 0 else r)
    (fun l => by split_ifs <;> simp [hr])
  change (1 - x / n) ^ 0 * ∏ l : Fin 3, (1 + x * (if l.val = 1 then 0 else r))⁻¹ =
    ∑ a ∈ Tg 2 0 3, (polyR n 0 a).eval x * ∏ l : Fin 3,
      (if l ∈ a.2 then (if l.val = 1 then 0 else r) ^ (a.1 l).val *
        (1 + x * (if l.val = 1 then 0 else r))⁻¹
        else (if l.val = 1 then 0 else r) ^ (a.1 l).val) at h
  have hL : ∏ l : Fin 3, (1 + x * (if l.val = 1 then 0 else r))⁻¹ = ((1 + x * r)⁻¹) ^ 2 := by
    rw [Fin.prod_univ_three, itn (show ¬ ((0 : Fin 3).val = 1) by decide),
      itp (show (1 : Fin 3).val = 1 by decide), itn (show ¬ ((2 : Fin 3).val = 1) by decide),
      mul_zero, add_zero, inv_one, mul_one, sq]
  rw [pow_zero, one_mul, hL] at h
  rw [h, sum_filter]
  refine sum_congr rfl fun a ha => ?_
  have hcard : a.2.card = (if (0 : Fin 3) ∈ a.2 then 1 else 0) +
      (if (1 : Fin 3) ∈ a.2 then 1 else 0) + (if (2 : Fin 3) ∈ a.2 then 1 else 0) := by
    have e : a.2 = univ.filter (· ∈ a.2) := by ext; simp
    conv_lhs => rw [e]
    rw [card_filter, Fin.sum_univ_three]
  have ho : ordOf a 1 = (a.1 1).val := by simp [ordOf]
  have hosum : osum a = (a.1 0).val + (a.1 1).val + (a.1 2).val := by
    simp [osum, Fin.sum_univ_three]
  rw [Fin.prod_univ_three, ho, hosum, hcard, itn (show ¬ ((0 : Fin 3).val = 1) by decide),
    itp (show (1 : Fin 3).val = 1 by decide), itn (show ¬ ((2 : Fin 3).val = 1) by decide)]
  simp only [mul_zero, add_zero, inv_one, mul_one]
  by_cases h1 : (1 : Fin 3) ∈ a.2
  · have ho1 : (a.1 1).val ≠ 0 := by have := hP.ge7 .PVV a ha (1 : Fin 3) h1; omega
    simp only [h1, ↓reduceIte, zero_pow ho1, ho1, mul_zero, zero_mul]
  · by_cases ho1 : (a.1 1).val = 0
    · simp only [h1, ho1, ↓reduceIte, pow_zero, mul_one, add_zero]
      by_cases h0 : (0 : Fin 3) ∈ a.2 <;> by_cases h2 : (2 : Fin 3) ∈ a.2 <;>
        simp only [h0, h2, ↓reduceIte] <;> ring
    · simp only [h1, ↓reduceIte, zero_pow ho1, ho1, mul_zero, zero_mul]

theorem sum_Fam {κ : ℕ} (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (i j : ℕ)
    (f : Mem κ → ℝ) : ∑ u ∈ Fam Tg i j, f u = ∑ c ∈ codesUp i j,
      ∑ a ∈ (Tg c.i c.d c.k).filter (fun a => a.2.Nonempty ∧ Canon c a), f ⟨c, a⟩ := by
  unfold Fam; rw [sum_sigma]

theorem sum_Unt {κ : ℕ} (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (i j : ℕ)
    (f : Mem κ → ℝ) : ∑ u ∈ Unt Tg i j, f u = ∑ c ∈ codesUp i j,
      ∑ a ∈ (Tg c.i c.d c.k).filter (fun a => ¬ a.2.Nonempty), f ⟨c, a⟩ := by
  unfold Unt; rw [sum_sigma]

/-- The model side over the family. -/
theorem model_family (n : ℝ) (hn : 1 ≤ n) (q : ℕ) {κ : ℕ}
    (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (i j : ℕ) (hij : i + j ≤ 2)
    (hP : Prem n q Tg i j) (r x : ℝ) (hr : 0 ≤ r) (hx0 : 0 < x) (hxn : x ≤ n) :
    r ^ 2 * clockMarkWeight 2 r * resCoeff n r x i j =
      (∑ u ∈ Unt Tg i j, scal n i j u.1.d * (r ^ (2 + u.1.d + u.1.i) * clockMarkWeight 2 r) *
          r ^ osum u.2 * (polyR n u.1.d u.2).eval x +
        (if i = 2 then ∑ a ∈ (Tg 2 0 3).filter (fun a => ¬ a.2.Nonempty ∧ ordOf a 1 = 0),
          1 / 2 * (r ^ 3 * clockMarkWeight 2 r) * r ^ osum a * (polyR n 0 a).eval x else 0)) +
      ∑ u ∈ Fam Tg i j, scal n i j u.1.d * (polyR n u.1.d u.2).eval x *
        (r ^ (2 + u.1.d + osum u.2) * (clockMarkWeight 2 r * vmark u r)) *
        ((1 + x * r)⁻¹) ^ u.2.2.card := by
  classical
  rw [code_identity n r x hn i j hij, sum_Unt, sum_Fam]
  have e1 : ∀ c ∈ codesUp i j, scal n i j c.d * (r ^ (2 + c.d + c.i) * clockMarkWeight 2 r) *
      ((1 - x / n) ^ c.d * ((1 + x * r)⁻¹) ^ c.k) = ∑ a ∈ Tg c.i c.d c.k,
        scal n i j c.d * (r ^ (2 + c.d + c.i) * clockMarkWeight 2 r) *
          ((polyR n c.d a).eval x * (r ^ osum a * ((1 + x * r)⁻¹) ^ a.2.card)) := by
    intro c hc
    have hc' := (mem_filter.1 hc).2
    rw [pattern_continuum n hn q Tg i j hP c hc'.1 hc'.2 r x hr hx0 hxn, mul_sum]
  rw [sum_congr rfl e1]
  by_cases hi : i = 2
  · subst hi
    have hj : j = 0 := by omega
    subst hj
    rw [pattern_continuum_mid n hn q Tg 0 hP r x hr hx0 hxn, codesUp_two 0 rfl,
      sum_pair (by decide), sum_pair (by decide), sum_pair (by decide)]
    simp only [↓reduceIte]
    simp only [Canon, vmark, reduceCtorEq, false_implies, and_true]
    rw [mul_sum]
    simp only [sum_filter]
    dsimp only [Code.i, Code.d, Code.k, Nat.reduceAdd]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have hs : scal n 2 0 0 = 1 / 2 := by norm_num [scal, stir]
    rw [hs]
    by_cases hne : a.2.Nonempty
    · by_cases ho : ordOf a 1 = 0
      · simp [hne, ho, mw2]
        ring
      · simp [hne, ho]
        ring
    · have hc0 : a.2.card = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hne)
      by_cases ho : ordOf a 1 = 0
      · simp [hne, ho, hc0]
        ring
      · simp [hne, ho, hc0]
        ring
  · simp only [hi, ite_false, add_zero]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have hci : c.i = i := (mem_filter.1 hc).2.1
    have hpwv : c ≠ .PWV := fun h => by subst h; simp [Code.i] at hci; omega
    have hcan : ∀ a : (Fin c.k → Fin κ) × Finset (Fin c.k), Canon c a := fun _ h => absurd h hpwv
    simp only [hcan, and_true]
    rw [← sum_filter_not_add_sum_filter _ (fun a => a.2.Nonempty)]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      rw [not_nonempty_iff_eq_empty.1 (mem_filter.1 ha).2]
      simp only [card_empty, pow_zero]
      ring
    · refine sum_congr rfl fun a _ => ?_
      have : vmark (κ := κ) ⟨c, a⟩ r = r ^ c.i := by
        simp [vmark, hci, hi]
      rw [this]
      ring

/-- The chain coordinate of a seed vertex, as in the closure-cycle identification. -/
noncomputable def chainPosE (E : Finset Bond) (b c u : Site) : ℕ :=
  (pivotalBonds (fun e => decide (e ∈ E)) b c ∩ pivotalBonds (fun e => decide (e ∈ E)) b u).ncard

/-- Clamped chain positions of labelled seed vertices. -/
noncomputable def pvec {F : Finset Site} (E : Finset Bond) (b c : Site) (i : ℕ) (v : Fin i → F)
    (N : ℕ) : ℕ → ℕ :=
  fun s => if h : s < i then min (chainPosE E b c (v ⟨s, h⟩)) N else 0

theorem pvec_adm {F : Finset Site} (E : Finset Bond) (b c : Site) (i : ℕ) (v : Fin i → F)
    (N : ℕ) : VAdm N i (pvec E b c i v N) := by
  intro s hs
  simp only [pvec, hs, dite_true]
  exact min_le_right _ _

/-- The seed piece of a seed vertex. -/
def pivN (c : Code) (o : ℕ → ℕ) (s : ℕ) : ℕ := c.off o (c.vb s + 1) + 1

/-- The clock of a seed piece, by position. -/
def seedGapsN (N : ℕ) (S : Finset ℕ) (p : ℕ) : ℕ :=
  if p = 0 then 0 else
    ((range N).filter fun e => e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p).card

/-- The tested part of a member at one seed. -/
noncomputable def hT (n x : ℝ) (i : ℕ) {κ : ℕ} (u : Mem κ) (F : Finset Site) (E : Finset Bond)
    (b c : Site) (N : ℕ) : ℝ :=
  (n ^ u.1.total (ordOf u.2))⁻¹ * ∑ v : Fin i → F,
    ∑ S ∈ (range N).powersetCard (u.1.total (ordOf u.2)),
      if (∀ s : Fin u.1.i, cntBelow S (pvec E b c i v N s) + 1 = pivN u.1 (ordOf u.2) s) then
        ∏ t : Fin u.2.2.card, clockTest n x (seedGapsN N S (tposN u.1 u.2 t)) else 0

/-- The untested part of a member at one seed. -/
noncomputable def hU (n : ℝ) (i : ℕ) {κ : ℕ} (u : Mem κ) (F : Finset Site) (E : Finset Bond)
    (b c : Site) (N : ℕ) : ℝ :=
  (n ^ u.1.total (ordOf u.2))⁻¹ * ∑ v : Fin i → F,
    u.1.conf N (pvec E b c i v N) (fun l M => (M.choose (ordOf u.2 l) : ℝ))

theorem sum_ordOf {k κ : ℕ} (a : (Fin k → Fin κ) × Finset (Fin k)) :
    ∑ l ∈ range k, ordOf a l = osum a := by
  unfold osum
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  simp [ordOf]

theorem total_eq {κ : ℕ} (c : Code) (a : (Fin c.k → Fin κ) × Finset (Fin c.k)) :
    c.total (ordOf a) = c.d + osum a := by
  unfold Code.total; rw [sum_ordOf]

/-- The cut-set side in positional form. -/
theorem sside_eq_nat (c : Code) (n z : ℝ) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2)
    (N : ℕ) (p : ℕ → ℕ) :
    c.sside N p (datOf c n z a) = ∑ S ∈ (range N).powersetCard (c.total (ordOf a)),
      if (∀ s : Fin c.i, cntBelow S (p s) + 1 = pivN c (ordOf a) s) then
        ∏ t : Fin a.2.card, clockTest n z (seedGapsN N S (tposN c a t)) else 0 := by
  classical
  rw [sside_eq_ident c n z a h7 kk hkk N p]
  have h2 : 2 * kk - 2 = c.total (ordOf a) := by omega
  rw [h2]
  refine sum_congr rfl fun S hS => ?_
  have hcard := (mem_powersetCard.1 hS).2
  have hcond : (∀ s : Fin c.i, seedPosF kk (by omega) S (p s) = c.piv (ordOf a) kk hkk s)
      ↔ (∀ s : Fin c.i, cntBelow S (p s) + 1 = pivN c (ordOf a) s) := by
    refine forall_congr' fun s => ?_
    rw [Fin.ext_iff]
    simp only [seedPosF, Code.piv, pivN, cntBelow]
    have hle : (S.filter fun e => e < p s).card ≤ S.card := card_filter_le _ _
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [if_congr hcond rfl rfl]
  rfl

theorem conf_untested (c : Code) (n z : ℝ) {κ : ℕ} (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (ha : ¬ a.2.Nonempty) (N : ℕ) (p : ℕ → ℕ) :
    c.conf N p (fun l M => (datOf c n z a l).blk M) =
      c.conf N p (fun l M => (M.choose (ordOf a l) : ℝ)) := by
  rw [not_nonempty_iff_eq_empty] at ha
  unfold Code.conf
  refine sum_congr rfl fun y _ => prod_congr rfl fun l _ => ?_
  have ht : testedOf a l = false := by
    unfold testedOf; split_ifs <;> simp [ha]
  simp only [datOf, SegDatum.blk, ht]
  rw [← choose_eq_blk]

/-- The closure test at one seed configuration and one placement of the seed vertices, expanded over
the untested members and the canonical tested members. -/
theorem seed_expansion (n x : ℝ) (hn : 1 ≤ n) (hx0 : 0 < x) (hxn : x ≤ n) (q : ℕ) {κ : ℕ}
    (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (i j : ℕ) (hij : i + j ≤ 2)
    (hP : Prem n q Tg i j)
    (hev : ∀ c : Code, ∀ a ∈ Tg c.i c.d c.k, a.2.Nonempty → Even (c.d + osum a))
    (N : ℕ) (p : ℕ → ℕ) (hp : VAdm N i p) :
    clockTest n x N * (N : ℝ) ^ j / (n ^ j * ((i.factorial : ℝ) * (j.factorial : ℝ))) =
      ∑ u ∈ Unt Tg i j, scal n i j u.1.d * (polyR n u.1.d u.2).eval x *
        ((n ^ u.1.total (ordOf u.2))⁻¹ *
          u.1.conf N p (fun l M => (M.choose (ordOf u.2 l) : ℝ))) +
      ∑ u ∈ Fam Tg i j, scal n i j u.1.d * (polyR n u.1.d u.2).eval x *
        ((n ^ u.1.total (ordOf u.2))⁻¹ * ∑ S ∈ (range N).powersetCard (u.1.total (ordOf u.2)),
          if (∀ s : Fin u.1.i, cntBelow S (p s) + 1 = pivN u.1 (ordOf u.2) s) then
            ∏ t : Fin u.2.2.card, clockTest n x (seedGapsN N S (tposN u.1 u.2 t)) else 0) := by
  classical
  have hn0 : (0 : ℝ) < n := by linarith
  rw [pointwise_expansion n x hn0 hx0 hxn κ i j hij (fun c => Tg c.i c.d c.k)
    (fun c a => (polyR n c.d a).eval x) (fun c a ha l hl => by have := hP.ge7 c a ha l hl; omega)
    (fun c hci hcd N => hP.ide x c hci hcd N) N p hp]
  set w : (c : Code) → (Fin c.k → Fin κ) × Finset (Fin c.k) → ℝ := fun c a =>
    scal n i j c.d * (polyR n c.d a).eval x * (n ^ c.total (ordOf a))⁻¹ with hwdef
  have e1 : ∀ d ∈ range (j + 1), ∑ c ∈ codesOf i d, ∑ a ∈ Tg c.i c.d c.k,
      stir j d / (n ^ j * ((i.factorial : ℝ) * (j.factorial : ℝ))) * (polyR n c.d a).eval x *
        ((n ^ (∑ l ∈ range c.k, ordOf a l))⁻¹ * c.conf N p (fun l M => (datOf c n x a l).blk M)) =
      ∑ c ∈ codesOf i d, ∑ a ∈ Tg c.i c.d c.k,
        w c a * c.conf N p (fun l M => (datOf c n x a l).blk M) := by
    intro d _
    refine sum_congr rfl fun c hc => sum_congr rfl fun a _ => ?_
    have hcd : c.d = d := (mem_filter.1 hc).2.2
    subst hcd
    simp only [hwdef, scal, Code.total, pow_add]
    field_simp
  rw [sum_congr rfl e1, sum_codesOf i j (fun c => ∑ a ∈ Tg c.i c.d c.k,
    w c a * c.conf N p (fun l M => (datOf c n x a l).blk M))]
  have e2 : ∀ c ∈ codesUp i j, ∑ a ∈ Tg c.i c.d c.k,
      w c a * c.conf N p (fun l M => (datOf c n x a l).blk M) =
      ∑ a ∈ (Tg c.i c.d c.k).filter (fun a => ¬ a.2.Nonempty),
        w c a * c.conf N p (fun l M => (datOf c n x a l).blk M) +
      ∑ a ∈ (Tg c.i c.d c.k).filter (fun a => a.2.Nonempty),
        w c a * c.conf N p (fun l M => (datOf c n x a l).blk M) := by
    intro c _
    rw [add_comm, sum_filter_add_sum_filter_not]
  rw [sum_congr rfl e2, sum_add_distrib, tested_rearrange n x i j hij Tg w (fun _ => rfl)
    (fun c a ha l => datOf_adm c n x a (fun l hl => by have := hP.ge7 c a ha l hl; omega) l)
    N p hp, sum_Unt, sum_Fam]
  congr 1
  · refine sum_congr rfl fun c _ => sum_congr rfl fun a ha => ?_
    rw [conf_untested c n x a (mem_filter.1 ha).2]
    simp only [hwdef]
    ring
  · refine sum_congr rfl fun c _ => sum_congr rfl fun a ha => ?_
    have ha' := mem_filter.1 ha
    obtain ⟨m, hm⟩ := hev c a ha'.1 ha'.2.1
    have hkk : 2 * (m + 1) = c.total (ordOf a) + 2 := by rw [total_eq]; omega
    rw [sside_eq_nat c n x a (fun l hl => hP.ge7 c a ha'.1 l hl) (m + 1) hkk N p]
    simp only [hwdef]
    ring

end Auxiliary2574

end Z6
