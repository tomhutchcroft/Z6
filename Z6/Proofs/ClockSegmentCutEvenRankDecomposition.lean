module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-! # Parity reduction of the segment clock expansion -/

open MeasureTheory
open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff
open scoped NNReal ENNReal Topology

public section

namespace Z6

open Polynomial

private noncomputable def clockPoly (n : ℝ) (N : ℕ) : ℝ[X] :=
  (1 - X * C n⁻¹) ^ N

private theorem eval_clockPoly (n z : ℝ) (N : ℕ) :
    (clockPoly n N).eval z = (1 - z / n) ^ N := by
  simp only [clockPoly, eval_pow, eval_sub, eval_one, eval_mul, eval_X, eval_C, div_eq_mul_inv]

private theorem natDegree_clockPoly_le (n : ℝ) (N : ℕ) :
    (clockPoly n N).natDegree ≤ N := by
  have hmul : (X * C n⁻¹).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  have hbase : (1 - X * C n⁻¹).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hmul)
  simpa [clockPoly] using Polynomial.natDegree_pow_le_of_le N hbase

private noncomputable def cutCoeff (n : ℝ) (N o : ℕ) : ℝ :=
  (n ^ o)⁻¹ * (N.choose o : ℝ)

private noncomputable def cutRemainderPoly (n : ℝ) (N o h : ℕ) : ℝ[X] :=
  C ((n ^ o)⁻¹) * ∑ E ∈ (Finset.range N).powersetCard o,
    clockPoly n (((Finset.range N).filter fun e =>
      e ∉ E ∧ (E.filter fun e' => e' < e).card = h).card)

private noncomputable def cutRemainder (n : ℝ) (N o h : ℕ) (z : ℝ) : ℝ :=
  (n ^ o)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard o,
    clockTest n z (((Finset.range N).filter fun e =>
      e ∉ E ∧ (E.filter fun e' => e' < e).card = h).card)

private theorem eval_cutRemainderPoly (n z : ℝ) (N o h : ℕ) :
    (cutRemainderPoly n N o h).eval z = cutRemainder n N o h z := by
  simp [cutRemainderPoly, cutRemainder, eval_clockPoly, clockTest, Polynomial.eval_finsetSum]

/-- Equality on the interval of the cut identities determines the entire polynomial. -/
private theorem polynomial_eq_of_eqOn_clockInterval {n : ℝ} (hn : 0 < n) (p r : ℝ[X])
    (h : ∀ z ∈ Set.Icc 0 n, p.eval z = r.eval z) : p = r :=
  p.eq_of_infinite_eval_eq r ((Set.Icc_infinite hn).mono h)

private theorem cut_eq_all_real {n : ℝ} (hn : 0 < n) (N q h : ℕ)
    (hcut : ∀ z ∈ Set.Icc 0 n, clockTest n z N =
      (∑ i ∈ Finset.range q, (-z) ^ i * cutCoeff n N i) +
        (-z) ^ q * cutRemainder n N q h z) (z : ℝ) :
    clockTest n z N =
      (∑ i ∈ Finset.range q, (-z) ^ i * cutCoeff n N i) +
        (-z) ^ q * cutRemainder n N q h z := by
  have hp := polynomial_eq_of_eqOn_clockInterval hn (clockPoly n N)
    ((∑ i ∈ Finset.range q, (-X) ^ i * C (cutCoeff n N i)) +
      (-X) ^ q * cutRemainderPoly n N q h) (by
    intro x hx
    simpa [eval_clockPoly, eval_cutRemainderPoly, Polynomial.eval_finsetSum, clockTest]
      using hcut x hx)
  simpa [eval_clockPoly, eval_cutRemainderPoly, Polynomial.eval_finsetSum, clockTest]
    using congrArg (Polynomial.eval z) hp

private theorem recursion_eq_all_real {n : ℝ} (hn : 0 < n) (N q h h' : ℕ)
    (hrec : ∀ z ∈ Set.Icc 0 n, cutRemainder n N q h z =
      cutCoeff n N q - z * cutRemainder n N (q + 1) h' z) (z : ℝ) :
    cutRemainder n N q h z = cutCoeff n N q - z * cutRemainder n N (q + 1) h' z := by
  have hp := polynomial_eq_of_eqOn_clockInterval hn (cutRemainderPoly n N q h)
    (C (cutCoeff n N q) - X * cutRemainderPoly n N (q + 1) h') (by
    intro x hx
    simpa [eval_cutRemainderPoly] using hrec x hx)
  simpa [eval_cutRemainderPoly] using congrArg (Polynomial.eval z) hp

private theorem iteratedDeriv_eval (m : ℕ) (p : ℝ[X]) :
    iteratedDeriv m (fun z => p.eval z) = fun z => (derivative^[m] p).eval z := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', show deriv (fun z => p.eval z) = fun z => p.derivative.eval z
      from funext fun z => p.deriv, ih, Function.iterate_succ_apply]

private theorem filter_segment_polynomial (n : ℝ) (d m : ℕ) {ι : Type*} [Fintype ι]
    (order : ι → ℕ) (hm : d + ∑ l, order l < m) :
    clockFilter m (fun z : ℝ => (1 - z / n) ^ d * ∏ l, (-z) ^ order l) = 0 := by
  let p : ℝ[X] := clockPoly n d * ∏ l, (-X) ^ order l
  have hdeg (l : ι) : ((-X : ℝ[X]) ^ order l).natDegree ≤ order l := by
    simpa only [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one] using
      (Polynomial.natDegree_pow_le (p := (-X : ℝ[X])) (n := order l))
  have hp : p.natDegree ≤ d + ∑ l, order l :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (natDegree_clockPoly_le n d)
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun l _ => hdeg l)))
  have heval : (fun z : ℝ => (1 - z / n) ^ d * ∏ l, (-z) ^ order l) = fun z => p.eval z := by
    funext z
    simp [p, eval_clockPoly, Polynomial.eval_prod]
  rw [heval, clockFilter, iteratedDeriv_eval, Polynomial.iterate_derivative_eq_zero (hp.trans_lt hm)]
  simp

/-- A product changes by one term per position, with earlier factors already replaced. -/
private theorem product_telescope {ι : Type*} [LinearOrder ι] (s : Finset ι) (A B : ι → ℝ) :
    ∏ l ∈ s, A l =
      (∏ l ∈ s, B l) + ∑ p ∈ s, ∏ l ∈ s,
        if l < p then B l else if l = p then A l - B l else A l := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert p s hps ih =>
    have hp : p ∉ s := fun h => (lt_irrefl p) (hps p h)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.sum_insert hp]
    have hfirst :
        (∏ l ∈ insert p s, if l < p then B l else if l = p then A l - B l else A l) =
          (A p - B p) * ∏ l ∈ s, A l := by
      rw [Finset.prod_insert hp, ite_eq_right (lt_irrefl p), ite_eq_left rfl]
      congr 1
      exact Finset.prod_congr rfl fun l hl =>
        by rw [ite_eq_right (not_lt_of_gt (hps l hl)), ite_eq_right (ne_of_gt (hps l hl))]
    have hrest :
        (∑ i ∈ s, ∏ l ∈ insert p s, if l < i then B l else if l = i then A l - B l else A l) =
          B p * ∑ i ∈ s, ∏ l ∈ s, if l < i then B l else if l = i then A l - B l else A l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [Finset.prod_insert hp, ite_eq_left (hps i hi)]
    rw [hfirst, hrest, ih]
    ring

/-- The initial order determines which segments still carry order-q remainders. -/
private def cutPositions {k q : ℕ} (a : Fin k → Fin (q + 1)) : Finset (Fin k) :=
  Finset.univ.filter fun l => (a l).val = q

private theorem mem_cutPositions {k q : ℕ} (a : Fin k → Fin (q + 1)) (l : Fin k) :
    l ∈ cutPositions a ↔ (a l).val = q := by
  simp [cutPositions]

private def baseRank {k q : ℕ} (d : ℕ) (a : Fin k → Fin (q + 1)) : ℕ :=
  2 + d + ∑ l, (a l).val

/-- For an odd rank, the branch is either all polynomial or has a unique promoted segment. -/
private noncomputable def branches {k q : ℕ} (d : ℕ) (a : Fin k → Fin (q + 1)) :
    Finset (Option (Fin k)) := by
  classical
  exact if Even (baseRank d a) then {none} else insert none ((cutPositions a).image some)

private theorem some_mem_branches {k q d : ℕ} {a : Fin k → Fin (q + 1)} {l : Fin k}
    (h : some l ∈ branches d a) : ¬ Even (baseRank d a) ∧ l ∈ cutPositions a := by
  classical
  by_cases he : Even (baseRank d a)
  · simp [branches, he] at h
  · exact ⟨he, by simpa [branches, he] using h⟩

private def terminalOrders {k q : ℕ} (a : Fin k → Fin (q + 1)) (b : Option (Fin k))
    (l : Fin k) : Fin (q + 2) :=
  if b = some l then ⟨q + 1, Nat.lt_succ_self _⟩
  else ⟨(a l).val, (a l).isLt.trans (Nat.lt_succ_self _)⟩

private noncomputable def terminal {k q : ℕ} (d : ℕ)
    (ab : (Fin k → Fin (q + 1)) × Option (Fin k)) :
    (Fin k → Fin (q + 2)) × Finset (Fin k) := by
  classical
  exact (terminalOrders ab.1 ab.2,
    match ab.2 with
    | none => if Even (baseRank d ab.1) then cutPositions ab.1 else ∅
    | some p => (cutPositions ab.1).filter fun l => p ≤ l)

private theorem promoted_iff {k q : ℕ} (a : Fin k → Fin (q + 1)) (b : Option (Fin k))
    (l : Fin k) : (terminalOrders a b l).val = q + 1 ↔ b = some l := by
  by_cases hb : b = some l
  · simp [terminalOrders, hb]
  · simp [terminalOrders, hb, ne_of_lt (a l).isLt]

private theorem terminal_mem_of_promoted {k q d : ℕ}
    {a : Fin k → Fin (q + 1)} {b : Option (Fin k)} {l : Fin k}
    (hb : b ∈ branches d a) (hl : b = some l) : l ∈ (terminal d (a, b)).2 := by
  subst b
  exact Finset.mem_filter.mpr ⟨(some_mem_branches hb).2, le_rfl⟩

private theorem terminal_mem_cutPositions {k q d : ℕ}
    {a : Fin k → Fin (q + 1)} {b : Option (Fin k)} {l : Fin k}
    (hl : l ∈ (terminal d (a, b)).2) : l ∈ cutPositions a := by
  classical
  cases b with
  | none =>
    by_cases he : Even (baseRank d a)
    · simpa [terminal, he] using hl
    · simp [terminal, he] at hl
  | some p => exact (Finset.mem_filter.mp hl).1

/-- The promoted position and the initial orders are recoverable from the output orders. -/
private theorem terminal_injective {k q : ℕ} (d : ℕ) :
    Set.InjOn (terminal (k := k) (q := q) d)
      {ab | ab.2 ∈ branches d ab.1} := by
  rintro ⟨a, b⟩ hb ⟨a', b'⟩ hb' h
  have ho (l : Fin k) := congrArg (fun t : (Fin k → Fin (q + 2)) × Finset (Fin k) =>
    (t.1 l).val) h
  change ∀ l, (terminalOrders a b l).val = (terminalOrders a' b' l).val at ho
  have hs (l : Fin k) : b = some l ↔ b' = some l := by
    rw [← promoted_iff a b l, ← promoted_iff a' b' l, ho]
  have he : b = b' := by
    cases b with
    | none =>
      cases b' with
      | none => rfl
      | some l => exact (hs l).mpr rfl
    | some l => exact ((hs l).mp rfl).symm
  subst b'
  congr 1
  funext l
  apply Fin.ext
  by_cases hl : b = some l
  · subst b
    exact ((mem_cutPositions a l).mp (some_mem_branches hb).2).trans
      (((mem_cutPositions a' l).mp (some_mem_branches hb').2).symm)
  · simpa [terminalOrders, hl] using ho l

private theorem terminal_sum_some {k q d : ℕ} {a : Fin k → Fin (q + 1)} {p : Fin k}
    (hb : some p ∈ branches d a) :
    (∑ l, (terminalOrders a (some p) l).val) = (∑ l, (a l).val) + 1 := by
  have hp := (mem_cutPositions a p).mp (some_mem_branches hb).2
  calc
    (∑ l, (terminalOrders a (some p) l).val) =
        ∑ l, ((a l).val + if p = l then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : p = l
      · subst l
        simp [terminalOrders, hp]
      · simp [terminalOrders, h]
    _ = (∑ l, (a l).val) + 1 := by
      rw [Finset.sum_add_distrib]
      simp

private theorem sum_orders_le {k b : ℕ} (order : Fin k → ℕ) (h : ∀ l, order l ≤ b) :
    (∑ l, order l) ≤ k * b := by
  calc
    (∑ l, order l) ≤ ∑ _l : Fin k, b := Finset.sum_le_sum fun l _ => h l
    _ = k * b := by simp

private theorem terminal_bounds {k q d : ℕ} (hk : k ≤ 3) (hd : d ≤ 2) (hq : Even q)
    (a : Fin k → Fin (q + 1)) (b : Option (Fin k)) (hb : b ∈ branches d a) :
    let t := terminal d (a, b)
    let order := fun l => (t.1 l).val
    let rank := 2 + d + ∑ l, order l
    (∀ l ∉ t.2, order l ≤ q) ∧
    (t.2.Nonempty →
      (∀ l ∈ t.2, order l = q ∨ order l = q + 1) ∧
      (t.2.filter fun l => order l = q + 1).card ≤ 1 ∧
      Even rank ∧ q + 2 ≤ rank ∧ rank ≤ 3 * q + 6 ∧ rank + 2 ≤ clockMaxRank q) ∧
    (t.2 = ∅ → d + ∑ l, order l ≤ 3 * q + 5) := by
  classical
  intro t order rank
  have hout (l : Fin k) (hl : l ∉ t.2) : order l ≤ q := by
    have hnp : b ≠ some l := fun he => hl (terminal_mem_of_promoted hb he)
    simpa [order, t, terminal, terminalOrders, hnp] using Nat.le_of_lt_succ (a l).isLt
  have hin (l : Fin k) (hl : l ∈ t.2) : order l = q ∨ order l = q + 1 := by
    have hq' := (mem_cutPositions a l).mp (terminal_mem_cutPositions hl)
    by_cases he : b = some l <;> simp [order, t, terminal, terminalOrders, he, hq']
  refine ⟨hout, ?_, ?_⟩
  · intro hnonempty
    have hcount : (t.2.filter fun l => order l = q + 1).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro l hl l' hl'
      have h1 := (promoted_iff a b l).mp (Finset.mem_filter.mp hl).2
      have h2 := (promoted_iff a b l').mp (Finset.mem_filter.mp hl').2
      exact Option.some.inj (h1.symm.trans h2)
    have heven : Even rank := by
      cases b with
      | none =>
        have he : Even (baseRank d a) := by
          by_contra hn
          simp [t, terminal, hn] at hnonempty
        simpa [rank, order, t, terminal, terminalOrders, baseRank] using he
      | some p =>
        change Even (2 + d + ∑ l, (terminalOrders a (some p) l).val)
        rw [terminal_sum_some hb, ← Nat.add_assoc]
        exact Nat.even_add_one.mpr (some_mem_branches hb).1
    obtain ⟨l, hl⟩ := hnonempty
    have hsingle : order l ≤ ∑ x, order x :=
      Finset.single_le_sum (f := order) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have hlower : q + 2 ≤ rank := by
      rcases hin l hl with h | h <;> dsimp [rank] <;> omega
    have hsum : (∑ l, order l) ≤ 3 * (q + 1) :=
      (sum_orders_le order fun l => Nat.le_of_lt_succ (t.1 l).isLt).trans
        (Nat.mul_le_mul_right _ hk)
    have hupper : rank ≤ 3 * q + 6 := by
      obtain ⟨e, he⟩ := heven
      obtain ⟨j, hj⟩ := hq
      dsimp [rank] at he ⊢
      omega
    exact ⟨hin, hcount, heven, hlower, hupper, by unfold clockMaxRank; omega⟩
  · intro h
    have hsum : (∑ l, order l) ≤ 3 * q :=
      (sum_orders_le order fun l => hout l (by simp [h])).trans (Nat.mul_le_mul_right _ hk)
    omega

private noncomputable def termValue {k q : ℕ} (W V : Fin k → ℕ → ℝ)
    (t : (Fin k → Fin (q + 2)) × Finset (Fin k)) : ℝ :=
  ∏ l, if l ∈ t.2 then V l (t.1 l).val else W l (t.1 l).val

/-- On an odd branch, the telescoping terms record the first promotion. -/
private theorem parity_expansion {k q : ℕ} (d : ℕ) (a : Fin k → Fin (q + 1))
    (W V : Fin k → ℕ → ℝ) (hrec : ∀ l, V l q - W l q = V l (q + 1)) :
    (∏ l, if l ∈ cutPositions a then V l (a l).val else W l (a l).val) =
      ∑ b ∈ branches d a, termValue W V (terminal d (a, b)) := by
  classical
  by_cases he : Even (baseRank d a)
  · simp [branches, he, terminal, terminalOrders, termValue]
  · let A (l : Fin k) := if l ∈ cutPositions a then V l (a l).val else W l (a l).val
    let B (l : Fin k) := W l (a l).val
    let T (p : Fin k) := ∏ l, if l < p then B l else if l = p then A l - B l else A l
    have hnone : termValue W V (terminal d (a, none)) = ∏ l, B l := by
      simp [termValue, terminal, terminalOrders, he, B]
    have hsome (p : Fin k) (hp : p ∈ cutPositions a) :
        termValue W V (terminal d (a, some p)) = T p := by
      apply Finset.prod_congr rfl
      intro l _
      rcases lt_trichotomy l p with h | rfl | h
      · simp [h, terminal, terminalOrders, not_le_of_gt h, ne_of_gt h, B]
      · have hpq := (mem_cutPositions a l).mp hp
        simp [A, B, terminal, terminalOrders, hp, hpq, hrec]
      · simp [not_lt_of_gt h, ne_of_gt h, ne_of_lt h, terminal, terminalOrders, h.le, A]
    have hsum : (∑ p ∈ cutPositions a, T p) = ∑ p, T p := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      apply Finset.prod_eq_zero (Finset.mem_univ p)
      simp [A, B, hp]
    change (∏ l, A l) = _
    rw [branches, ite_eq_right he, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), hnone,
      Finset.sum_congr rfl hsome, hsum]
    exact product_telescope Finset.univ A B

private theorem order_sum_eq {q : ℕ} (F : ℕ → ℝ) (R : ℝ) :
    (∑ o ∈ Finset.range q, F o) + R =
      ∑ o : Fin (q + 1), if o.val = q then R else F o.val := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun o _ => by simp [ne_of_lt o.isLt]
  · simp

private theorem separate_powers {k q : ℕ} (z : ℝ) (W V : Fin k → ℕ → ℝ)
    (t : (Fin k → Fin (q + 2)) × Finset (Fin k)) :
    termValue (fun l o => (-z) ^ o * W l o) (fun l o => (-z) ^ o * V l o) t =
      (∏ l, (-z) ^ (t.1 l).val) * termValue W V t := by
  simp only [termValue, ← Finset.prod_mul_distrib, mul_ite]

set_option linter.unusedVariables false in
/-- A term is recorded by its cut order at each segment and the subset carrying a tested remainder.
Polynomial terms use binomial coefficients. The rank counts the seed pieces and closing cluster,
with the definite cuts included. Real polynomial terms can be filtered directly. -/
theorem clock_segment_cut_even_rank_decomposition_of_inputs
    (h_clock_factorial_coefficients_ordered_segments :
      ∀ (n : ℝ) (hn : 1 ≤ n) (N i j : ℕ) (hij : i + j ≤ 2),
        N ^ j = ∑ d ∈ Finset.range (j + 1), Nat.stirlingSecond j d * d.factorial * N.choose d ∧
        ∀ d ≤ j, ∀ E ∈ (Finset.range N).powersetCard d, ∀ v : Fin i → Fin (N + 1),
          let breaks := (E.image fun e => 2 * e + 1) ∪ (Finset.univ.image fun l => 2 * (v l).val)
          let k := breaks.card + 1
          let gaps (l : Fin k) :=
            ((Finset.range N).filter fun e =>
              e ∉ E ∧ (breaks.filter fun b => b < 2 * e + 1).card = l.val).card
          k ≤ i + d + 1 ∧ k ≤ 3 ∧
          N = d + ∑ l, gaps l ∧
          (∀ z : ℂ, clockTest n z N = (1 - z / (n : ℂ)) ^ d * ∏ l, clockTest n z (gaps l)) ∧
          (n ^ d) / (n ^ j) ≤ 1)
    (h_clock_geometric_finite_cut :
      ∀ (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
        (N q h : ℕ) (hq : 1 ≤ q) (hh : h ≤ q),
        let R (q h : ℕ) :=
          (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
            clockTest n z (((Finset.range N).filter fun i =>
              i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
        clockTest n z N =
          (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
            (-z) ^ q * R q h ∧
        ∀ g ≤ q, R q h = R q g)
    (h_clock_geometric_cut_remainder_recursion :
      ∀ (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
        (N q h h' : ℕ) (hq : 1 ≤ q) (hh : h ≤ q) (hh' : h' ≤ q + 1),
        let R (q h : ℕ) :=
          (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
            clockTest n z (((Finset.range N).filter fun i =>
              i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
        R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h')
    (q : ℕ) (hq : IsClockCutOrder q) :
    ∃ Cq : ℕ, ∀ (n : ℝ), 1 ≤ n → ∀ (i j d k : ℕ), i + j ≤ 2 → d ≤ j →
      1 ≤ k → k ≤ i + d + 1 →
      ∃ terms : Finset ((Fin k → Fin (q + 2)) × Finset (Fin k)), terms.card ≤ Cq ∧
        (∀ a ∈ terms,
          let order := fun l => (a.1 l).val
          let rank := 2 + d + ∑ l, order l
          (∀ l ∉ a.2, order l ≤ q) ∧
          (a.2.Nonempty →
            (∀ l ∈ a.2, order l = q ∨ order l = q + 1) ∧
            (a.2.filter fun l => order l = q + 1).card ≤ 1 ∧
            Even rank ∧ q + 2 ≤ rank ∧ rank ≤ 3 * q + 6 ∧ rank + 2 ≤ clockMaxRank q) ∧
          (a.2 = ∅ → d + ∑ l, order l ≤ 3 * q + 5)) ∧
        ∀ (N gap gap' : Fin k → ℕ), (∀ l, gap l ≤ q) → (∀ l, gap' l ≤ q + 1) →
        (let coeff (l : Fin k) (o : ℕ) := (n ^ o)⁻¹ * (N l).choose o
         let remainder (l : Fin k) (o h : ℕ) (z : ℝ) :=
           (n ^ o)⁻¹ * ∑ E ∈ (Finset.range (N l)).powersetCard o,
             clockTest n z (((Finset.range (N l)).filter fun e =>
               e ∉ E ∧ (E.filter fun e' => e' < e).card = h).card)
         let poly (a : (Fin k → Fin (q + 2)) × Finset (Fin k)) (z : ℝ) :=
           (1 - z / n) ^ d * ∏ l, (-z) ^ (a.1 l).val
         (∀ z : ℝ,
           (1 - z / n) ^ d * ∏ l, clockTest n z (N l) =
             ∑ a ∈ terms, poly a z * ∏ l,
               if l ∈ a.2 then
                 remainder l (a.1 l).val (if (a.1 l).val = q then gap l else gap' l) z
               else coeff l (a.1 l).val) ∧
         ∀ a ∈ terms, a.2 = ∅ → ∀ m ≥ 3 * q + 10, clockFilter m (poly a) = 0) := by
  classical
  -- The target quantifies over segment data with the required bounds already imposed.
  refine ⟨(q + 2) ^ 3 * 2 ^ 3, ?_⟩
  intro n hn i j d k hij hdj _ hki
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hk : k ≤ 3 := by omega
  have hd : d ≤ 2 := by omega
  have hq' : 1 ≤ q := by have := hq.2.2; omega
  let indices : Finset ((Fin k → Fin (q + 1)) × Option (Fin k)) :=
    Finset.univ.filter fun ab => ab.2 ∈ branches d ab.1
  let terms := indices.image (terminal d)
  have hsize : terms.card ≤ (q + 2) ^ 3 * 2 ^ 3 := by
    refine (Finset.card_le_univ terms).trans ?_
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset] using
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < q + 2) hk)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hinj : Set.InjOn (terminal d) {ab | ab ∈ indices} := by
    apply (terminal_injective d).mono
    intro ab hab
    exact (Finset.mem_filter.mp hab).2
  have hterm (t : (Fin k → Fin (q + 2)) × Finset (Fin k)) (ht : t ∈ terms) :=
    Exists.elim (Finset.mem_image.mp ht) fun ab ⟨hab, he⟩ =>
      he ▸ terminal_bounds hk hd hq.1 ab.1 ab.2 (Finset.mem_filter.mp hab).2
  refine ⟨terms, hsize, hterm, ?_⟩
  intro N gap gap' hg hg' coeff remainder poly
  refine ⟨?_, ?_⟩
  · intro z
    let W (l : Fin k) (o : ℕ) := coeff l o
    let V (l : Fin k) (o : ℕ) := remainder l o (if o = q then gap l else gap' l) z
    let Wz (l : Fin k) (o : ℕ) := (-z) ^ o * W l o
    let Vz (l : Fin k) (o : ℕ) := (-z) ^ o * V l o
    have hcut (l : Fin k) :
        clockTest n z (N l) = ∑ o : Fin (q + 1), if o.val = q then Vz l o.val else Wz l o.val := by
      have h := cut_eq_all_real hn' (N l) q (gap l) (fun x hx => by
        have hx' := (h_clock_geometric_finite_cut n x hn' hx (N l) q (gap l) hq' (hg l)).1
        simpa only [cutCoeff, cutRemainder, mul_assoc] using hx') z
      rw [h, order_sum_eq]
      apply Finset.sum_congr rfl
      intro o _
      by_cases ho : o.val = q <;> simp [Wz, W, coeff, Vz, V, remainder, cutCoeff, cutRemainder, ho]
    have hrec (l : Fin k) : Vz l q - Wz l q = Vz l (q + 1) := by
      have h := recursion_eq_all_real hn' (N l) q (gap l) (gap' l) (fun x hx =>
        h_clock_geometric_cut_remainder_recursion n x hn' hx (N l) q (gap l) (gap' l)
          hq' (hg l) (hg' l)) z
      have h' : V l q = W l q - z * V l (q + 1) := by
        simpa [V, W, remainder, coeff, cutRemainder, cutCoeff] using h
      dsimp [Vz, Wz]
      rw [h', pow_succ]
      ring
    have hprod : (∏ l, clockTest n z (N l)) = ∑ t ∈ terms, termValue Wz Vz t := by
      simp_rw [hcut]
      rw [Fintype.prod_sum, Finset.sum_image (fun _ hx _ hy h => hinj hx hy h)]
      calc
        (∑ a : Fin k → Fin (q + 1), ∏ l, if (a l).val = q then Vz l (a l).val else Wz l (a l).val) =
            ∑ a : Fin k → Fin (q + 1), ∑ b ∈ branches d a,
              termValue Wz Vz (terminal d (a, b)) := by
          apply Finset.sum_congr rfl
          intro a _
          simpa only [mem_cutPositions] using parity_expansion d a Wz Vz hrec
        _ = ∑ ab ∈ indices, termValue Wz Vz (terminal d ab) := by
          simp only [indices, Finset.sum_filter]
          rw [← Finset.univ_product_univ, Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => ?_
          simpa only [Finset.filter_univ_mem] using
            (Finset.sum_filter (s := Finset.univ) (fun b => b ∈ branches d a)
              (fun b => termValue Wz Vz (terminal d (a, b))))
    rw [hprod, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [separate_powers z W V t, ← mul_assoc]
    rfl
  · intro a ha hemp m hm
    have hdegree := (hterm a ha).2.2 hemp
    exact filter_segment_polynomial n d m (fun l => (a.1 l).val)
      (hdegree.trans_lt (by omega))

end Z6
