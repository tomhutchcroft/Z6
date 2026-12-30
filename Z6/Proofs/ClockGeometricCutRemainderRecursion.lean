module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Parity recursion for the geometric cut remainder

Comparing the finite cut identity at levels `q` and `q + 1` gives the recursion for the remainder;
the case `z = 0` is checked directly.
-/

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

public section

namespace Z6

/-- Conditional form: the finite cut identity (used at levels `q` and `q + 1`) gives the
parity recursion. -/
theorem clock_geometric_cut_remainder_recursion_of_inputs
    (h_cut : ∀ (n z : ℝ), 0 < n → z ∈ Set.Icc 0 n →
      ∀ (N q h : ℕ), 1 ≤ q → h ≤ q →
      let R (q h : ℕ) :=
        (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
          clockTest n z (((Finset.range N).filter fun i =>
            i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
      clockTest n z N =
        (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
          (-z) ^ q * R q h ∧
      ∀ g ≤ q, R q h = R q g)
    (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
    (N q h h' : ℕ) (hq : 1 ≤ q) (hh : h ≤ q) (hh' : h' ≤ q + 1) :
    let R (q h : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun i =>
          i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
    R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h' := by
  intro R
  have h1 : clockTest n z N =
      (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
        (-z) ^ q * R q h := (h_cut n z hn hz N q h hq hh).1
  have h2 : clockTest n z N =
      (∑ i ∈ Finset.range (q + 1), (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
        (-z) ^ (q + 1) * R (q + 1) h' := (h_cut n z hn hz N (q + 1) h' (by omega) hh').1
  rcases eq_or_lt_of_le hz.1 with h0 | hpos
  · subst h0
    have hc : ∀ m : ℕ, clockTest n (0 : ℝ) m = 1 := by
      intro m; simp [clockTest]
    simp only [R, hc, Finset.sum_const, Finset.card_powersetCard, Finset.card_range,
      nsmul_eq_mul, mul_one, zero_mul, sub_zero]
  · have hne : (-z) ^ q ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Finset.sum_range_succ] at h2
    have h3 : (-z) ^ q * R q h =
        (-z) ^ q * ((n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h') := by
      rw [pow_succ] at h2
      have h4 := h1.symm.trans h2
      clear_value R
      linear_combination h4

    exact mul_left_cancel₀ hne h3
