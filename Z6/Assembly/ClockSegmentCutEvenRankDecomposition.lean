module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ClockSegmentCutEvenRankDecomposition
import Z6.Proofs.ClockFactorialCoefficientsOrderedSegments
import Z6.Proofs.ClockGeometricFiniteCut
import Z6.Assembly.ClockGeometricCutRemainderRecursion
import Z6.Proofs.ClockSwitchingAndGeometricCutsAlternate

/-! # Parity reduction of the segment clock expansion -/

open scoped BigOperators

public section

namespace Z6

private theorem clock_factorial_coefficients_ordered_segments_aux
    (n : ℝ) (hn : 1 ≤ n) (N i j : ℕ) (hij : i + j ≤ 2) :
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
      (n ^ d) / (n ^ j) ≤ 1 := by
  exact clock_factorial_coefficients_ordered_segments_of_inputs
    clock_switching_and_geometric_cuts n hn N i j hij

/-- A term is recorded by its cut order at each segment and the subset carrying a tested remainder.
Polynomial terms use binomial coefficients. The rank counts the seed pieces and closing cluster,
with the definite cuts included. Real polynomial terms can be filtered directly. -/
theorem clock_segment_cut_even_rank_decomposition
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
  exact clock_segment_cut_even_rank_decomposition_of_inputs
    clock_factorial_coefficients_ordered_segments_aux
    clock_geometric_finite_cut clock_geometric_cut_remainder_recursion q hq

end Z6
