module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-! Conditional form of the ordered-segment factorial decomposition of the clock coefficients. -/

open MeasureTheory
open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped BigOperators
open scoped NNReal ENNReal Topology

public section

namespace Z6

theorem clock_factorial_coefficients_ordered_segments_of_inputs
    (_h_clock_switching_and_geometric_cuts :
      (∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (allowed : Set Bond) (_hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
      (j : ℕ) (r : Fin j ↪ Bond) (_hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
      (x y : Site),
      open Classical in
      let R := Finset.univ.map r
      let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
      let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
      let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
        Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
        x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
        ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
      let orderedCut (ω : Bond → Bool) :=
        y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
        ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
          StrictMono (fun i => p.edges.idxOf (r i).val)
      let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
      (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
        chain ω A →
        orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
      (∀ ω : Bond → Bool, orderedCut ω →
        (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
      (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
        ENNReal.ofReal (entryJ L ^ j) *
          (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
            then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
        ENNReal.ofReal (switchingFactor L β ^ j) *
          (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β))) ∧
      (∀ (n z : ℝ), 0 < n → z ∈ Set.Icc 0 n → ∀ (N q h : ℕ), 1 ≤ q → h ≤ q →
        let R (q h : ℕ) :=
          (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
            clockTest n z (((Finset.range N).filter fun i =>
              i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
        clockTest n z N =
          (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
            (-z) ^ q * R q h ∧
        (∀ g ≤ q, R q h = R q g) ∧
        ∀ h' ≤ q + 1, R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h')
    )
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
  refine ⟨?_, ?_⟩
  · have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial N j
    rw [h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring
  · intro d hd E hE v breaks k gaps
    have hEc : E.card = d := (Finset.mem_powersetCard.mp hE).2
    have hEs : E ⊆ Finset.range N := (Finset.mem_powersetCard.mp hE).1
    have hb : breaks.card ≤ d + i := by
      refine (Finset.card_union_le _ _).trans ?_
      refine add_le_add ((Finset.card_image_le).trans hEc.le) ?_
      exact (Finset.card_image_le).trans (by simp)
    have hk1 : k ≤ i + d + 1 := by
      show breaks.card + 1 ≤ i + d + 1
      omega
    have hk3 : k ≤ 3 := by omega
    have hsum : N = d + ∑ l, gaps l := by
      have h1 : ∑ l : Fin k, gaps l =
          ∑ l ∈ Finset.range k, (((Finset.range N).filter fun e => e ∉ E).filter
            fun e => (breaks.filter fun b => b < 2 * e + 1).card = l).card := by
        rw [← Fin.sum_univ_eq_sum_range (fun l => (((Finset.range N).filter fun e => e ∉ E).filter
            fun e => (breaks.filter fun b => b < 2 * e + 1).card = l).card) k]
        refine Finset.sum_congr rfl fun l _ => ?_
        show _ = _
        rw [Finset.filter_filter]
      have h2 := Finset.card_eq_sum_card_fiberwise
        (f := fun e => (breaks.filter fun b => b < 2 * e + 1).card)
        (s := ((Finset.range N).filter fun e => e ∉ E)) (t := Finset.range k)
        (fun e _ => by
          refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
          have := Finset.card_filter_le breaks fun b => b < 2 * e + 1
          exact Nat.lt_succ_of_le this)
      have h3 : (((Finset.range N).filter fun e => e ∉ E)).card = N - d := by
        rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hEs,
          Finset.card_sdiff_of_subset hEs, Finset.card_range, hEc]
      have h4 : d ≤ N := by
        have := Finset.card_le_card hEs
        simpa [hEc] using this
      omega
    refine ⟨hk1, hk3, hsum, ?_, ?_⟩
    · intro z
      unfold clockTest
      rw [Finset.prod_pow_eq_pow_sum]
      exact (congrArg (fun m => (1 - z / (n : ℂ)) ^ m) hsum).trans (pow_add _ _ _)
    · have hn0 : 0 < n := by linarith
      rw [div_le_one (pow_pos hn0 j)]
      exact pow_le_pow_right₀ hn hd

end Z6
