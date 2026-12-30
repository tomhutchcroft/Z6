module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder

/-!
# Geometric finite cut identity for the clock

Expanding `(1 + x)^N` over the subsets of a fixed size: the sum over `q`-subsets of the generating
function of the gap sizes does not depend on which gap is used.
-/

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

public section

namespace Z6

namespace Auxiliary650

/-- The unchosen indices below `N` with exactly `h` chosen indices before them. -/
def gapSet (N : ℕ) (E : Finset ℕ) (h : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => i ∉ E ∧ (E.filter fun j => j < i).card = h

/-- The tail binomial series. -/
def tailQ (x : ℝ) (N q : ℕ) : ℝ := ∑ j ∈ Finset.range (N + 1), x ^ j * (N.choose (q + j) : ℝ)

lemma tailQ_ext (x : ℝ) (N q M : ℕ) (hM : N + 1 ≤ M) :
    ∑ j ∈ Finset.range M, x ^ j * (N.choose (q + j) : ℝ) = tailQ x N q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Finset.sum_range_add, tailQ]
  have : ∀ i ∈ Finset.range k, x ^ (N + 1 + i) * (N.choose (q + (N + 1 + i)) : ℝ) = 0 := by
    intro i _
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [Finset.sum_eq_zero this, add_zero]

lemma tailQ_shift (x : ℝ) (N q : ℕ) :
    tailQ x N q = (N.choose q : ℝ) + x * tailQ x N (q + 1) := by
  have h1 : tailQ x N q = ∑ j ∈ Finset.range (N + 2), x ^ j * (N.choose (q + j) : ℝ) :=
    (tailQ_ext x N q (N + 2) (by omega)).symm
  rw [h1, Finset.sum_range_succ', tailQ, Finset.mul_sum]
  simp only [pow_zero, one_mul, add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show q + (j + 1) = q + 1 + j by ring]
  ring

lemma tailQ_pascal (x : ℝ) (N q : ℕ) :
    tailQ x (N + 1) (q + 1) = tailQ x N (q + 1) + tailQ x N q := by
  have h1 : tailQ x N (q + 1) = ∑ j ∈ Finset.range (N + 2), x ^ j * (N.choose (q + 1 + j) : ℝ) :=
    (tailQ_ext x N (q + 1) (N + 2) (by omega)).symm
  have h2 : tailQ x N q = ∑ j ∈ Finset.range (N + 2), x ^ j * (N.choose (q + j) : ℝ) :=
    (tailQ_ext x N q (N + 2) (by omega)).symm
  rw [h1, h2, tailQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show q + 1 + j = (q + j) + 1 by ring, Nat.choose_succ_succ' (N) (q + j)]
  push_cast
  ring

lemma tailQ_zero (x : ℝ) (N : ℕ) : tailQ x N 0 = (1 + x) ^ N := by
  rw [tailQ, add_comm 1 x, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma gapSet_insert_top (N : ℕ) (E : Finset ℕ) (h : ℕ) :
    gapSet (N + 1) (insert N E) h = gapSet N E h := by
  have key : ∀ i, i < N → ((insert N E).filter fun j => j < i) = E.filter fun j => j < i := by
    intro i hi
    rw [Finset.filter_insert]
    simp [show ¬ N < i by omega]
  ext i
  simp only [gapSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hi, ⟨hni, hE⟩, hc⟩
    have hlt : i < N := by omega
    exact ⟨hlt, hE, by rw [← key i hlt]; exact hc⟩
  · rintro ⟨hi, hE, hc⟩
    exact ⟨by omega, ⟨by omega, hE⟩, by rw [key i hi]; exact hc⟩

lemma gapSet_card_succ (N : ℕ) (E : Finset ℕ) (h : ℕ) (hE : E ⊆ Finset.range N) :
    (gapSet (N + 1) E h).card = (gapSet N E h).card + if E.card = h then 1 else 0 := by
  have hf : (E.filter fun j => j < N) = E := by
    apply Finset.filter_true_of_mem
    intro j hj
    simpa using hE hj
  have hNE : N ∉ E := fun hm => by simpa using hE hm
  by_cases hc : E.card = h
  · have : gapSet (N + 1) E h = insert N (gapSet N E h) := by
      ext i
      simp only [gapSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hiE, hci⟩
        by_cases hiN : i = N
        · exact Or.inl hiN
        · exact Or.inr ⟨by omega, hiE, hci⟩
      · rintro (rfl | ⟨hi, hiE, hci⟩)
        · exact ⟨by omega, hNE, by rw [hf]; exact hc⟩
        · exact ⟨by omega, hiE, hci⟩
    rw [this, Finset.card_insert_of_notMem (by simp [gapSet]), hc]
    simp
  · have : gapSet (N + 1) E h = gapSet N E h := by
      ext i
      simp only [gapSet, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hiE, hci⟩
        have hiN : i ≠ N := by
          rintro rfl
          exact hc (by rw [← hf]; exact hci)
        exact ⟨by omega, hiE, hci⟩
      · rintro ⟨hi, hiE, hci⟩
        exact ⟨by omega, hiE, hci⟩
    rw [this]
    simp [hc]

lemma gapSet_card_le (N : ℕ) (E : Finset ℕ) (h : ℕ) (hh : E.card < h) :
    gapSet N E h = ∅ := by
  ext i
  simp only [gapSet, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, hc⟩
  have := Finset.card_filter_le E fun j => j < i
  omega

lemma main_sum (x : ℝ) (N : ℕ) : ∀ q h : ℕ, h ≤ q →
    ∑ E ∈ (Finset.range N).powersetCard q, (1 + x) ^ (gapSet N E h).card = tailQ x N q := by
  induction N with
  | zero =>
    intro q h hh
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [gapSet, tailQ]
    · have : (Finset.range 0).powersetCard q = ∅ := by
        simp [Finset.powersetCard_eq_empty, hq]
      rw [this]
      simp [tailQ, Nat.choose_eq_zero_of_lt hq]
  | succ N ih =>
    intro q h hh
    rcases q with _ | q
    · have h0 : h = 0 := by omega
      subst h0
      rw [tailQ_zero]
      simp [gapSet]
    · have hpc : (Finset.range (N + 1)).powersetCard (q + 1) =
          (Finset.range N).powersetCard (q + 1) ∪
            ((Finset.range N).powersetCard q).image (insert N) := by
        rw [Finset.range_add_one, Finset.powersetCard_succ_insert (by simp)]
      have hdisj : Disjoint ((Finset.range N).powersetCard (q + 1))
          (((Finset.range N).powersetCard q).image (insert N)) := by
        rw [Finset.disjoint_left]
        intro E hE hE'
        rw [Finset.mem_powersetCard] at hE
        obtain ⟨E', _, rfl⟩ := Finset.mem_image.mp hE'
        have := hE.1 (Finset.mem_insert_self N E')
        simp at this
      have hinj : Set.InjOn (insert N) (↑((Finset.range N).powersetCard q) : Set (Finset ℕ)) := by
        intro A hA B hB hAB
        have hA' : N ∉ A := by
          have := (Finset.mem_powersetCard.mp hA).1
          intro hm; simpa using this hm
        have hB' : N ∉ B := by
          have := (Finset.mem_powersetCard.mp hB).1
          intro hm; simpa using this hm
        have := congrArg (fun S => S.erase N) hAB
        simpa [Finset.erase_insert hA', Finset.erase_insert hB'] using this
      rw [hpc, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hsecond : ∀ E ∈ (Finset.range N).powersetCard q,
          (1 + x) ^ (gapSet (N + 1) (insert N E) h).card = (1 + x) ^ (gapSet N E h).card := by
        intro E hE
        rw [gapSet_insert_top N E h]
      rw [Finset.sum_congr rfl hsecond]
      have hfirst : ∀ E ∈ (Finset.range N).powersetCard (q + 1),
          (1 + x) ^ (gapSet (N + 1) E h).card =
            (1 + x) ^ (gapSet N E h).card * (if h = q + 1 then (1 + x) else 1) := by
        intro E hE
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE
        rw [gapSet_card_succ N E h hsub, hcard, pow_add]
        by_cases hq : h = q + 1
        · simp [hq]
        · simp [hq, Ne.symm hq]
      rw [Finset.sum_congr rfl hfirst, ← Finset.sum_mul]
      by_cases hq : h = q + 1
      · subst hq
        rw [ih (q + 1) (q + 1) le_rfl]
        have hz : ∀ E ∈ (Finset.range N).powersetCard q,
            (1 + x) ^ (gapSet N E (q + 1)).card = 1 := by
          intro E hE
          rw [gapSet_card_le N E (q + 1) (by simp [(Finset.mem_powersetCard.mp hE).2]), 
            Finset.card_empty, pow_zero]
        rw [Finset.sum_congr rfl hz, tailQ_pascal, tailQ_shift x N q]
        simp [Finset.card_powersetCard]
        ring
      · rw [ih (q + 1) h (by omega), ih q h (by omega), tailQ_pascal]
        simp [hq]

end Auxiliary650

/-- A gap consists of the unchosen indices having exactly h chosen indices before them. This includes
the first and last gaps. The clock unit n is positive. -/
theorem clock_geometric_finite_cut (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
    (N q h : ℕ) (hq : 1 ≤ q) (hh : h ≤ q) :
    let R (q h : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun i =>
          i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
    clockTest n z N =
      (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
        (-z) ^ q * R q h ∧
    ∀ g ≤ q, R q h = R q g := by
  intro R
  have _ := hn
  have _ := hz
  set x : ℝ := -z / n with hx
  have hct : ∀ M : ℕ, clockTest n z M = (1 + x) ^ M := by
    intro M
    simp only [clockTest, RCLike.ofReal_real_eq_id, id]
    rw [hx]; ring_nf
  have hR : ∀ g ≤ q, R q g = (n ^ q)⁻¹ * Auxiliary650.tailQ x N q := by
    intro g hg
    simp only [R, hct]
    rw [← Auxiliary650.main_sum x N q g hg]
    rfl
  refine ⟨?_, fun g hg => by rw [hR h hh, hR g hg]⟩
  rw [hR h hh, hct]
  have hxq : (-z) ^ q * (n ^ q)⁻¹ = x ^ q := by
    rw [hx, div_eq_mul_inv, mul_pow, inv_pow]
  have hxi : ∀ i : ℕ, (-z) ^ i * (n ^ i)⁻¹ = x ^ i := by
    intro i; rw [hx, div_eq_mul_inv, mul_pow, inv_pow]
  have hsum : (1 + x) ^ N =
      (∑ i ∈ Finset.range q, x ^ i * (N.choose i : ℝ)) + x ^ q * Auxiliary650.tailQ x N q := by
    have h1 : (1 + x) ^ N = ∑ i ∈ Finset.range (q + (N + 1)), x ^ i * (N.choose i : ℝ) := by
      rw [add_comm 1 x, add_pow]
      have hs : ∑ i ∈ Finset.range (q + (N + 1)), x ^ i * (N.choose i : ℝ) =
          ∑ i ∈ Finset.range (N + 1), x ^ i * (N.choose i : ℝ) := by
        rcases le_total (q + (N + 1)) (N + 1) with hle | hle
        · have : q = 0 := by omega
          subst this; simp
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
          rw [hk, Finset.sum_range_add]
          have : ∀ i ∈ Finset.range k, x ^ (N + 1 + i) * (N.choose (N + 1 + i) : ℝ) = 0 := by
            intro i _
            rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp
          rw [Finset.sum_eq_zero this, add_zero]
      rw [hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [h1, Finset.sum_range_add]
    congr 1
    rw [Auxiliary650.tailQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hsum, ← hxq]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [hxi]
  · rw [← mul_assoc, hxq]

end Z6
