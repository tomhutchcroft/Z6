module

public import Mathlib

/-!
# Spatial clock discrepancy improper integral: block summation (auxiliary)

Pure real-analysis lemmas: summing the block bounds over a halving partition and the Cauchy
estimate for the tail integrals.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Z6

namespace Auxiliary774

/-- Summing block bounds along a chain of points. -/
theorem blocks_sum (h : ℝ → ℝ) (a : ℕ → ℝ) (u : ℕ → ℝ) :
    ∀ n : ℕ, (∀ k < n, IntervalIntegrable h MeasureTheory.volume (a k) (a (k + 1))) →
      (∀ k < n, |∫ t in a k..a (k + 1), h t| ≤ u k) →
      ∀ m ≤ n, IntervalIntegrable h MeasureTheory.volume (a m) (a n) ∧
        |∫ t in a m..a n, h t| ≤ ∑ k ∈ Finset.Ico m n, u k := by
  intro n
  induction n with
  | zero =>
    intro _ _ m hm
    have : m = 0 := by omega
    subst this
    simp
  | succ n ih =>
    intro hint hbd m hm
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · obtain ⟨i1, i2⟩ := ih (fun k hk => hint k (by omega)) (fun k hk => hbd k (by omega)) m
        (by omega)
      have hi := hint n (by omega)
      refine ⟨i1.trans hi, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 hi, Finset.sum_Ico_succ_top
        (by omega)]
      exact (abs_add_le _ _).trans (add_le_add i2 (hbd n (by omega)))
    · have : m = n + 1 := by omega
      subst this
      simp

/-- A point of a chain lies in one of its blocks. -/
theorem exists_block (a : ℕ → ℝ) :
    ∀ n : ℕ, (∀ k < n, a k ≤ a (k + 1)) → ∀ x : ℝ, a 0 ≤ x → x ≤ a n → 0 < n →
      ∃ i < n, a i ≤ x ∧ x ≤ a (i + 1) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro hm x h0 hn _
    by_cases hx : x ≤ a n
    · rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · subst hn0
        exact ⟨0, by omega, h0, hn⟩
      · obtain ⟨i, hi, h1, h2⟩ := ih (fun k hk => hm k (by omega)) x h0 hx hn0
        exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, (not_le.1 hx).le, hn⟩

theorem chain_mono (a : ℕ → ℝ) (n : ℕ) (hm : ∀ k < n, a k ≤ a (k + 1)) :
    ∀ j k, j ≤ k → k ≤ n → a j ≤ a k := by
  intro j k hjk
  induction k, hjk using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hjk ih =>
    intro hk
    exact (ih (by omega)).trans (hm k (by omega))

/-- The Cauchy estimate and local integrability from a halving partition of every endpoint. -/
theorem cauchy_abstract
    (h lam : ℝ → ℝ) (u : ℕ → ℝ) (lamStar β₀ : ℝ) (D : Set ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (hu : Summable u) (hls : 0 < lamStar)
    (hD : ∀ y ∈ D, β₀ ≤ y)
    (hpart : ∀ y ∈ D, ∃ (n : ℕ) (a : ℕ → ℝ), a 0 = β₀ ∧ a n = y ∧
      (∀ k < n, a k ≤ a (k + 1)) ∧
      (∀ k < n, lam (a k) = (2 : ℝ) ^ (-(k : ℝ)) * lamStar ∧
        (2 : ℝ) ^ (-(k : ℝ)) * lamStar / 2 ≤ lam (a (k + 1))) ∧
      (∀ k < n, IntervalIntegrable h MeasureTheory.volume (a k) (a (k + 1))) ∧
      (∀ k < n, ∀ x ∈ Set.Icc (a k) (a (k + 1)), |∫ t in x..a (k + 1), h t| ≤ u k) ∧
      AntitoneOn lam (Set.Icc β₀ y)) :
    (∀ y ∈ D, IntervalIntegrable h MeasureTheory.volume β₀ y) ∧
    ∀ ε > 0, ∃ η > 0, ∀ x ∈ D, ∀ y ∈ D, x ≤ y → lam x ≤ η → |∫ t in x..y, h t| ≤ ε := by
  refine ⟨fun y hy => ?_, fun ε hε => ?_⟩
  · obtain ⟨n, a, h0, hn, hm, -, hint, hbd, -⟩ := hpart y hy
    have := (blocks_sum h a u n hint (fun k hk => hbd k hk (a k) ⟨le_rfl, hm k hk⟩) 0
      (Nat.zero_le _)).1
    rwa [h0, hn] at this
  · have ht := tendsto_sum_nat_add u
    obtain ⟨K, hK⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨(2 : ℝ) ^ (-((K : ℝ) + 1)) * lamStar, by positivity, fun x hx y hy hxy hlx => ?_⟩
    obtain ⟨n, a, h0, hn, hm, hlam, hint, hbd, hanti⟩ := hpart y hy
    have hx0 := hD x hx
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      have : x = y := by
        have := hD y hy
        rw [← hn, h0] at this
        rw [← hn, h0] at hxy
        linarith
      subst this
      simp [hε.le]
    · obtain ⟨i, hi, hi1, hi2⟩ := exists_block a n hm x (by rw [h0]; exact hx0) (by rw [hn]; exact hxy) hn0
      have hchain := chain_mono a n hm
      have hxI : x ∈ Set.Icc β₀ y := ⟨hx0, hxy⟩
      have hi1I : a (i + 1) ∈ Set.Icc β₀ y := by
        refine ⟨?_, ?_⟩
        · rw [← h0]; exact hchain 0 (i + 1) (by omega) (by omega)
        · rw [← hn]; exact hchain (i + 1) n (by omega) le_rfl
      have hlow : (2 : ℝ) ^ (-(i : ℝ)) * lamStar / 2 ≤ lam x :=
        (hlam i hi).2.trans (hanti hxI hi1I hi2)
      have hexp : K ≤ i := by
        by_contra hcon
        have hlt : i + 1 ≤ K := by omega
        have h1 : (2 : ℝ) ^ (-(i : ℝ)) / 2 = (2 : ℝ) ^ (-((i : ℝ) + 1)) := by
          rw [show -((i : ℝ) + 1) = -(i : ℝ) + (-1) by ring,
            Real.rpow_add (by norm_num), Real.rpow_neg_one]
          ring
        have h2 : (2 : ℝ) ^ (-((K : ℝ) + 1)) < (2 : ℝ) ^ (-((i : ℝ) + 1)) := by
          apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
          have : (i : ℝ) < K := by exact_mod_cast (show i < K by omega)
          linarith
        have : (2 : ℝ) ^ (-((i : ℝ) + 1)) * lamStar ≤ (2 : ℝ) ^ (-((K : ℝ) + 1)) * lamStar := by
          calc _ = (2 : ℝ) ^ (-(i : ℝ)) * lamStar / 2 := by rw [← h1]; ring
            _ ≤ lam x := hlow
            _ ≤ _ := hlx
        have := mul_le_mul_iff_left₀ hls |>.1 this
        linarith
      have hI1 : IntervalIntegrable h MeasureTheory.volume x (a (i + 1)) :=
        ((hint i hi).mono_set (by
          rw [Set.uIcc_of_le hi2, Set.uIcc_of_le (hm i hi)]
          exact Set.Icc_subset_Icc hi1 le_rfl))
      obtain ⟨hI2, hS⟩ := blocks_sum h a u n hint
        (fun k hk => hbd k hk (a k) ⟨le_rfl, hm k hk⟩) (i + 1) (by omega)
      have hsplit : ∫ t in x..y, h t = (∫ t in x..a (i + 1), h t) +
          ∫ t in a (i + 1)..a n, h t := by
        rw [← hn, intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      have hb1 := hbd i hi x ⟨hi1, hi2⟩
      have hsum : ∑ k ∈ Finset.Ico i n, u k ≤ ∑' k, u (k + K) := by
        calc ∑ k ∈ Finset.Ico i n, u k ≤ ∑ k ∈ Finset.Ico K n, u k :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hexp)
                (fun k _ _ => hu0 k)
          _ = ∑ j ∈ Finset.range (n - K), u (K + j) := Finset.sum_Ico_eq_sum_range _ _ _
          _ ≤ ∑' k, u (k + K) := by
            have hs : Summable (fun k => u (k + K)) := (summable_nat_add_iff K).2 hu
            calc _ = ∑ j ∈ Finset.range (n - K), u (j + K) := by
                  refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
              _ ≤ _ := hs.sum_le_tsum _ (fun k _ => hu0 _)
      have hico : ∑ k ∈ Finset.Ico i n, u k = u i + ∑ k ∈ Finset.Ico (i + 1) n, u k := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hi]
      rw [hsplit]
      calc |(∫ t in x..a (i + 1), h t) + ∫ t in a (i + 1)..a n, h t|
          ≤ |∫ t in x..a (i + 1), h t| + |∫ t in a (i + 1)..a n, h t| := abs_add_le _ _
        _ ≤ u i + ∑ k ∈ Finset.Ico (i + 1) n, u k := add_le_add hb1 hS
        _ = ∑ k ∈ Finset.Ico i n, u k := hico.symm
        _ ≤ ε := hsum.trans hK.le

end Auxiliary774

end Z6
