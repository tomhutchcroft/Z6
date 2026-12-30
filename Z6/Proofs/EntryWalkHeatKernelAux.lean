/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Analysis/BoxFourier.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Analysis/BoxFourierGap.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Analysis/BoxFourierSmall.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Analysis/BoxWalkFourier.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters

/-!
# Dirichlet kernels and the spread-out Fourier symbol

The estimates hold for all `L ≥ 1`.
-/

open Filter MeasureTheory UnitAddTorus Finset
open scoped DiscreteConvolution NNReal ENNReal Topology

public section

noncomputable section

namespace Z6

namespace Auxiliary1099

/-- The normalized Dirichlet kernel of the interval `[-L, L]`, at radian frequency `s`. -/
@[expose] def dir (L : ℕ) (s : ℝ) : ℝ :=
  (∑ n ∈ Icc (-(L : ℤ)) L, Real.cos (s * n)) / (2 * (L : ℝ) + 1)

private theorem sum_shifted_interval {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℤ → A) :
    ∑ n ∈ Icc (-(N : ℤ)) N, f n = ∑ j ∈ range (2 * N + 1), f (-(N : ℤ) + (j : ℤ)) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [h]
  rfl

private theorem card_icc (L : ℕ) : ((Icc (-(L : ℤ)) L).card : ℝ) = 2 * (L : ℝ) + 1 := by
  have h : (Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  exact_mod_cast h

theorem dir_eq_sin_div (L : ℕ) (s : ℝ) (hs : Real.sin (s / 2) ≠ 0) :
    dir L s = Real.sin ((2 * (L : ℝ) + 1) * s / 2) / ((2 * (L : ℝ) + 1) * Real.sin (s / 2)) := by
  have hw : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
  have h := Real.sin_mul_sum_cos (2 * L + 1) s (-s * (L : ℝ))
  push_cast at h
  have hcenter : (2 * (L : ℝ) + 1 - 1) * s / 2 + -s * (L : ℝ) = 0 := by ring
  rw [hcenter, Real.cos_zero, mul_one] at h
  unfold dir
  rw [sum_shifted_interval]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast]
  have arg (j : ℕ) : s * (-(L : ℝ) + (j : ℝ)) = s * j + -s * (L : ℝ) := by ring
  simp only [arg]
  rw [div_eq_div_iff hw (mul_ne_zero hw hs)]
  linear_combination (2 * (L : ℝ) + 1) * h

theorem dir_zero (L : ℕ) : dir L 0 = 1 := by
  unfold dir
  rw [sum_shifted_interval]
  simp [show (2 * (L : ℝ) + 1) ≠ 0 by positivity]

private theorem abs_sum_cos_le_card (S : Finset ℤ) (s : ℝ) :
    |∑ n ∈ S, Real.cos (s * n)| ≤ (S.card : ℝ) := calc
  _ ≤ ∑ n ∈ S, |Real.cos (s * n)| := abs_sum_le_sum_abs _ _
  _ ≤ ∑ _n ∈ S, (1 : ℝ) := sum_le_sum fun n _ => Real.abs_cos_le_one _
  _ = _ := by simp

theorem abs_dir_le_one (L : ℕ) (s : ℝ) : |dir L s| ≤ 1 := by
  have hw : 0 < 2 * (L : ℝ) + 1 := by positivity
  rw [dir, abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul]
  exact (abs_sum_cos_le_card (Icc (-(L : ℤ)) L) s).trans_eq (card_icc L)

private theorem sum_sq_centeredInterval (N : ℕ) :
    ∑ n ∈ Icc (-(N : ℤ)) N, (n : ℝ) ^ 2 =
      (2 * (N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) + 1) / 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Icc (-(N : ℤ)) N)) := by
      ext n
      simp only [mem_Icc, mem_insert]
      push_cast
      omega
    have hbot : -((N + 1 : ℕ) : ℤ) ∉ insert ((N + 1 : ℕ) : ℤ) (Icc (-(N : ℤ)) N) := by
      simp only [mem_insert, mem_Icc]
      push_cast
      omega
    have htop : ((N + 1 : ℕ) : ℤ) ∉ Icc (-(N : ℤ)) N := by
      simp only [mem_Icc]
      push_cast
      omega
    rw [hset, sum_insert hbot, sum_insert htop, ih]
    push_cast
    ring

private theorem cos_le_one_sub_sq_div_eight {x : ℝ} (hx : |x| ≤ 1) :
    Real.cos x ≤ 1 - x ^ 2 / 8 := by
  have hc : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (by positivity)).2
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
    linarith
  have h := Real.cos_le_one_sub_mul_cos_sq (hx.trans (by linarith only [Real.pi_gt_three]))
  linarith only [h, mul_le_mul_of_nonneg_right hc (sq_nonneg x)]

theorem dir_bounds_of_small (L : ℕ) (s : ℝ) (hs : |s| * (L : ℝ) ≤ 1) :
    1 / 2 ≤ dir L s ∧ dir L s ≤ Real.exp ((-(L : ℝ) ^ 2 / 24) * s ^ 2) := by
  let S := Icc (-(L : ℤ)) L
  have hw : 0 < 2 * (L : ℝ) + 1 := by positivity
  have hcard : (S.card : ℝ) = 2 * (L : ℝ) + 1 := card_icc L
  have harg (n : ℤ) (hn : n ∈ S) : |s * n| ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    have habs : |(n : ℝ)| ≤ (L : ℝ) := abs_le.2 ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left habs (abs_nonneg _)).trans hs
  have hlow (n : ℤ) (hn : n ∈ S) : (1 : ℝ) / 2 ≤ Real.cos (s * n) := by
    have hsq : (s * n : ℝ) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq.mpr (by simpa using harg n hn) : (s * n : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2)
    linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := s * (n : ℝ))]
  have hupp (n : ℤ) (hn : n ∈ S) :
      Real.cos (s * n) ≤ 1 - (s ^ 2 / 8) * (n : ℝ) ^ 2 := by
    simpa only [mul_pow, div_mul_eq_mul_div] using cos_le_one_sub_sq_div_eight (harg n hn)
  have hlo := sum_le_sum hlow
  have hhi := sum_le_sum hupp
  simp only [sum_const, nsmul_eq_mul, hcard] at hlo
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard, ← mul_sum] at hhi
  rw [show (∑ n ∈ S, (n : ℝ) ^ 2) = _ from sum_sq_centeredInterval L] at hhi
  change 1 / 2 ≤ (∑ n ∈ S, Real.cos (s * n)) / (2 * (L : ℝ) + 1) ∧ _
  constructor
  · exact (le_div_iff₀ hw).2 (by linarith only [hlo])
  · have hquad : dir L s ≤ 1 + (-(L : ℝ) ^ 2 / 24) * s ^ 2 := by
      apply (div_le_iff₀ hw).2
      nlinarith only [hhi, mul_nonneg (mul_nonneg hw.le (show 0 ≤ (L : ℝ) by positivity))
        (sq_nonneg s)]
    exact hquad.trans (by linarith only [Real.add_one_le_exp ((-(L : ℝ) ^ 2 / 24) * s ^ 2)])

private theorem abs_dir_le_half (L : ℕ) (s : ℝ)
    (hs : |s| ≤ Real.pi) (h : 4 ≤ |s| * (L : ℝ)) : |dir L s| ≤ 1 / 2 := by
  have hsabs : |s / 2| ≤ Real.pi / 2 := by
    simpa [abs_div] using div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2)
  have hsin := Real.mul_abs_le_abs_sin hsabs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  have hcoeff : (1 : ℝ) / 2 ≤ 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).2 (by linarith only [Real.pi_lt_four])
  have hsl : |s| / 4 ≤ |Real.sin (s / 2)| := by
    linarith only [hsin, mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ |s| / 2 by positivity)]
  have hw : 0 < 2 * (L : ℝ) + 1 := by positivity
  have hden : 2 ≤ (2 * (L : ℝ) + 1) * |Real.sin (s / 2)| := calc
    _ ≤ (2 * (L : ℝ)) * (|s| / 4) := by nlinarith only [h]
    _ ≤ _ := mul_le_mul (by linarith) hsl (by positivity) hw.le
  have hn : Real.sin (s / 2) ≠ 0 := by
    intro hz
    norm_num [hz] at hden
  rw [dir_eq_sin_div L s hn, abs_div, abs_mul, abs_of_pos hw,
    div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hden)]
  linarith only [hden, Real.abs_sin_le_one ((2 * (L : ℝ) + 1) * s / 2)]

private theorem abs_dir_gap_mid (L : ℕ) (hL : 8 ≤ L) (s : ℝ)
    (hl : 1 ≤ |s| * (L : ℝ)) (hu : |s| * (L : ℝ) ≤ 4) :
    |dir L s| ≤ 1 - 1 / 16000 := by
  let M : ℕ := L / 4
  have hM₁ : (L : ℝ) ≤ 8 * (M : ℝ) := by
    have h : L ≤ 8 * M := by omega
    exact_mod_cast h
  have hM₂ : 4 * (M : ℝ) ≤ L := by
    have h : 4 * M ≤ L := by omega
    exact_mod_cast h
  have hmlo : 1 / 8 ≤ |s| * (M : ℝ) := by
    nlinarith only [hl, mul_le_mul_of_nonneg_left hM₁ (abs_nonneg s)]
  have hmhi : |s| * (M : ℝ) ≤ 1 := by
    nlinarith only [hu, mul_le_mul_of_nonneg_left hM₂ (abs_nonneg s)]
  have hhalf := dir_bounds_of_small M s hmhi
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hmlo 2
  rw [mul_pow, sq_abs] at hsq
  have hexp : Real.exp (-(1 / 1536 : ℝ)) ≤ 1 - 1 / 2000 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (1 / 1536)]
  have hMgap : |dir M s| ≤ 1 - 1 / 2000 := by
    rw [abs_of_nonneg (le_trans (by norm_num) hhalf.1)]
    exact hhalf.2.trans ((Real.exp_le_exp.mpr (by nlinarith only [hsq])).trans hexp)
  have hsub : Icc (-(M : ℤ)) M ⊆ Icc (-(L : ℤ)) L := by
    intro n hn
    simp only [mem_Icc] at hn ⊢
    omega
  have hw : 0 < 2 * (L : ℝ) + 1 := by positivity
  have hwm : 0 < 2 * (M : ℝ) + 1 := by positivity
  have hinner : |∑ n ∈ Icc (-(M : ℤ)) M, Real.cos (s * n)| ≤
      (1 - 1 / 2000) * (2 * (M : ℝ) + 1) := by
    rwa [dir, abs_div, abs_of_pos hwm, div_le_iff₀ hwm] at hMgap
  have hcard : (((Icc (-(L : ℤ)) L \ Icc (-(M : ℤ)) M).card : ℕ) : ℝ) =
      (2 * (L : ℝ) + 1) - (2 * (M : ℝ) + 1) := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_icc, card_icc]
  have htri : |∑ n ∈ Icc (-(L : ℤ)) L, Real.cos (s * n)| ≤
      ((2 * (L : ℝ) + 1) - (2 * (M : ℝ) + 1)) + (1 - 1 / 2000) * (2 * (M : ℝ) + 1) := by
    rw [← sum_sdiff hsub]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_sum_cos_le_card _ s).trans_eq hcard) hinner)
  rw [dir, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  linarith only [htri, hM₁]

/-- `1 - cos s ≥ 2 s² / π²` for `|s| ≤ π`. -/
private theorem one_sub_cos_ge {s : ℝ} (hs : |s| ≤ Real.pi) :
    4 * s ^ 2 / Real.pi ^ 2 ≤ 2 * (1 - Real.cos s) := by
  have hsabs : |s / 2| ≤ Real.pi / 2 := by
    simpa [abs_div] using div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2)
  have hsin := Real.mul_abs_le_abs_sin hsabs
  have hc : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    have h2 := Real.sin_sq_add_cos_sq (s / 2)
    have := Real.cos_two_mul (s / 2)
    rw [show 2 * (s / 2) = s by ring] at this
    nlinarith only [this, h2]
  rw [hc]
  have h1 : (2 / Real.pi * |s / 2|) ^ 2 ≤ Real.sin (s / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (s / 2))]
    exact pow_le_pow_left₀ (by positivity) hsin 2
  have h2 : (2 / Real.pi * |s / 2|) ^ 2 = s ^ 2 / Real.pi ^ 2 := by
    rw [mul_pow, sq_abs, div_pow]
    field_simp
  have : 4 * s ^ 2 / Real.pi ^ 2 = 4 * (s ^ 2 / Real.pi ^ 2) := by ring
  rw [this]
  nlinarith only [h1, h2]

/-- A coordinate with `1 ≤ |s| L` gives a gap for the (signed) kernel. -/
theorem dir_le_of_far (L : ℕ) (hL : 1 ≤ L) (s : ℝ)
    (hs : |s| ≤ Real.pi) (h : 1 ≤ |s| * (L : ℝ)) : dir L s ≤ 1 - 1 / 16000 := by
  by_cases h8 : 8 ≤ L
  · refine (le_abs_self _).trans ?_
    by_cases hsmall : |s| * (L : ℝ) ≤ 4
    · exact abs_dir_gap_mid L h8 s h hsmall
    · exact (abs_dir_le_half L s hs (le_of_not_ge hsmall)).trans (by norm_num)
  · -- `1 - dir ≥ (2/N)(1 - cos s)` since all other terms are nonnegative
    have hL7 : (L : ℝ) ≤ 7 := by exact_mod_cast (by omega : L ≤ 7)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hw : 0 < 2 * (L : ℝ) + 1 := by positivity
    have hs2 : 1 / 49 ≤ s ^ 2 := by
      have : 1 / 7 ≤ |s| := by
        by_contra hc
        push Not at hc
        have := mul_le_mul_of_nonneg_left hL7 (abs_nonneg s)
        linarith only [hc, h, this]
      have := pow_le_pow_left₀ (by norm_num) this 2
      rw [sq_abs] at this
      linarith
    have hpi := one_sub_cos_ge hs
    have hπ : Real.pi ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
      linarith
    have hpos : 0 < Real.pi ^ 2 := by positivity
    have hq : 4 * s ^ 2 / Real.pi ^ 2 ≥ 4 * (1 / 49) / 16 := by
      rw [ge_iff_le, le_div_iff₀ hpos]
      nlinarith only [hs2, hπ, sq_nonneg s]
    -- Σ_{n ∈ [-L, L]} (1 - cos(s n)) ≥ 2 (1 - cos s)
    have hsub : ({1, -1} : Finset ℤ) ⊆ Icc (-(L : ℤ)) L := by
      intro n hn
      simp only [mem_insert, mem_singleton] at hn
      simp only [mem_Icc]
      omega
    have hsum : 2 * (1 - Real.cos s) ≤ ∑ n ∈ Icc (-(L : ℤ)) L, (1 - Real.cos (s * n)) := by
      have h1 := sum_le_sum_of_subset_of_nonneg hsub
        (f := fun n : ℤ => 1 - Real.cos (s * n)) (fun n _ _ => by
          linarith only [Real.cos_le_one (s * n)])
      rw [sum_pair (by norm_num)] at h1
      simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg, Real.cos_neg] at h1
      linarith only [h1]
    rw [sum_sub_distrib] at hsum
    simp only [sum_const, nsmul_eq_mul, mul_one, card_icc] at hsum
    have hN : 2 * (L : ℝ) + 1 ≤ 15 := by linarith
    have hd : dir L s = (∑ n ∈ Icc (-(L : ℤ)) L, Real.cos (s * n)) / (2 * (L : ℝ) + 1) := rfl
    rw [hd, div_le_iff₀ hw]
    have : 2 * (1 - Real.cos s) ≥ 4 * (1 / 49) / 16 := by linarith only [hpi, hq]
    nlinarith only [hsum, this, hN]

theorem dir_abs (L : ℕ) (s : ℝ) : dir L |s| = dir L s := by
  unfold dir
  congr 1
  rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h]
    symm
    apply Finset.sum_equiv (Equiv.neg ℤ) (by intro n; simp only [mem_Icc, Equiv.neg_apply]; omega)
    intro n _
    simp

theorem dir_ge_neg_half (L : ℕ) (s : ℝ) (hs : |s| ≤ Real.pi) : -(1 / 2 : ℝ) ≤ dir L s := by
  have heven : dir L s = dir L |s| := (dir_abs L s).symm
  rw [heven]
  have hs' : |(|s|)| ≤ Real.pi := by rwa [abs_abs]
  set t := |s| with ht
  have ht0 : 0 ≤ t := abs_nonneg s
  have htπ : t ≤ Real.pi := hs
  have hw : 0 < 2 * (L : ℝ) + 1 := by positivity
  rcases ht0.eq_or_lt with h0 | hpos
  · rw [← h0, dir_zero]; norm_num
  have hsin2 : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith)
  rw [dir_eq_sin_div L t hsin2.ne']
  by_cases hbig : 2 * Real.pi ≤ (2 * (L : ℝ) + 1) * t
  · have hj : 2 / Real.pi * (t / 2) ≤ Real.sin (t / 2) := by
      have := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
      exact this
    have hden : 0 < (2 * (L : ℝ) + 1) * Real.sin (t / 2) := by positivity
    have hlow : -1 ≤ Real.sin ((2 * (L : ℝ) + 1) * t / 2) := Real.neg_one_le_sin _
    rw [le_div_iff₀ hden]
    have h3 : 2 ≤ (2 * (L : ℝ) + 1) * Real.sin (t / 2) := by
      have h4 : (2 * (L : ℝ) + 1) * (2 / Real.pi * (t / 2)) ≤
          (2 * (L : ℝ) + 1) * Real.sin (t / 2) := mul_le_mul_of_nonneg_left hj hw.le
      have h5 : 2 ≤ (2 * (L : ℝ) + 1) * (2 / Real.pi * (t / 2)) := by
        have : (2 * (L : ℝ) + 1) * (2 / Real.pi * (t / 2)) =
            (2 * (L : ℝ) + 1) * t / Real.pi := by field_simp
        rw [this, le_div_iff₀ Real.pi_pos]
        linarith
      linarith
    nlinarith only [h3, hlow]
  · push Not at hbig
    have hnn : 0 ≤ Real.sin ((2 * (L : ℝ) + 1) * t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have : 0 ≤ Real.sin ((2 * (L : ℝ) + 1) * t / 2) / ((2 * (L : ℝ) + 1) * Real.sin (t / 2)) :=
      div_nonneg hnn (by positivity)
    linarith

theorem one_sub_dir_le (L : ℕ) (hL : 1 ≤ L) (s : ℝ) : 1 - dir L s ≤ (L : ℝ) ^ 2 * s ^ 2 / 3 := by
  have hw : 0 < 2 * (L : ℝ) + 1 := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : ∀ n ∈ Icc (-(L : ℤ)) L, 1 - Real.cos (s * n) ≤ s ^ 2 / 2 * (n : ℝ) ^ 2 := by
    intro n _
    have := Real.one_sub_sq_div_two_le_cos (x := s * (n : ℝ))
    nlinarith only [this]
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, ← mul_sum, sum_sq_centeredInterval] at h2
  simp only [sum_const, nsmul_eq_mul, mul_one, card_icc] at h2
  have hd : dir L s = (∑ n ∈ Icc (-(L : ℤ)) L, Real.cos (s * n)) / (2 * (L : ℝ) + 1) := rfl
  have : 1 - dir L s = ((2 * (L : ℝ) + 1) - ∑ n ∈ Icc (-(L : ℤ)) L, Real.cos (s * n)) /
      (2 * (L : ℝ) + 1) := by
    rw [hd]; field_simp
  rw [this, div_le_iff₀ hw]
  have h3 : 0 ≤ s ^ 2 * (L : ℝ) * ((L : ℝ) - 1) := by
    have : 0 ≤ (L : ℝ) - 1 := by linarith
    positivity
  nlinarith only [h2, h3, hw]

/-- The symbol of the interaction at radian frequency `s`, in terms of the Dirichlet kernels. -/
@[expose] def jr (L : ℕ) (s : Fin 6 → ℝ) : ℝ :=
  ((2 * (L : ℝ) + 1) ^ 6 * ∏ i, dir L (s i) - 1) / ((2 * (L : ℝ) + 1) ^ 6 - 1)

theorem two_L_pow_ge (L : ℕ) (hL : 1 ≤ L) : (729 : ℝ) ≤ (2 * (L : ℝ) + 1) ^ 6 := by
  have : (3 : ℝ) ≤ 2 * L + 1 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  calc (729 : ℝ) = 3 ^ 6 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 6

theorem abs_prod_dir_le (L : ℕ) (s : Fin 6 → ℝ) : |∏ i, dir L (s i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => abs_dir_le_one L _)

theorem prod_dir_ge (L : ℕ) (s : Fin 6 → ℝ) (hs : ∀ i, |s i| ≤ Real.pi) :
    -(1 / 2 : ℝ) ≤ ∏ i, dir L (s i) := by
  by_cases h : ∀ i, 0 ≤ dir L (s i)
  · have := Finset.prod_nonneg (fun i (_ : i ∈ (univ : Finset (Fin 6))) => h i)
    linarith
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h1 := dir_ge_neg_half L (s i) (hs i)
    have h2 : |∏ j, dir L (s j)| ≤ 1 / 2 := by
      rw [← Finset.mul_prod_erase univ (fun j => dir L (s j)) (mem_univ i), abs_mul,
        Finset.abs_prod]
      have hrest : ∏ j ∈ univ.erase i, |dir L (s j)| ≤ 1 :=
        prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => abs_dir_le_one L _)
      have : |dir L (s i)| ≤ 1 / 2 := by rw [abs_of_neg hi]; linarith
      exact (mul_le_of_le_one_right (abs_nonneg _) hrest).trans this
    exact (abs_le.mp h2).1

theorem prod_dir_le_of_far (L : ℕ) (hL : 1 ≤ L) (s : Fin 6 → ℝ) (hs : ∀ i, |s i| ≤ Real.pi)
    (i : Fin 6) (hi : 1 ≤ |s i| * (L : ℝ)) : ∏ j, dir L (s j) ≤ 1 - 1 / 16000 := by
  have h1 := dir_le_of_far L hL (s i) (hs i) hi
  have h2 := dir_ge_neg_half L (s i) (hs i)
  have h3 : |dir L (s i)| ≤ 1 - 1 / 16000 := abs_le.mpr ⟨by linarith, h1⟩
  refine (le_abs_self _).trans ?_
  rw [← Finset.mul_prod_erase univ (fun j => dir L (s j)) (mem_univ i), abs_mul, Finset.abs_prod]
  have hrest : ∏ j ∈ univ.erase i, |dir L (s j)| ≤ 1 :=
    prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => abs_dir_le_one L _)
  exact (mul_le_of_le_one_right (abs_nonneg _) hrest).trans h3

theorem prod_dir_small (L : ℕ) (s : Fin 6 → ℝ) (hs : ∀ i, |s i| * (L : ℝ) ≤ 1) :
    (1 / 2 : ℝ) ^ 6 ≤ ∏ i, dir L (s i) ∧
      ∏ i, dir L (s i) ≤ Real.exp ((-(L : ℝ) ^ 2 / 24) * ∑ i, s i ^ 2) := by
  have hu i := dir_bounds_of_small L (s i) (hs i)
  have hu₀ i : 0 ≤ dir L (s i) := le_trans (by norm_num) (hu i).1
  constructor
  · simpa using (prod_le_prod₀ (s := univ) (f := fun _ : Fin 6 => (1 / 2 : ℝ))
      (fun _ _ => by norm_num) fun i _ => (hu i).1)
  · rw [Finset.mul_sum, Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => hu₀ i) (fun i _ => (hu i).2)

theorem one_sub_prod_le {ι : Type*} (t : Finset ι) (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∀ i, x i ≤ 1) : 1 - ∏ i ∈ t, x i ≤ ∑ i ∈ t, (1 - x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hp0 : 0 ≤ ∏ i ∈ t, x i := prod_nonneg fun i _ => h0 i
    have hp1 : ∏ i ∈ t, x i ≤ 1 := prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i
    nlinarith [h0 a, h1 a]

theorem exp_neg_ge (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h := Real.add_one_le_exp x
  have hpos := Real.exp_pos x
  have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hneg := Real.exp_pos (-x)
  nlinarith [mul_le_mul_of_nonneg_left h hneg.le]

theorem one_sub_jr (L : ℕ) (hL : 1 ≤ L) (s : Fin 6 → ℝ) :
    1 - jr L s = (2 * (L : ℝ) + 1) ^ 6 * (1 - ∏ i, dir L (s i)) / ((2 * (L : ℝ) + 1) ^ 6 - 1) := by
  have := two_L_pow_ge L hL
  have hne : (2 * (L : ℝ) + 1) ^ 6 - 1 ≠ 0 := by linarith
  unfold jr
  generalize (2 * (L : ℝ) + 1) ^ 6 = A at *
  generalize ∏ i, dir L (s i) = P
  field_simp
  ring

theorem jr_le_prod (L : ℕ) (hL : 1 ≤ L) (s : Fin 6 → ℝ) : jr L s ≤ ∏ i, dir L (s i) := by
  have hA := two_L_pow_ge L hL
  have h1 : ∏ i, dir L (s i) ≤ 1 := (le_abs_self _).trans (abs_prod_dir_le L s)
  have := one_sub_jr L hL s
  have hpos : 0 < (2 * (L : ℝ) + 1) ^ 6 - 1 := by linarith
  have h2 : 0 ≤ 1 - jr L s - (1 - ∏ i, dir L (s i)) := by
    rw [this]
    rw [show (2 * (L : ℝ) + 1) ^ 6 * (1 - ∏ i, dir L (s i)) / ((2 * (L : ℝ) + 1) ^ 6 - 1) -
      (1 - ∏ i, dir L (s i)) = (1 - ∏ i, dir L (s i)) / ((2 * (L : ℝ) + 1) ^ 6 - 1) by
      field_simp; ring]
    exact div_nonneg (by linarith) hpos.le
  linarith

theorem jr_ge (L : ℕ) (hL : 1 ≤ L) (s : Fin 6 → ℝ) (hs : ∀ i, |s i| ≤ Real.pi) :
    -(51 / 100 : ℝ) ≤ jr L s := by
  have hA := two_L_pow_ge L hL
  have h := prod_dir_ge L s hs
  have hpos : 0 < (2 * (L : ℝ) + 1) ^ 6 - 1 := by linarith
  unfold jr
  rw [le_div_iff₀ hpos]
  nlinarith only [h, hA]

theorem jr_small (L : ℕ) (hL : 1 ≤ L) (s : Fin 6 → ℝ) (hs : ∀ i, |s i| * (L : ℝ) ≤ 1) :
    0 ≤ jr L s ∧ jr L s ≤ Real.exp ((-(L : ℝ) ^ 2 / 24) * ∑ i, s i ^ 2) := by
  have hA := two_L_pow_ge L hL
  have h := prod_dir_small L s hs
  have hpos : 0 < (2 * (L : ℝ) + 1) ^ 6 - 1 := by linarith
  refine ⟨?_, (jr_le_prod L hL s).trans h.2⟩
  unfold jr
  apply div_nonneg _ hpos.le
  have : (1 / 2 : ℝ) ^ 6 = 1 / 64 := by norm_num
  nlinarith only [h.1, hA, this]

theorem jr_far (L : ℕ) (hL : 1 ≤ L) (s : Fin 6 → ℝ) (hs : ∀ i, |s i| ≤ Real.pi)
    (i : Fin 6) (hi : 1 ≤ |s i| * (L : ℝ)) : |jr L s| ≤ 1 - 1 / 16000 := by
  have h1 := (jr_le_prod L hL s).trans (prod_dir_le_of_far L hL s hs i hi)
  have h2 := jr_ge L hL s hs
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem d_bounds (L : ℕ) (hL : 1 ≤ L) (s : Fin 6 → ℝ) :
    1 - ∏ i, dir L (s i) ≤ 1 - jr L s ∧ 1 - jr L s ≤ (1 - ∏ i, dir L (s i)) * (729 / 728) := by
  have hA := two_L_pow_ge L hL
  have h1 : ∏ i, dir L (s i) ≤ 1 := (le_abs_self _).trans (abs_prod_dir_le L s)
  have hpos : 0 < (2 * (L : ℝ) + 1) ^ 6 - 1 := by linarith
  rw [one_sub_jr L hL s]
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith only [h1, hA]
  · rw [div_le_iff₀ hpos]
    have : 0 ≤ 1 - ∏ i, dir L (s i) := by linarith
    nlinarith only [this, hA]

private theorem sum_exp_interval (L : ℕ) (s : ℝ) :
    ∑ n ∈ Icc (-(L : ℤ)) L, Complex.exp (((s * n : ℝ) : ℂ) * Complex.I) =
      (((2 * (L : ℝ) + 1) * dir L s : ℝ) : ℂ) := by
  let S := Icc (-(L : ℤ)) L
  have hneg : ∀ n, n ∈ S ↔ -n ∈ S := by
    intro n
    simp only [S, mem_Icc]
    omega
  have hsin : ∑ n ∈ S, Real.sin (s * n) = 0 := by
    have h : ∑ n ∈ S, Real.sin (s * n) = ∑ n ∈ S, -Real.sin (s * n) := by
      apply Finset.sum_equiv (Equiv.neg ℤ) hneg
      intro n _
      simp
    rw [Finset.sum_neg_distrib] at h
    linarith
  have hw : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
  rw [dir, mul_div_cancel₀ _ hw]
  change ∑ n ∈ S, Complex.exp (((s * n : ℝ) : ℂ) * Complex.I) =
    ((∑ n ∈ S, Real.cos (s * n) : ℝ) : ℂ)
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Complex.ofReal_sum, hsin, Complex.ofReal_zero, zero_mul, add_zero]

/-- The punctured box. -/
@[expose] def box (L : ℕ) : Finset (Fin 6 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 6 => Icc (-(L : ℤ)) L).erase 0

theorem mem_box (L : ℕ) (z : Fin 6 → ℤ) :
    z ∈ box L ↔ z ≠ 0 ∧ ∀ i, |z i| ≤ (L : ℤ) := by
  simp only [box, Finset.mem_erase, Fintype.mem_piFinset, mem_Icc, abs_le]

theorem interaction_eq_box (L : ℕ) (z : Fin 6 → ℤ) :
    interaction L z = if z ∈ box L then entryJ L else 0 := by
  rw [interaction_eq_ite]
  simp only [mem_box]

theorem jhat_lift (L : ℕ) (hL : 1 ≤ L) (x : Fin 6 → ℝ) :
    (∑' z : Fin 6 → ℤ, (interaction L z : ℂ) * mFourier z (fun i => (x i : UnitAddCircle))) =
      ((jr L (fun i => 2 * Real.pi * x i) : ℝ) : ℂ) := by
  classical
  set B := Fintype.piFinset fun _ : Fin 6 => Icc (-(L : ℤ)) L with hB
  have h0 : (0 : Fin 6 → ℤ) ∈ B := by
    simp [hB, Fintype.mem_piFinset]
  have hA := two_L_pow_ge L hL
  have hj : entryJ L = (((2 * (L : ℝ) + 1) ^ 6 - 1)⁻¹ : ℝ) := by
    rw [entryJ, rangeCount_cast]
  have hfull : ∑ z ∈ B, mFourier z (fun i => (x i : UnitAddCircle)) =
      (((2 * (L : ℝ) + 1) ^ 6 * ∏ i, dir L (2 * Real.pi * x i) : ℝ) : ℂ) := by
    simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [hB, Finset.sum_prod_piFinset (Icc (-(L : ℤ)) L) (fun (i : Fin 6) (n : ℤ) =>
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x i : ℂ)))]
    have : ∀ i : Fin 6, ∑ n ∈ Icc (-(L : ℤ)) L,
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x i : ℂ)) =
          (((2 * (L : ℝ) + 1) * dir L (2 * Real.pi * x i) : ℝ) : ℂ) := by
      intro i
      rw [← sum_exp_interval]
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      push_cast
      ring
    simp only [this, ← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hsum : (∑' z : Fin 6 → ℤ, (interaction L z : ℂ) * mFourier z (fun i => (x i : UnitAddCircle)))
      = ∑ z ∈ box L, (entryJ L : ℂ) * mFourier z (fun i => (x i : UnitAddCircle)) := by
    rw [tsum_eq_sum (s := box L)]
    · apply Finset.sum_congr rfl
      intro z hz
      simp [interaction_eq_box, hz]
    · intro z hz
      simp [interaction_eq_box, hz]
  rw [hsum, ← Finset.mul_sum, box, Finset.sum_erase_eq_sub h0, hfull]
  have hz : mFourier (0 : Fin 6 → ℤ) (fun i => (x i : UnitAddCircle)) = 1 := by
    rw [mFourier_zero]; rfl
  rw [hz, jr, hj]
  push_cast
  have hne : ((2 * (L : ℂ) + 1) ^ 6 - 1) ≠ 0 := by
    have : (((2 * (L : ℝ) + 1) ^ 6 - 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : (2 * (L : ℝ) + 1) ^ 6 - 1 ≠ 0)
    simpa using this
  field_simp

end Auxiliary1099

end Z6
