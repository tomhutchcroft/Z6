module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-! # Coefficient extraction by forward differences -/

public section

namespace Z6

namespace Auxiliary12

open Finset

private lemma poly_diff (n : ℕ) (c : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * n.choose k) •
      (∑ j ∈ range (n + 1), c j * (k : ℝ) ^ j) = c n * (n.factorial : ℝ) := by
  have h : (fwdDiff 1)^[n] (fun r : ℝ => ∑ j ∈ range (n + 1), c j * r ^ j) =
      fun _ => c n * (n.factorial : ℝ) := by
    have e : (fun r : ℝ => ∑ j ∈ range (n + 1), c j * r ^ j) =
        ∑ j ∈ range (n + 1), c j • (fun r : ℝ => r ^ j) := by
      ext r; simp [Finset.sum_apply]
    rw [e, fwdDiff_iter_finsetSum, sum_range_succ, sum_eq_zero (fun i hi => ?_), zero_add,
      fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
    · ext x; simp
    · rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (mem_range.1 hi), smul_zero]
  have := congrFun h 0
  rw [fwdDiff_iter_eq_sum_shift] at this
  simpa using this

private lemma key (n : ℕ) {f : ℝ → ℝ} {ε K u : ℝ}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc 0 1))
    (hε : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ ε)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin (n + 1) f (Set.Icc 0 1) x| ≤ K)
    (hu : 0 < u) (hnu : (n : ℝ) * u ≤ 1) :
    u ^ n * |iteratedDerivWithin n f (Set.Icc 0 1) 0| ≤
      2 ^ n * ε + 2 ^ n * (K * ((n : ℝ) * u) ^ (n + 1) / (n.factorial : ℝ)) := by
  have hf' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f (Set.Icc 0 1) := by simpa using hf
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 h0)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 h0)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  set d : ℕ → ℝ := fun j => iteratedDerivWithin j f (Set.Icc 0 1) 0 with hd
  set c : ℕ → ℝ := fun j => d j * u ^ j / (j.factorial : ℝ) with hc
  set s : ℕ → ℝ := fun k => (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) with hs
  have hnode : ∀ k ∈ range (n + 1), (k : ℝ) * u ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
    exact ⟨by positivity, by nlinarith⟩
  have hR : ∀ k ∈ range (n + 1),
      |f ((k : ℝ) * u) - ∑ j ∈ range (n + 1), c j * (k : ℝ) ^ j| ≤
        K * ((n : ℝ) * u) ^ (n + 1) / (n.factorial : ℝ) := by
    intro k hk
    have h1 := taylor_mean_remainder_bound (f := f) (a := 0) (b := 1) (C := K) (x := (k : ℝ) * u)
      (n := n) hf' (hnode k hk) hK
    rw [taylor_within_apply] at h1
    have e : ∑ j ∈ range (n + 1), (((j.factorial : ℝ)⁻¹ * ((k : ℝ) * u - 0) ^ j) •
        iteratedDerivWithin j f (Set.Icc 0 1) 0) = ∑ j ∈ range (n + 1), c j * (k : ℝ) ^ j := by
      refine sum_congr rfl fun j _ => ?_
      simp only [hc, hd, smul_eq_mul, sub_zero, mul_pow]
      field_simp
    rw [e, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
    have : ((k : ℝ) * u - 0) ^ (n + 1) ≤ ((n : ℝ) * u) ^ (n + 1) := by
      rw [sub_zero]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    gcongr
  have hsum := poly_diff n c
  have hS : ∑ k ∈ range (n + 1), s k * f ((k : ℝ) * u) =
      c n * (n.factorial : ℝ) + ∑ k ∈ range (n + 1), s k *
        (f ((k : ℝ) * u) - ∑ j ∈ range (n + 1), c j * (k : ℝ) ^ j) := by
    rw [← hsum]
    simp only [zsmul_eq_mul, hs, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, mul_sub, sum_sub_distrib]
    ring
  have hcn : c n * (n.factorial : ℝ) = d n * u ^ n := by
    simp only [hc]; field_simp
  have habs : ∀ k, |s k| = (n.choose k : ℝ) := by
    intro k; simp [hs, abs_mul]
  have hch : ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have h1 : |∑ k ∈ range (n + 1), s k * f ((k : ℝ) * u)| ≤ 2 ^ n * ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hch, sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [abs_mul, habs]
    exact mul_le_mul_of_nonneg_left (hε _ (hnode k hk)) (by positivity)
  have h2 : |∑ k ∈ range (n + 1), s k *
      (f ((k : ℝ) * u) - ∑ j ∈ range (n + 1), c j * (k : ℝ) ^ j)| ≤
      2 ^ n * (K * ((n : ℝ) * u) ^ (n + 1) / (n.factorial : ℝ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hch, sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [abs_mul, habs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR k hk) (by positivity) |>.trans_eq (by ring)
  have h3 : d n * u ^ n = ∑ k ∈ range (n + 1), s k * f ((k : ℝ) * u) -
      ∑ k ∈ range (n + 1), s k *
        (f ((k : ℝ) * u) - ∑ j ∈ range (n + 1), c j * (k : ℝ) ^ j) := by
    rw [← hcn]; linarith
  have h4 : u ^ n * |d n| = |d n * u ^ n| := by
    rw [abs_mul, abs_of_pos (pow_pos hu n), mul_comm]
  show u ^ n * |d n| ≤ _
  rw [h4, h3]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end Auxiliary12

/-- **Coefficient extraction by forward differences.** For `n ≥ 1` there is `C_n` such that a
`C^(n+1)` function on `[0,1]` with `|f| ≤ ε` and `|f^(n+1)| ≤ K` has `|f^(n)(0)| ≤ C_n K
ε^(1/(n+1))`. This assumes also `ε ≤ K` and `1 ≤ K`. The spacing `u = (ε/K)^(1/(n+1))/n` keeps the
difference nodes in `[0, 1]` when `ε ≤ K`, and the argument gives `C_n K^(n/(n+1)) ε^(1/(n+1))`,
which is at most the stated bound when `K ≥ 1`. -/
theorem forward_difference_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (ε K : ℝ),
      ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc 0 1) → 0 ≤ ε → ε ≤ K → 1 ≤ K →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ ε) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin (n + 1) f (Set.Icc 0 1) x| ≤ K) →
      |iteratedDerivWithin n f (Set.Icc 0 1) 0| ≤ C * K * ε ^ (1 / ((n : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨2 ^ (n + 1) * (n : ℝ) ^ n, by positivity, fun f ε K hf hε0 hεK hK1 hfε hfK => ?_⟩
  have hK0 : 0 < K := by linarith
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  set d := iteratedDerivWithin n f (Set.Icc 0 1) 0 with hd
  rcases hε0.eq_or_lt with hε | hε
  · -- the case `ε = 0`
    subst hε
    have hA : ∀ u : ℝ, 0 < u → (n : ℝ) * u ≤ 1 → |d| ≤ (2 ^ n * K * (n : ℝ) ^ (n + 1)) * u := by
      intro u hu hnu
      have h := Auxiliary12.key n hf hfε hfK hu hnu
      have hun : 0 < u ^ n := pow_pos hu n
      have h2 : 2 ^ n * (K * ((n : ℝ) * u) ^ (n + 1) / (n.factorial : ℝ)) ≤
          2 ^ n * (K * ((n : ℝ) * u) ^ (n + 1)) := by
        rw [mul_div_assoc']
        exact div_le_self (by positivity) hfac
      have h3 : u ^ n * |d| ≤ u ^ n * ((2 ^ n * K * (n : ℝ) ^ (n + 1)) * u) := by
        calc u ^ n * |d| ≤ _ := h
          _ ≤ 2 ^ n * (K * ((n : ℝ) * u) ^ (n + 1)) := by linarith
          _ = _ := by ring
      exact le_of_mul_le_mul_left h3 hun
    have hz : (0 : ℝ) ^ (1 / ((n : ℝ) + 1)) = 0 := Real.zero_rpow (by positivity)
    rw [hz, mul_zero]
    by_contra hcon
    have hcon := not_le.1 hcon
    set A := 2 ^ n * K * (n : ℝ) ^ (n + 1) with hAdef
    have hA0 : 0 ≤ A := by positivity
    set u := min (1 / (n : ℝ)) (|d| / (2 * (A + 1))) with hu
    have hu0 : 0 < u := lt_min (by positivity) (by positivity)
    have hu1 : (n : ℝ) * u ≤ 1 := by
      calc (n : ℝ) * u ≤ n * (1 / (n : ℝ)) := by gcongr; exact min_le_left _ _
        _ = 1 := by field_simp
    have h1 := hA u hu0 hu1
    have h2 : u ≤ |d| / (2 * (A + 1)) := min_le_right _ _
    have h3 : A * u ≤ A * (|d| / (2 * (A + 1))) := by gcongr
    have h4 : A * (|d| / (2 * (A + 1))) < |d| := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- the case `0 < ε`
    set p : ℝ := 1 / ((n : ℝ) + 1) with hp
    have hp0 : 0 ≤ p := by positivity
    set t : ℝ := (ε / K) ^ p with ht
    have hq0 : 0 ≤ ε / K := by positivity
    have ht0 : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have ht1 : t ≤ 1 := Real.rpow_le_one hq0 ((div_le_one hK0).2 hεK) hp0
    have htn : t ^ (n + 1) = ε / K := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hq0, hp]
      have : 1 / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1 := by
        push_cast; field_simp
      rw [this, Real.rpow_one]
    have hεt : ε = K * t ^ (n + 1) := by
      rw [htn]; field_simp
    set u := t / n with hu
    have hu0 : 0 < u := by positivity
    have hnu : (n : ℝ) * u = t := by rw [hu]; field_simp
    have h := Auxiliary12.key n hf hfε hfK hu0 (by rw [hnu]; exact ht1)
    rw [hnu] at h
    have hun : u ^ n = t ^ n / (n : ℝ) ^ n := by rw [hu, div_pow]
    have h2 : 2 ^ n * ε + 2 ^ n * (K * t ^ (n + 1) / (n.factorial : ℝ)) ≤
        2 ^ (n + 1) * (K * t ^ (n + 1)) := by
      have : K * t ^ (n + 1) / (n.factorial : ℝ) ≤ K * t ^ (n + 1) :=
        div_le_self (by positivity) hfac
      have h2n : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
      have := mul_le_mul_of_nonneg_left this h2n.le
      rw [hεt, pow_succ 2 n]
      linarith
    have htpos : 0 < t ^ n := pow_pos ht0 n
    have hnpos : 0 < (n : ℝ) ^ n := pow_pos hn0 n
    have h3 : |d| ≤ 2 ^ (n + 1) * (n : ℝ) ^ n * (K * t) := by
      have h4 : t ^ n / (n : ℝ) ^ n * |d| ≤ t ^ n / (n : ℝ) ^ n *
          (2 ^ (n + 1) * (n : ℝ) ^ n * (K * t)) := by
        rw [hun] at h
        refine h.trans (h2.trans (le_of_eq ?_))
        field_simp
        ring
      exact le_of_mul_le_mul_left h4 (by positivity)
    have h5 : t ≤ ε ^ p := by
      rw [ht, Real.div_rpow hε.le hK0.le]
      have : (1 : ℝ) ≤ K ^ p := Real.one_le_rpow hK1 hp0
      exact div_le_self (by positivity) this
    calc |d| ≤ 2 ^ (n + 1) * (n : ℝ) ^ n * (K * t) := h3
      _ ≤ 2 ^ (n + 1) * (n : ℝ) ^ n * (K * ε ^ p) := by gcongr
      _ = 2 ^ (n + 1) * (n : ℝ) ^ n * K * ε ^ p := by ring

end Z6
