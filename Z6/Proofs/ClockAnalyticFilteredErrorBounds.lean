module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Transfer of a filtered error (conditional on the two-constants bound)

Cauchy estimates on the disk of radius one thirty-second give the filtered bounds from the
two-constants bound on that disk.
-/

public section

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff
open scoped NNReal ENNReal Topology ContDiff

namespace Z6

namespace Auxiliary690

private lemma cauchy_iter (E : ℂ → ℂ) (B : ℝ)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall (1 / 4 : ℂ) (1 / 8)))
    (hB : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 32), ‖E z‖ ≤ B) (n : ℕ) :
    ‖iteratedDeriv n E (1 / 4 : ℂ)‖ ≤ (n.factorial : ℝ) * B * 32 ^ n := by
  have hd : DiffContOnCl ℂ E (Metric.ball (1 / 4 : ℂ) (1 / 32)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact (hE.differentiableOn).mono (Metric.closedBall_subset_closedBall (by norm_num))
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (1 / 4 : ℂ))
    (R := 1 / 32) (C := B) n (by norm_num) hd
    (fun z hz => hB z (Metric.sphere_subset_closedBall hz))
  calc _ ≤ _ := this
    _ = _ := by rw [one_div, inv_pow, div_inv_eq_mul]

private lemma norm_filter (m n : ℕ) (E : ℂ → ℂ) (B : ℝ)
    (h : ‖iteratedDeriv n E (1 / 4 : ℂ)‖ ≤ (n.factorial : ℝ) * B * 32 ^ n)
    (f : ℂ → ℂ) (hf : iteratedDeriv m f (1 / 4 : ℂ) = iteratedDeriv n E (1 / 4 : ℂ)) :
    ‖clockFilter m f‖ ≤ (1 / 4 : ℝ) ^ m / (m.factorial : ℝ) *
      ((n.factorial : ℝ) * B * 32 ^ n) := by
  unfold clockFilter
  rw [norm_smul, hf, norm_div, norm_pow]
  simp only [norm_neg, norm_div, norm_one, Complex.norm_natCast]
  have : ‖(4 : ℂ)‖ = 4 := by simp
  rw [this]
  gcongr

end Auxiliary690

theorem clock_analytic_filtered_error_bounds_of_inputs
    (h_clock_two_constants_inner_disk_bound : ∀ (E : ℂ → ℂ) (M ε : ℝ)
      (_ : AnalyticOnNhd ℂ E (Metric.closedBall (1 / 4 : ℂ) (1 / 8)))
      (_ : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8), ‖E z‖ ≤ M)
      (_ : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε),
      ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 32), ‖E z‖ ≤ Real.sqrt (M * ε))
    (E : ℂ → ℂ) (M ε : ℝ)
    (m : ℕ) (hm : 1 ≤ m)
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall (1 / 4 : ℂ) (1 / 8)))
    (hM : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8), ‖E z‖ ≤ M)
    (hε : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) :
    ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε) ∧
    ‖clockFilter m (deriv E)‖ ≤ 32 * ((m : ℝ) + 1) * 8 ^ m * Real.sqrt (M * ε) := by
  have hB := h_clock_two_constants_inner_disk_bound E M ε hE hM hε
  set B := Real.sqrt (M * ε) with hBdef
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  constructor
  · have := Auxiliary690.norm_filter m m E B (Auxiliary690.cauchy_iter E B hE hB m) E rfl
    refine this.trans (le_of_eq ?_)
    field_simp
    rw [show (32 : ℝ) ^ m = 4 ^ m * 8 ^ m by rw [← mul_pow]; norm_num, one_div, inv_pow]
    field_simp
  · have := Auxiliary690.norm_filter m (m + 1) E B (Auxiliary690.cauchy_iter E B hE hB (m + 1)) (deriv E)
      (by rw [iteratedDeriv_succ'])
    refine this.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    rw [show (32 : ℝ) ^ (m + 1) = 4 ^ m * 8 ^ m * 32 by
      rw [pow_succ, ← mul_pow]; norm_num, one_div, inv_pow]
    field_simp

end Z6
