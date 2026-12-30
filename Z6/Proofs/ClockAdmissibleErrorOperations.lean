module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-!
# Closure of the clock admissible error class under operations

Sums, polynomial factors, exponential factors and square roots of admissible errors are again
bounded by admissible errors, via explicit term lists.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators ContDiff
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary715

private lemma sqrt_list_sum_le {ι : Type*} (l : List ι) (g : ι → ℝ) (hg : ∀ a, 0 ≤ g a) :
    Real.sqrt (l.map g).sum ≤ (l.map fun a => Real.sqrt (g a)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hS : 0 ≤ (t.map g).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact hg b)
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) ih), ?_⟩
    have h1 := Real.sq_sqrt (hg a)
    have h2 := Real.sq_sqrt hS
    have h3 := Real.sqrt_nonneg (g a)
    have h4 := Real.sqrt_nonneg (t.map g).sum
    nlinarith [mul_nonneg h3 h4, mul_nonneg h3 (sub_nonneg.2 ih), mul_nonneg h4 (sub_nonneg.2 ih)]

end Auxiliary715

theorem clock_admissible_error_operations (e e' : List ClockErrorTerm)
    (p : ℝ≥0) (A : Set.Ici (1 : ℝ)) :
    ∃ eAdd ePow eExp eSqrt : List ClockErrorTerm,
      ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, 0 < x →
        let E := clockAdmissibleError e m x
        let E' := clockAdmissibleError e' m x
        E + E' ≤ clockAdmissibleError eAdd m x ∧
        (m : ℝ) ^ (p : ℝ) * E ≤ clockAdmissibleError ePow m x ∧
        (A : ℝ) ^ m * E ≤ clockAdmissibleError eExp m x ∧
        (0 ≤ E → Real.sqrt E ≤ clockAdmissibleError eSqrt m x) := by
  refine ⟨e ++ e', e.map fun a => { a with power := a.power + p },
    e.map fun a => { a with base := ⟨(a.base : ℝ) * (A : ℝ),
      one_le_mul_of_one_le_of_one_le a.base.2 A.2⟩ },
    e.map fun a => ClockErrorTerm.mk (Real.sqrt |a.coefficient|) (a.power / 2)
      ⟨Real.sqrt (a.base : ℝ), by
        exact Real.one_le_sqrt.2 a.base.2⟩
      ⟨(a.exponent : ℝ) / 2, half_pos a.exponent.2⟩, ?_⟩
  intro m hm x hx
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [clockAdmissibleError, List.map_append, List.sum_append]
  · unfold clockAdmissibleError
    rw [← List.sum_map_mul_left, List.map_map]
    refine le_of_eq (congrArg _ (List.map_congr_left fun a _ => ?_))
    simp only [Function.comp, NNReal.coe_add]
    rw [Real.rpow_add hm0]
    ring
  · unfold clockAdmissibleError
    rw [← List.sum_map_mul_left, List.map_map]
    refine le_of_eq (congrArg _ (List.map_congr_left fun a _ => ?_))
    simp only [Function.comp]
    rw [mul_pow]
    ring
  · intro hE
    unfold clockAdmissibleError at hE ⊢
    set f : ClockErrorTerm → ℝ := fun a => a.coefficient * (m : ℝ) ^ (a.power : ℝ) *
      (a.base : ℝ) ^ m * x ^ (a.exponent : ℝ) with hf
    have hle : (e.map f).sum ≤ (e.map fun a => |f a|).sum := by
      apply List.sum_le_sum
      intro a _
      exact le_abs_self _
    have hnn : ∀ a, 0 ≤ |f a| := fun a => abs_nonneg _
    calc Real.sqrt (e.map f).sum ≤ Real.sqrt (e.map fun a => |f a|).sum :=
          Real.sqrt_le_sqrt hle
      _ ≤ (e.map fun a => Real.sqrt |f a|).sum := Auxiliary715.sqrt_list_sum_le e _ hnn
      _ = _ := by
        rw [List.map_map]
        refine congrArg _ (List.map_congr_left fun a _ => ?_)
        have h1 : 0 ≤ (m : ℝ) ^ (a.power : ℝ) := by positivity
        have h2 : 0 ≤ (a.base : ℝ) ^ m := pow_nonneg (by linarith [a.base.2.out]) _
        have h3 : 0 ≤ x ^ (a.exponent : ℝ) := by positivity
        have hb : (0 : ℝ) ≤ (a.base : ℝ) := by linarith [a.base.2.out]
        simp only [Function.comp, hf, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity)]
        have e1 : Real.sqrt ((m : ℝ) ^ (a.power : ℝ)) = (m : ℝ) ^ ((a.power / 2 : ℝ≥0) : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm0.le]; push_cast; ring_nf
        have e2 : Real.sqrt ((a.base : ℝ) ^ m) = (Real.sqrt (a.base : ℝ)) ^ m := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hb, ← Real.rpow_mul hb, mul_comm]
        have e3 : Real.sqrt (x ^ (a.exponent : ℝ)) = x ^ ((a.exponent : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; ring_nf
        rw [e1, e2, e3]

end Z6
