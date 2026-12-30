module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-!
# Product identities for the clock filter

clk:filter-identities
-/

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6

namespace Auxiliary673

/-- Derivatives of an inverse power of an affine function. -/
private theorem iter_inv_pow (r : ℝ) (k n : ℕ) (x : ℝ) (hx : 1 + x * r ≠ 0) :
    iteratedDeriv n (fun z : ℝ => ((1 + z * r) ^ k)⁻¹) =ᶠ[nhds x]
      fun z => (-r) ^ n * (k.ascFactorial n : ℝ) * ((1 + z * r) ^ (k + n))⁻¹ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hopen : ∀ᶠ y in nhds x, 1 + y * r ≠ 0 :=
      (by fun_prop : ContinuousAt (fun y : ℝ => 1 + y * r) x).eventually_ne hx
    have h1 : iteratedDeriv (n + 1) (fun z : ℝ => ((1 + z * r) ^ k)⁻¹) =ᶠ[nhds x]
        deriv (fun z => (-r) ^ n * (k.ascFactorial n : ℝ) * ((1 + z * r) ^ (k + n))⁻¹) := by
      rw [iteratedDeriv_succ]
      exact (ih x hx).deriv
    refine h1.trans ?_
    filter_upwards [hopen] with y hy
    have hd : HasDerivAt (fun z : ℝ => 1 + z * r) r y := by
      simpa using ((hasDerivAt_id y).mul_const r).const_add 1
    have hp : HasDerivAt (fun z : ℝ => ((1 + z * r) ^ (k + n))⁻¹)
        (-(((k + n : ℕ) : ℝ) * (1 + y * r) ^ (k + n - 1) * r) / ((1 + y * r) ^ (k + n)) ^ 2) y :=
      (hd.pow (k + n)).inv (pow_ne_zero _ hy)
    have := (hp.const_mul ((-r) ^ n * (k.ascFactorial n : ℝ))).deriv
    rw [this]
    rw [Nat.ascFactorial_succ]
    rcases Nat.eq_zero_or_pos (k + n) with h0 | hpos
    · have hk : k = 0 := by omega
      have hn : n = 0 := by omega
      subst hk; subst hn
      simp
    · obtain ⟨c, hc⟩ : ∃ c, k + n = c + 1 := ⟨k + n - 1, by omega⟩
      have e : k + (n + 1) = c + 2 := by omega
      rw [e, hc]
      simp only [Nat.cast_mul, Nat.cast_succ]
      have hc' : (k : ℝ) + n = c + 1 := by exact_mod_cast hc
      rw [show (c + 1 : ℕ) - 1 = c by omega]
      generalize 1 + y * r = s at *
      have hs : s ^ (c + 2) = s ^ c * s ^ 2 := by ring
      have hs' : (s ^ (c + 1)) ^ 2 = s ^ c * s ^ 2 * s ^ c * s ^ 0 := by ring
      rw [hs, hs']
      have h2 : s ^ c ≠ 0 := pow_ne_zero _ hy
      field_simp
      ring

private theorem iter_poly (P : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun z : ℝ => P.eval z) = fun z => (Polynomial.derivative^[n] P).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Function.iterate_succ_apply']
    exact (Polynomial.deriv _)

private theorem decomp (r : ℝ) (hr : 0 < r) (j : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree < max j 1 ∧ ∀ z : ℝ, 1 + z * r ≠ 0 →
      (-z) ^ j * (1 + z * r)⁻¹ = (r ^ j)⁻¹ * (1 + z * r)⁻¹ + P.eval z := by
  induction j with
  | zero => exact ⟨0, by simp, fun z _ => by simp⟩
  | succ j ih =>
    obtain ⟨P, hP, h⟩ := ih
    refine ⟨Polynomial.C r⁻¹ * (P - (-Polynomial.X) ^ j), ?_, fun z hz => ?_⟩
    · have h1 : (P - (-Polynomial.X : Polynomial ℝ) ^ j).natDegree ≤ j := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · have := le_max_left j 1
          have := le_max_right j 1
          omega
        · refine (Polynomial.natDegree_pow_le).trans ?_
          simp
      have h2 := Polynomial.natDegree_C_mul_le r⁻¹ (P - (-Polynomial.X : Polynomial ℝ) ^ j)
      have := le_max_left (j + 1) 1
      omega
    · have hr0 : r ≠ 0 := hr.ne'
      have e : (-z) ^ (j + 1) * (1 + z * r)⁻¹ =
          r⁻¹ * ((-z) ^ j * (1 + z * r)⁻¹) - r⁻¹ * (-z) ^ j := by
        field_simp
        ring
      rw [e, h z hz]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_neg, Polynomial.eval_X]
      rw [pow_succ]
      field_simp
      ring

private theorem inv_iter_at (r : ℝ) (k m : ℕ) (hs : 1 + (1 / 4 : ℝ) * r ≠ 0) :
    iteratedDeriv m (fun z : ℝ => ((1 + z * r) ^ k)⁻¹) (1 / 4) =
      (-r) ^ m * (k.ascFactorial m : ℝ) * ((1 + (1 / 4 : ℝ) * r) ^ (k + m))⁻¹ :=
  (iter_inv_pow r k m (1 / 4) hs).self_of_nhds

end Auxiliary673

/-- R is positive for the inverse power. The second identity uses the reciprocal of the (k−1)-st
power to encode the exponent 1−k. -/
theorem clock_filter_radial_product_identities (m : ℕ) (hm : 1 ≤ m) :
    ∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
      let g (z : ℝ) := clockRadialKernel z r ^ k
      ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
      clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
      clockFilter m g =
        ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
          ((1 + r / 4) ^ (k - 1))⁻¹ := by
  intro j hj k hk r hr f g
  have hr0 : 0 < r := hr.1
  have hs : 1 + (1 / 4 : ℝ) * r ≠ 0 := by positivity
  have hs' : (1 + (1 / 4 : ℝ) * r) = 1 + r / 4 := by ring
  have hker : ∀ z : ℝ, clockRadialKernel z r = (1 + z * r)⁻¹ := by
    intro z
    simp [clockRadialKernel]
  have hf : f = fun z => (-z) ^ j * (1 + z * r)⁻¹ := by
    funext z; simp only [f, hker]
  have hg : g = fun z => ((1 + z * r) ^ k)⁻¹ := by
    funext z; simp only [g, hker, inv_pow]
  have hinv : ContDiffAt ℝ (m : ℕ) (fun z : ℝ => (1 + z * r)⁻¹) (1 / 4) :=
    ContDiffAt.inv (by fun_prop) hs
  have hcf : ContDiffAt ℝ (m : ℕ) f (1 / 4) := by
    rw [hf]
    exact (by fun_prop : ContDiffAt ℝ (m : ℕ) (fun z : ℝ => (-z) ^ j) (1 / 4)).mul hinv
  have hcg : ContDiffAt ℝ (m : ℕ) g (1 / 4) := by
    rw [hg]
    exact ContDiffAt.inv (by fun_prop) (pow_ne_zero _ hs)
  refine ⟨hcf, hcg, ?_, ?_⟩
  · obtain ⟨P, hP, h⟩ := Auxiliary673.decomp r hr0 j
    have hev : f =ᶠ[nhds (1 / 4 : ℝ)]
        fun z => (r ^ j)⁻¹ * (1 + z * r)⁻¹ + P.eval z := by
      have hopen : ∀ᶠ y in nhds (1 / 4 : ℝ), 1 + y * r ≠ 0 :=
        (by fun_prop : ContinuousAt (fun y : ℝ => 1 + y * r) (1 / 4)).eventually_ne hs
      filter_upwards [hopen] with y hy
      rw [hf]
      exact h y hy
    have hPd : iteratedDeriv m (fun z : ℝ => P.eval z) (1 / 4) = 0 := by
      rw [Auxiliary673.iter_poly]
      have : Polynomial.derivative^[m] P = 0 := by
        apply Polynomial.iterate_derivative_eq_zero
        have := le_max_left j 1
        have h2 : max j 1 ≤ m := max_le hj hm
        omega
      simp [this]
    unfold clockFilter
    have hPc : ContDiffAt ℝ (m : ℕ) (fun z : ℝ => P.eval z) (1 / 4) := by
      have := (Polynomial.contDiff_aeval (𝕜 := ℝ) P (m : ℕ)).contDiffAt (x := (1 / 4 : ℝ))
      simpa [Polynomial.aeval_def] using this
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_add (contDiffAt_const.mul hinv) hPc, hPd,
      iteratedDeriv_const_mul _ hinv]
    have := Auxiliary673.inv_iter_at r 1 m hs
    simp only [pow_one] at this
    rw [this]
    have h1 : (1 : ℕ).ascFactorial m = m.factorial := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose']
      simp
    rw [h1, hs']
    simp only [clockFilterKernel, smul_eq_mul]
    have hm0 : (m.factorial : ℝ) ≠ 0 := by positivity
    have : (1 + r / 4) ≠ 0 := by positivity
    rw [neg_pow r m, show (-1 / 4 : ℝ) = (-1) * (1 / 4) by norm_num, mul_pow]
    have h11 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    generalize (-1 : ℝ) ^ m = a at h11 ⊢
    field_simp
    linear_combination ((m.factorial : ℝ) * r ^ m * (1 / 4) ^ m * (1 + r * (1 / 4)) ^ m *
      (1 + r * (1 / 4))) * h11
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold clockFilter
    rw [hg, Auxiliary673.inv_iter_at r (k' + 1) m hs, hs']
    have h1 : ((k' + 1).ascFactorial m : ℝ) = (m.factorial : ℝ) * ((k' + m).choose m : ℝ) := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose', show k' + 1 + m - 1 = k' + m by omega]
      push_cast
      ring
    have h2 : (m + (k' + 1) - 1).choose (k' + 1 - 1) = (k' + m).choose m := by
      rw [show m + (k' + 1) - 1 = k' + m by omega, Nat.add_sub_cancel, Nat.choose_symm_add]
    rw [h2]
    simp only [clockFilterKernel, smul_eq_mul, Nat.add_sub_cancel]
    rw [h1]
    have hm0 : (m.factorial : ℝ) ≠ 0 := by positivity
    have : (1 + r / 4) ≠ 0 := by positivity
    rw [show k' + 1 + m = (m + 1) + k' by ring]
    rw [neg_pow r m, show (-1 / 4 : ℝ) = (-1) * (1 / 4) by norm_num, mul_pow]
    have h11 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    generalize (-1 : ℝ) ^ m = a at h11 ⊢
    field_simp
    linear_combination (r ^ m * ((k' + m).choose m : ℝ) * (1 / 4) ^ m * (1 + r * (1 / 4)) ^ m *
      (1 + r * (1 / 4)) ^ k' * (1 + r * (1 / 4))) * h11

end Z6
