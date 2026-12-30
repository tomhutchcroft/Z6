module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.Rerooting
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2

/-!
# Capped volume marks

A test that ignores the vertex labels has the labelled weight with marks `a` equal to the product
of the cluster sizes to the powers `a` times the unmarked weight; a cap on the normalized volumes
then bounds the marked exposure measure by `c^n` times the unmarked one.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
namespace Z6
namespace Auxiliary2976.AlternatingCycleLocalPathTestBound

theorem prod_tsum_w {n : ℕ} {X : Fin n → Type*} (w : (i : Fin n) → X i → ℝ≥0∞) :
    (∑' u : (i : Fin n) → X i, ∏ i, w i (u i)) = ∏ i, ∑' x, w i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv X).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    exact ENNReal.tsum_mul_right

theorem count_marks {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset (Fin 6 → ℤ)) :
    (∑' v : (i : Fin n) → Fin (a i) → Fin 6 → ℤ,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) =
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i := by
  classical
  rw [prod_tsum_w (fun i (v : Fin (a i) → Fin 6 → ℤ) =>
    ∏ s, if v s ∈ A i then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_tsum_w (fun (_ : Fin (a i)) (x : Fin 6 → ℤ) => if x ∈ A i then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_sum (s := A i) (fun x hx => ite_eq_right_iff.2 fun h => absurd h hx)]
  simp

theorem labelledWeight_marks (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (F0 : (Fin g.n → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) →
      (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    labelledWeight L g a (fun η A ℓ _ => F0 η A ℓ) η A =
      (∏ i, ((A i).card : ℝ≥0∞) ^ a i) *
        labelledWeight L g (fun _ => 0) (fun η A ℓ _ => F0 η A ℓ) η A := by
  classical
  have h0 := count_marks (fun _ : Fin g.n => 0) A
  simp only [pow_zero, Finset.prod_const_one] at h0
  unfold labelledWeight
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ℓ => ?_
  have hL : ∀ b : Fin g.n → ℕ, (∑' v : (i : Fin g.n) → Fin (b i) → Fin 6 → ℤ,
      (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) * F0 η A ℓ) =
      (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) * F0 η A ℓ *
        ∏ i, ((A i).card : ℝ≥0∞) ^ b i := by
    intro b
    simp_rw [mul_assoc, mul_comm (∏ i, ∏ s, _) (F0 η A ℓ), ← mul_assoc]
    rw [ENNReal.tsum_mul_left, ← count_marks b A, ← ENNReal.tsum_mul_left]
  rw [hL a, hL (fun _ => 0)]
  simp only [pow_zero, Finset.prod_const_one, mul_one]
  ring

end Auxiliary2976.AlternatingCycleLocalPathTestBound
end Z6
