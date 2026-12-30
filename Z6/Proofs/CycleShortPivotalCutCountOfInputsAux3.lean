module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Statements.Interaction

/-!
# Two-contact sums with a function of the two contacts

The two-contact sum of a function of the contact endpoints in the second cluster factors through
the two row sums, and a bound by a cap plus one single-contact tail per contact reduces it to a
single contact weighted by the merge rate.
-/

@[expose] public section

open Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2117

/-- The row sum of the interaction from `A` at the site `y`. -/
noncomputable def rowSum (L : ℕ) (A : Set (Fin 6 → ℤ)) (y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' x : A, ENNReal.ofReal (interaction L (y - x.1))

theorem tsum_const_subtype (S : Set (Fin 6 → ℤ)) (X : ℝ≥0∞) :
    ∑' _s : S, X = (S.encard : ℝ≥0∞) * X := by
  simp [mul_comm]

theorem sum_x_pair (A : Set (Fin 6 → ℤ)) (J : (Fin 6 → ℤ) → ℝ≥0∞)
    (y : Fin 2 → (Fin 6 → ℤ)) :
    ∑' x : Fin 2 → A, ∏ j, J (y j - (x j).1) =
      (∑' a : A, J (y 0 - a.1)) * ∑' a : A, J (y 1 - a.1) := by
  rw [← Equiv.tsum_eq (piFinTwoEquiv fun _ : Fin 2 => A).symm
    (fun x : Fin 2 → A => ∏ j, J (y j - (x j).1))]
  simp only [Fin.prod_univ_two]
  have := tsum_prod (f := fun a b : A => J (y 0 - a.1) * J (y 1 - b.1))
  refine this.trans ?_
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

theorem sum_y_pair (C : Set (Fin 6 → ℤ)) (h : C → C → ℝ≥0∞) :
    ∑' y : Fin 2 → C, h (y 0) (y 1) = ∑' y0 : C, ∑' y1 : C, h y0 y1 := by
  rw [← Equiv.tsum_eq (piFinTwoEquiv fun _ : Fin 2 => C).symm
    (fun y : Fin 2 → C => h (y 0) (y 1))]
  exact tsum_prod (f := h)

theorem contact_sum_eq (L : ℕ) (A C : Set (Fin 6 → ℤ))
    (g : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' (_v : A) (_w : C) (x : Fin 2 → A) (y : Fin 2 → C),
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * g (y 0).val (y 1).val) =
      (A.encard : ℝ≥0∞) * ((C.encard : ℝ≥0∞) *
        ∑' y0 : C, ∑' y1 : C, rowSum L A y0.1 * rowSum L A y1.1 * g y0.1 y1.1) := by
  rw [tsum_const_subtype]
  simp only [tsum_const_subtype]
  congr 2
  rw [tsum_comm]
  have h1 : ∀ y : Fin 2 → C, ∑' x : Fin 2 → A,
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * g (y 0).val (y 1).val =
      rowSum L A (y 0).1 * rowSum L A (y 1).1 * g (y 0).val (y 1).val := by
    intro y
    rw [ENNReal.tsum_mul_right]
    congr 1
    exact sum_x_pair A (fun z => ENNReal.ofReal (interaction L z)) (fun j => (y j).1)
  simp_rw [h1]
  exact sum_y_pair C (fun y0 y1 => rowSum L A y0.1 * rowSum L A y1.1 * g y0.1 y1.1)

theorem rowSum_sum (L : ℕ) (A C : Set (Fin 6 → ℤ)) :
    ∑' y : C, rowSum L A y.1 = mergeRate L A C := by
  unfold rowSum mergeRate
  rw [tsum_comm]

/-- A two-contact sum of `g`, where `g` is bounded by a cap plus one single-contact term per
contact, is bounded by the cap times the two-contact mass plus twice a single contact weighted
by the merge rate. -/
theorem contact_bound (L : ℕ) (A C : Set (Fin 6 → ℤ))
    (g T : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (cap : ℝ≥0∞)
    (hg : ∀ y0 ∈ C, ∀ y1 ∈ C, ∀ w ∈ C, g y0 y1 ≤ cap + T y0 w + T y1 w) :
    (∑' (_v : A) (_w : C) (x : Fin 2 → A) (y : Fin 2 → C),
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * g (y 0).val (y 1).val) ≤
    cap * (∑' (_v : A) (_w : C) (x : Fin 2 → A) (y : Fin 2 → C),
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * (1 : ℝ≥0∞)) +
    2 * ((A.encard : ℝ≥0∞) * (mergeRate L A C *
      ∑' y : C, rowSum L A y.1 * ∑' w : C, T y.1 w.1)) := by
  have h1 := contact_sum_eq L A C (fun _ _ => (1 : ℝ≥0∞))
  rw [contact_sum_eq]
  simp only [mul_one] at h1 ⊢
  rw [h1]
  set U : C → ℝ≥0∞ := fun y => ∑' w : C, T y.1 w.1 with hU
  set a : C → ℝ≥0∞ := fun y => rowSum L A y.1 with ha
  have hpt : ∀ y0 y1 : C, (C.encard : ℝ≥0∞) * g y0.1 y1.1 ≤
      (C.encard : ℝ≥0∞) * cap + U y0 + U y1 := by
    intro y0 y1
    calc (C.encard : ℝ≥0∞) * g y0.1 y1.1 = ∑' _w : C, g y0.1 y1.1 :=
          (tsum_const_subtype C _).symm
      _ ≤ ∑' w : C, (cap + T y0.1 w.1 + T y1.1 w.1) :=
          tsum_le_tsum fun w => hg _ y0.2 _ y1.2 _ w.2
      _ = (C.encard : ℝ≥0∞) * cap + U y0 + U y1 := by
          rw [tsum_add, tsum_add, tsum_const_subtype]
  have hmain : (C.encard : ℝ≥0∞) * ∑' y0 : C, ∑' y1 : C, a y0 * a y1 * g y0.1 y1.1 ≤
      ∑' y0 : C, ∑' y1 : C, a y0 * a y1 * ((C.encard : ℝ≥0∞) * cap + U y0 + U y1) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y0 => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y1 => ?_
    calc (C.encard : ℝ≥0∞) * (a y0 * a y1 * g y0.1 y1.1)
        = a y0 * a y1 * ((C.encard : ℝ≥0∞) * g y0.1 y1.1) := by ring
      _ ≤ _ := mul_le_mul_right (hpt y0 y1) _
  have hsplit : ∑' y0 : C, ∑' y1 : C, a y0 * a y1 * ((C.encard : ℝ≥0∞) * cap + U y0 + U y1) =
      (C.encard : ℝ≥0∞) * cap * (∑' y0 : C, ∑' y1 : C, a y0 * a y1) +
      (∑' y0 : C, a y0 * U y0) * mergeRate L A C +
      mergeRate L A C * ∑' y1 : C, a y1 * U y1 := by
    have hm : ∑' y : C, a y = mergeRate L A C := rowSum_sum L A C
    have e1 : ∀ y0 y1 : C, a y0 * a y1 * ((C.encard : ℝ≥0∞) * cap + U y0 + U y1) =
        (C.encard : ℝ≥0∞) * cap * (a y0 * a y1) + (a y0 * U y0) * a y1 + a y0 * (a y1 * U y1) := by
      intro y0 y1; ring
    simp_rw [e1, tsum_add]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hm]
  calc (A.encard : ℝ≥0∞) * ((C.encard : ℝ≥0∞) *
        ∑' y0 : C, ∑' y1 : C, a y0 * a y1 * g y0.1 y1.1)
      ≤ (A.encard : ℝ≥0∞) * ((C.encard : ℝ≥0∞) * cap * (∑' y0 : C, ∑' y1 : C, a y0 * a y1) +
        (∑' y0 : C, a y0 * U y0) * mergeRate L A C +
        mergeRate L A C * ∑' y1 : C, a y1 * U y1) := by
        rw [← hsplit]
        exact mul_le_mul_right hmain _
    _ = _ := by ring

end Auxiliary2117
end Z6

end
