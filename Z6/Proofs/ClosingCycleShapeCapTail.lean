module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters

/-!
# Tail of the closing cycle shape cap

The switched two-contact test retains the inverse volume until it is combined with the power of
the scaled pivotal distance.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

private theorem cap_tail_bound {z x Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 ≤ z ^ 2 * x - min (z ^ 2 * x) (Λ * z ^ 2) ∧
    z ^ 2 * x - min (z ^ 2 * x) (Λ * z ^ 2) ≤ Λ⁻¹ * (z ^ 2 * x ^ 2) := by
  constructor
  · exact sub_nonneg.mpr (min_le_left _ _)
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [mul_comm Λ, ← mul_min_of_nonneg _ _ (sq_nonneg z), ← mul_sub]
  have h : x - min x Λ ≤ Λ⁻¹ * x ^ 2 := by
    by_cases hx : x ≤ Λ
    · rw [min_eq_left hx, sub_self]
      exact mul_nonneg (inv_nonneg.mpr hΛ₀.le) (sq_nonneg x)
    · have hxΛ : Λ ≤ x := le_of_not_ge hx
      have hx₀ := hΛ₀.le.trans hxΛ
      rw [min_eq_right hxΛ, inv_mul_eq_div]
      apply (le_div_iff₀ hΛ₀).2
      have hm := mul_le_mul_of_nonneg_left hxΛ hx₀
      nlinarith [sq_nonneg Λ]
  calc
    z ^ 2 * (x - min x Λ) ≤ z ^ 2 * (Λ⁻¹ * x ^ 2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg z)
    _ = _ := by ring

private theorem sum_coincident_marks {R : ℕ} [NeZero R] (A : Fin R → Set (Fin 6 → ℤ)) :
    (∏ j, ((A j).encard : ℝ≥0∞) ^ markVector [0, 0] j) =
      ((A 0).encard : ℝ≥0∞) ^ 2 := by
  classical
  rw [Finset.prod_eq_single (0 : Fin R)]
  · simp [markVector]
  · intro j _ hj
    simp [markVector, Ne.symm hj]
  · simp

private theorem volume_weight {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β)
    (x : Finset (Fin 6 → ℤ) → ℝ) (A : Set (Fin 6 → ℤ)) :
    (A.encard : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((finLift x A) ^ 2) =
      ENNReal.ofReal (zetaReal L β ^ 2) *
        finLift (fun B => ENNReal.ofReal (normalizedVolume L β B ^ 2 * (x B) ^ 2)) A := by
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [finLift_coe, normalizedVolume, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp [hζ.ne']
  · simp [finLift, hA]

private theorem switched_weight_le (q p : ℕ) {n a b : ℝ}
    (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℝ) :
    ENNReal.ofReal (n ^ q)⁻¹ * (p.choose q : ℝ≥0∞) *
        ENNReal.ofReal (a / b) * ENNReal.ofReal (v ^ 2) ≤
      ENNReal.ofReal (a * v ^ 2 * b ^ ((q : ℝ) / 2 - 1) *
        ((p : ℝ) / (n * Real.sqrt b)) ^ q) := by
  by_cases hz : b = 0
  · simp only [hz, div_zero, ENNReal.ofReal_zero, mul_zero, zero_mul, zero_le]
  have hc : (p.choose q : ℝ≥0∞) ≤ ENNReal.ofReal ((p : ℝ) ^ q) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← Nat.cast_pow]
    exact_mod_cast Nat.choose_le_pow p q
  calc
    _ ≤ ENNReal.ofReal (n ^ q)⁻¹ * ENNReal.ofReal ((p : ℝ) ^ q) *
          ENNReal.ofReal (a / b) * ENNReal.ofReal (v ^ 2) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc) le_rfl) le_rfl
    _ = ENNReal.ofReal (((p : ℝ) / n) ^ q * (a / b) * v ^ 2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le) _)
        (div_nonneg ha hb)), ENNReal.ofReal_mul (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le) _),
        div_pow, ENNReal.ofReal_div_of_pos (pow_pos hn _), ENNReal.div_eq_inv_mul,
        ENNReal.ofReal_inv_of_pos (pow_pos hn _)]
    _ = _ := by
      congr 1
      have hb₀ : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
      have hs : Real.sqrt b ^ q = b ^ ((q : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hb]
        congr 1
        ring
      simp only [div_pow, mul_pow, hs, Real.rpow_sub_one hz]
      field_simp [hz, hn.ne', (Real.rpow_pos_of_pos hb₀ _).ne']

end Z6

end
