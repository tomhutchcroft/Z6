module

public import Mathlib

/-! # The iterated dyadic bound (abstract chain) -/

@[expose] public section

open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary523

theorem geo_Ico (h : ℝ≥0∞) (hh : h = 2⁻¹) (n m : ℕ) :
    ∑ k ∈ Finset.Ico n m, h ^ k ≤ 2 * h ^ n := by
  have h1 : ∑ k ∈ Finset.Ico n m, h ^ k = ∑ i ∈ Finset.range (m - n), h ^ (n + i) :=
    Finset.sum_Ico_eq_sum_range _ _ _
  rw [h1]
  calc _ ≤ ∑' i, h ^ (n + i) := sum_le_tsum _
    _ = h ^ n * ∑' i, h ^ i := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun i => by rw [pow_add]
    _ = 2 * h ^ n := by
        rw [ENNReal.tsum_geometric, hh, mul_comm]
        congr 1
        rw [ENNReal.one_sub_inv_two, inv_inv]

theorem dbl_sum (F : ℕ → ℝ≥0∞) (j m : ℕ) :
    ∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ k *
        ∑ n ∈ Finset.range (k + 1), (2⁻¹ : ℝ≥0∞) ^ (j * n) * F n ≤
      2 * ∑ n ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ ((j + 1) * n) * F n := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.range m) (s' := fun n => Finset.Ico n m)
    (by intro k n; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_le_sum fun n _ => ?_
  calc _ = (∑ k ∈ Finset.Ico n m, (2⁻¹ : ℝ≥0∞) ^ k) * ((2⁻¹ : ℝ≥0∞) ^ (j * n) * F n) := by
        rw [Finset.sum_mul]
    _ ≤ (2 * (2⁻¹ : ℝ≥0∞) ^ n) * ((2⁻¹ : ℝ≥0∞) ^ (j * n) * F n) :=
        mul_le_mul_left (geo_Ico _ rfl n m) _
    _ = _ := by rw [add_mul, one_mul, pow_add]; ring

/-- The mass coefficient of the iterated bound. -/
def nuS (θ : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | i + 1 => 2 * θ * (1 + nuS θ i)

/-- The height coefficient of the iterated bound. -/
def kaS (θ : ℝ≥0) : ℕ → ℝ≥0
  | 0 => θ
  | i + 1 => 2 * θ * kaS θ i

theorem chain (θ : ℝ≥0) (Z : ℝ≥0∞) (B : ℕ → ℝ≥0∞) (S : ℕ) (u : ℕ → ℕ → ℝ≥0∞)
    (hS : ∀ m, u S m = B m)
    (hstep : ∀ s < S, ∀ m, u s m ≤ u s 0 +
      θ * ∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ k * u (s + 1) (k + 1))
    (hZ : ∀ s, 1 ≤ s → s < S → u s 0 ≤ Z) :
    ∀ i, i + 1 ≤ S → ∀ m, u (S - (i + 1)) m ≤ u (S - (i + 1)) 0 + nuS θ i * Z +
      kaS θ i * ∑ n ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ ((i + 1) * n) * B (n + 1) := by
  intro i
  induction i with
  | zero =>
    intro hS1 m
    have := hstep (S - 1) (by omega) m
    simp only [show S - 1 + 1 = S by omega, hS] at this
    simpa [nuS, kaS] using this
  | succ j ih =>
    intro hjS m
    have hk := ih (by omega)
    have hsj : S - (j + 1) = (S - (j + 1 + 1)) + 1 := by omega
    have h0 := hstep (S - (j + 1 + 1)) (by omega) m
    rw [← hsj] at h0
    have hZj : u (S - (j + 1)) 0 ≤ Z := hZ (S - (j + 1)) (by omega) (by omega)
    have hbd : ∀ k, u (S - (j + 1)) (k + 1) ≤ (1 + (nuS θ j : ℝ≥0∞)) * Z +
        kaS θ j * ∑ n ∈ Finset.range (k + 1), (2⁻¹ : ℝ≥0∞) ^ ((j + 1) * n) * B (n + 1) :=
      fun k => by
      refine (hk (k + 1)).trans ?_
      have e : (1 + (nuS θ j : ℝ≥0∞)) * Z = Z + nuS θ j * Z := by ring
      rw [e]
      gcongr
    have hgeo : ∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ k ≤ 2 := by
      rw [Finset.range_eq_Ico]
      simpa using geo_Ico _ rfl 0 m
    have hsum : ∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ k * u (S - (j + 1)) (k + 1) ≤
        2 * ((1 + (nuS θ j : ℝ≥0∞)) * Z) + kaS θ j * (2 * ∑ n ∈ Finset.range m,
          (2⁻¹ : ℝ≥0∞) ^ ((j + 1 + 1) * n) * B (n + 1)) := by
      calc _ ≤ ∑ k ∈ Finset.range m, ((2⁻¹ : ℝ≥0∞) ^ k * ((1 + (nuS θ j : ℝ≥0∞)) * Z) +
            kaS θ j * ((2⁻¹ : ℝ≥0∞) ^ k * ∑ n ∈ Finset.range (k + 1),
              (2⁻¹ : ℝ≥0∞) ^ ((j + 1) * n) * B (n + 1))) :=
            Finset.sum_le_sum fun k _ => (mul_le_mul_right (hbd k) _).trans_eq (by ring)
        _ = (∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ k) * ((1 + (nuS θ j : ℝ≥0∞)) * Z) +
            kaS θ j * ∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ k * ∑ n ∈ Finset.range (k + 1),
              (2⁻¹ : ℝ≥0∞) ^ ((j + 1) * n) * B (n + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            exact dbl_sum (fun n => B (n + 1)) (j + 1) m
    calc u (S - (j + 1 + 1)) m ≤ u (S - (j + 1 + 1)) 0 + θ * (2 * ((1 + (nuS θ j : ℝ≥0∞)) * Z) +
          kaS θ j * (2 * ∑ n ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ ((j + 1 + 1) * n) * B (n + 1))) :=
          h0.trans (by gcongr)
      _ = _ := by simp only [nuS, kaS]; push_cast; ring

end Auxiliary523

end Z6

end
