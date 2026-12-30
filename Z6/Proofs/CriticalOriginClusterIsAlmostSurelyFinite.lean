module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw

/-!
# No infinite cluster at criticality

The infinite-cluster event is contained in every event that the cluster has at least m sites. The
tail bound tends to zero, so the measure vanishes.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6
namespace Auxiliary796

private lemma tail_ratio_tendsto (C : ℝ) :
    Tendsto (fun m : ℕ => C * (Real.log m / 2) ^ (2 / 7 : ℝ) / Real.sqrt m) atTop (nhds 0) := by
  have h0 : Tendsto (fun m : ℕ => C * ((m : ℝ) ^ (-(3 / 14 : ℝ)))) atTop (nhds 0) := by
    have := (tendsto_rpow_neg_atTop (y := 3 / 14) (by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa using this.const_mul C
  have hle : ∀ m : ℕ, 1 ≤ m → (Real.log m / 2) ^ (2 / 7 : ℝ) / Real.sqrt m
      ≤ (m : ℝ) ^ (-(3 / 14 : ℝ)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℝ) < m := by linarith
    have hlog0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    have hlog : Real.log m / 2 ≤ m := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have h1 : (Real.log m / 2) ^ (2 / 7 : ℝ) ≤ (m : ℝ) ^ (2 / 7 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hlog (by norm_num)
    have h2 : (m : ℝ) ^ (-(3 / 14 : ℝ)) = (m : ℝ) ^ (2 / 7 : ℝ) / Real.sqrt m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hpos]
      norm_num
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
  rcases le_total 0 C with hC | hC
  · refine squeeze_zero' ?_ ?_ h0
    · filter_upwards with m
      exact div_nonneg (mul_nonneg hC (Real.rpow_nonneg (by
        rcases Nat.eq_zero_or_pos m with h | h
        · simp [h]
        · exact div_nonneg (Real.log_natCast_nonneg m) (by norm_num)) _)) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hle m hm) hC
  · have h0' : Tendsto (fun m : ℕ => -C * ((m : ℝ) ^ (-(3 / 14 : ℝ)))) atTop (nhds 0) := by
      have := h0.neg
      simpa [neg_mul] using this
    have key : Tendsto (fun m : ℕ => -C * (Real.log m / 2) ^ (2 / 7 : ℝ) / Real.sqrt m)
        atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ h0'
      · filter_upwards with m
        exact div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by
          rcases Nat.eq_zero_or_pos m with h | h
          · simp [h]
          · exact div_nonneg (Real.log_natCast_nonneg m) (by norm_num)) _)) (Real.sqrt_nonneg _)
      · filter_upwards [eventually_ge_atTop 1] with m hm
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hle m hm) (by linarith)
    have := key.neg
    simpa [neg_mul, neg_div] using this

end Auxiliary796

theorem critical_origin_cluster_is_almost_surely_finite_of_inputs
    (h_critical_truncated_cluster_mean_and_tail_upper_bounds :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
        ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
          let ell := (Real.log m / 2) ^ (2 / 7 : ℝ)
          (∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
              ∂percolationMeasure L βc) ≤ C * Real.sqrt m * ell ∧
          percolationMeasure L βc {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
            ENNReal.ofReal (C * ell / Real.sqrt m)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      percolationMeasure L βc {ω | (cluster ω 0).encard = ⊤} = 0 := by
  obtain ⟨L₀, hL⟩ := h_critical_truncated_cluster_mean_and_tail_upper_bounds
  refine ⟨L₀, fun L hLL => ?_⟩
  obtain ⟨βc, h1, h2, C, _, m₀, _, hm⟩ := hL L hLL
  refine ⟨βc, h1, h2, ?_⟩
  refine le_antisymm ?_ bot_le
  have hT : Tendsto (fun m : ℕ => ENNReal.ofReal (C * (Real.log m / 2) ^ (2 / 7 : ℝ) / Real.sqrt m))
      atTop (nhds 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (Auxiliary796.tail_ratio_tendsto C)
    rw [ENNReal.ofReal_zero] at this
    exact this
  refine ge_of_tendsto hT ?_
  filter_upwards [eventually_ge_atTop m₀] with m hmm
  refine le_trans (measure_mono ?_) (hm m hmm).2
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hω]
  exact le_top

end Z6
