module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The even-power splitting inequality

For `n ≥ 2` and `α > 0` there is a constant `C` depending only on `n` and `α` such that
`‖x + y + z‖ ^ (2 n) ≤ (1 + α) (‖x‖ ^ (2 n) + ‖y‖ ^ (2 n))
  + C (‖z‖ ^ (2 n) + ∑_(j=1)^(n-1) ‖x‖ ^ (2 j) ‖y‖ ^ (2 n - 2 j))`.
The statement is proved in an arbitrary seminormed group, hence in particular in `ℝ⁶`.
-/

public section

open Filter Topology

namespace Z6

namespace EvenPower

private lemma exists_delta (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ N ≤ 1 + ε := by
  have h : Tendsto (fun δ : ℝ => (1 + δ) ^ N) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun δ : ℝ => (1 + δ) ^ N) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have h2 := h.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨r / 2, by positivity, ?_⟩
  have : (1 + r / 2) ^ N < 1 + ε := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  exact this.le

private lemma two_term (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ N ≤ (1 + ε) * u ^ N + K * v ^ N := by
  obtain ⟨δ, hδ, hδε⟩ := exists_delta N hε
  refine ⟨(1 + δ⁻¹) ^ N, fun u v hu hv => ?_⟩
  by_cases h : v ≤ δ * u
  · have h1 : (u + v) ^ N ≤ ((1 + δ) * u) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    have h2 : 0 ≤ (1 + δ⁻¹) ^ N * v ^ N := by positivity
    calc (u + v) ^ N ≤ ((1 + δ) * u) ^ N := h1
      _ = (1 + δ) ^ N * u ^ N := mul_pow _ _ _
      _ ≤ (1 + ε) * u ^ N := by gcongr
      _ ≤ _ := by linarith
  · have h := not_le.1 h
    have h1 : u + v ≤ (1 + δ⁻¹) * v := by
      have : u ≤ δ⁻¹ * v := by
        rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
      linarith
    have h2 : (u + v) ^ N ≤ ((1 + δ⁻¹) * v) ^ N := pow_le_pow_left₀ (by positivity) h1 N
    rw [mul_pow] at h2
    have h3 : 0 ≤ (1 + ε) * u ^ N := by positivity
    linarith

private lemma pair_term (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a + b) ^ (m + 2) ≤ (1 + ε) * (a ^ (m + 2) + b ^ (m + 2)) + K * (a ^ 2 * b ^ m) := by
  obtain ⟨δ, hδ, hδε⟩ := exists_delta (m + 2) hε
  refine ⟨(1 + δ⁻¹) ^ (m + 2), fun a b ha hb => ?_⟩
  have hmix : 0 ≤ (1 + δ⁻¹) ^ (m + 2) * (a ^ 2 * b ^ m) := by positivity
  have hpa : 0 ≤ a ^ (m + 2) := by positivity
  have hpb : 0 ≤ b ^ (m + 2) := by positivity
  by_cases h1 : b ≤ δ * a
  · have h : (a + b) ^ (m + 2) ≤ ((1 + δ) * a) ^ (m + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h' : ((1 + δ) * a) ^ (m + 2) ≤ (1 + ε) * a ^ (m + 2) := by
      rw [mul_pow]; gcongr
    nlinarith
  by_cases h2 : a ≤ δ * b
  · have h : (a + b) ^ (m + 2) ≤ ((1 + δ) * b) ^ (m + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h' : ((1 + δ) * b) ^ (m + 2) ≤ (1 + ε) * b ^ (m + 2) := by
      rw [mul_pow]; gcongr
    nlinarith
  have h1 := not_le.1 h1
  have h2 := not_le.1 h2
  have hA : a + b ≤ (1 + δ⁻¹) * a := by
    have : b ≤ δ⁻¹ * a := by rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    linarith
  have hB : a + b ≤ (1 + δ⁻¹) * b := by
    have : a ≤ δ⁻¹ * b := by rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    linarith
  have hc : 0 ≤ 1 + δ⁻¹ := by positivity
  have e1 : (a + b) ^ 2 ≤ ((1 + δ⁻¹) * a) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
  have e2 : (a + b) ^ m ≤ ((1 + δ⁻¹) * b) ^ m := pow_le_pow_left₀ (by positivity) hB m
  have e3 : (a + b) ^ (m + 2) ≤ (1 + δ⁻¹) ^ (m + 2) * (a ^ 2 * b ^ m) := by
    calc (a + b) ^ (m + 2) = (a + b) ^ 2 * (a + b) ^ m := by rw [pow_add, mul_comm]
      _ ≤ ((1 + δ⁻¹) * a) ^ 2 * ((1 + δ⁻¹) * b) ^ m := by gcongr
      _ = (1 + δ⁻¹) ^ (m + 2) * (a ^ 2 * b ^ m) := by
        rw [mul_pow, mul_pow, pow_add]; ring
  nlinarith

/-- Real form of the even-power inequality. -/
private lemma real_form (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (a + b + c) ^ (m + 2) ≤ (1 + α) * (a ^ (m + 2) + b ^ (m + 2))
        + C * (c ^ (m + 2) + a ^ 2 * b ^ m) := by
  set ε : ℝ := min α 1 / 3 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 3 := by
    rw [hε]; have := min_le_right α 1; linarith
  have hεα : ε ≤ α / 3 := by
    rw [hε]; have := min_le_left α 1; linarith
  obtain ⟨K1, hK1⟩ := two_term (m + 2) hε0
  obtain ⟨K2, hK2⟩ := pair_term m hε0
  refine ⟨max 0 K1 + 2 * max 0 K2, fun a b c ha hb hc => ?_⟩
  have h1 := hK1 (a + b) c (by positivity) hc
  have h2 := hK2 a b ha hb
  have hmix : 0 ≤ a ^ 2 * b ^ m := by positivity
  have hcp : 0 ≤ c ^ (m + 2) := by positivity
  have hs : 0 ≤ a ^ (m + 2) + b ^ (m + 2) := by positivity
  have hK1' : K1 * c ^ (m + 2) ≤ max 0 K1 * c ^ (m + 2) := by gcongr; exact le_max_right _ _
  have hK2' : K2 * (a ^ 2 * b ^ m) ≤ max 0 K2 * (a ^ 2 * b ^ m) := by
    gcongr; exact le_max_right _ _
  have hm1 : 0 ≤ max 0 K1 * c ^ (m + 2) := by positivity
  have hm2 : 0 ≤ max 0 K2 * (a ^ 2 * b ^ m) := by positivity
  have hm3 : 0 ≤ max 0 K1 * (a ^ 2 * b ^ m) := by positivity
  have hm4 : 0 ≤ max 0 K2 * c ^ (m + 2) := by positivity
  have h3 : (1 + ε) * (K2 * (a ^ 2 * b ^ m)) ≤ 2 * max 0 K2 * (a ^ 2 * b ^ m) := by
    have : (1 + ε) * (K2 * (a ^ 2 * b ^ m)) ≤ 2 * (max 0 K2 * (a ^ 2 * b ^ m)) := by
      calc (1 + ε) * (K2 * (a ^ 2 * b ^ m)) ≤ (1 + ε) * (max 0 K2 * (a ^ 2 * b ^ m)) := by
            gcongr
        _ ≤ 2 * (max 0 K2 * (a ^ 2 * b ^ m)) := by gcongr; linarith
    linarith
  have h4 : (1 + ε) * ((1 + ε) * (a ^ (m + 2) + b ^ (m + 2))) ≤
      (1 + α) * (a ^ (m + 2) + b ^ (m + 2)) := by
    have hq : (1 + ε) * (1 + ε) ≤ 1 + α := by nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq hs
  have h5 : (1 + ε) * (a + b) ^ (m + 2) ≤
      (1 + ε) * ((1 + ε) * (a ^ (m + 2) + b ^ (m + 2)) + K2 * (a ^ 2 * b ^ m)) := by
    gcongr
  nlinarith

end EvenPower

/-- Even-power splitting inequality (source `eq:even-power`).

For `n ≥ 2` and `α > 0` there is a constant `C` depending only on `n` and `α` such that for all `x
y z`, `‖x + y + z‖ ^ (2 n) ≤ (1 + α) (‖x‖ ^ (2 n) + ‖y‖ ^ (2 n)) + C (‖z‖ ^ (2 n) + ∑_(j=1)^(n-1)
‖x‖ ^ (2 j) ‖y‖ ^ (2 n - 2 j))`. This holds in any seminormed group `E`, in particular for `E =
ℝ⁶` with the Euclidean norm. -/
theorem even_power_splitting {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, ∀ x y z : E,
      ‖x + y + z‖ ^ (2 * n) ≤ (1 + α) * (‖x‖ ^ (2 * n) + ‖y‖ ^ (2 * n))
        + C * (‖z‖ ^ (2 * n) + ∑ j ∈ Finset.Icc 1 (n - 1), ‖x‖ ^ (2 * j) * ‖y‖ ^ (2 * n - 2 * j)) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 2 := ⟨2 * n - 2, by omega⟩
  obtain ⟨C, hC⟩ := EvenPower.real_form m hα
  refine ⟨C, fun x y z => ?_⟩
  have hsum : ‖x‖ ^ 2 * ‖y‖ ^ m ≤
      ∑ j ∈ Finset.Icc 1 (n - 1), ‖x‖ ^ (2 * j) * ‖y‖ ^ (2 * n - 2 * j) := by
    have h1 : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have := Finset.single_le_sum (f := fun j => ‖x‖ ^ (2 * j) * ‖y‖ ^ (2 * n - 2 * j))
      (fun j _ => by positivity) h1
    have e : 2 * n - 2 * 1 = m := by omega
    simpa [e] using this
  have hC0 : 0 ≤ C := by
    by_contra hneg
    have hneg := not_le.1 hneg
    have := hC 0 0 1 le_rfl le_rfl zero_le_one
    simp at this
    linarith
  have key := hC ‖x‖ ‖y‖ ‖z‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    calc ‖x + y + z‖ ≤ ‖x + y‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by gcongr; exact norm_add_le _ _
  have hpow : ‖x + y + z‖ ^ (m + 2) ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ (m + 2) :=
    pow_le_pow_left₀ (norm_nonneg _) htri _
  have e : ∀ t : ℝ, t ^ (2 * n) = t ^ (m + 2) := fun t => by rw [hm]
  simp only [e]
  have hmono : C * (‖z‖ ^ (m + 2) + ‖x‖ ^ 2 * ‖y‖ ^ m) ≤
      C * (‖z‖ ^ (m + 2) + ∑ j ∈ Finset.Icc 1 (n - 1), ‖x‖ ^ (2 * j) * ‖y‖ ^ (2 * n - 2 * j)) := by
    gcongr
  linarith

end Z6
