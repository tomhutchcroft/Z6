module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

/-!
# Geometric clock filter equals a binomial mass

clk:positive-filter
-/

open MeasureTheory
open MeasureTheory Filter
open MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ContDiff

public section

namespace Z6
namespace Auxiliary672

private noncomputable def D (n : ℝ) (k : ℕ) (x : ℝ) (N : ℕ) : ℝ :=
  N.descFactorial k * (-1 / n) ^ k * (1 - x / n) ^ (N - k)

private lemma D_deriv (n : ℝ) (k N : ℕ) (x : ℝ) :
    HasDerivAt (fun y => D n k y N) (D n (k + 1) x N) x := by
  have h := ((((hasDerivAt_id' x).div_const n).const_sub 1).pow (N - k)).const_mul
    ((N.descFactorial k : ℝ) * (-1 / n) ^ k)
  unfold D
  convert h using 1
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Nat.sub_sub]
  ring

private lemma D_eq (n : ℝ) (k N : ℕ) :
    iteratedDeriv k (fun z : ℝ => clockTest n z N) = fun x => D n k x N := by
  induction k with
  | zero => simp [clockTest, D]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (D_deriv n k N x).deriv

private lemma contDiff_test (n : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ => clockTest n z N) := by
  have : (fun z : ℝ => clockTest n z N) = fun z : ℝ => (1 - z / n) ^ N := by
    funext z; simp [clockTest]
  rw [this]
  fun_prop

private lemma filter_eq (n : ℝ) (hn : 1 ≤ n) (m N : ℕ) :
    clockFilter m (fun z : ℝ => clockTest n z N) =
      (N.choose m : ℝ) * ((4 * n)⁻¹) ^ m * (1 - (4 * n)⁻¹) ^ (N - m) := by
  have hn0 : n ≠ 0 := by positivity
  unfold clockFilter
  rw [D_eq]
  simp only [D, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have : (1 - 1 / 4 / n : ℝ) = 1 - (4 * n)⁻¹ := by field_simp
  rw [this]
  have h2 : ((-1 / 4 : ℝ) ^ m) * ((-1 / n) ^ m) = ((4 * n)⁻¹) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  calc _ = (m.factorial : ℝ) / m.factorial * (N.choose m) * (((-1 / 4 : ℝ) ^ m) * ((-1 / n) ^ m))
        * (1 - (4 * n)⁻¹) ^ (N - m) := by ring
    _ = _ := by rw [div_self hf, h2]; ring

private theorem core (n : ℝ) (hn : 1 ≤ n) (m N : ℕ) (hm : 1 ≤ m) :
    let p : Set.Icc (0 : ℝ) 1 := ⟨(4 * n)⁻¹, by
      constructor
      · exact inv_nonneg.mpr (by linarith)
      · exact inv_le_one_of_one_le₀ (by linarith)⟩
    let f (z : ℝ) := clockTest n z N
    let W := clockFilter m f
    ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧
    W = (N.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m) ∧
    W = (ProbabilityTheory.binomial N p).real {m} ∧
    (N < m → W = 0) ∧ 0 ≤ W ∧ W ≤ 1 := by
  intro p f W
  have _ := hm
  have h1 : W = (N.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m) :=
    filter_eq n hn m N
  have h2 : W = (ProbabilityTheory.binomial N p).real {m} := by
    rw [ProbabilityTheory.binomial_real_singleton]; exact h1
  refine ⟨((contDiff_test n N).of_le (by exact_mod_cast le_top)).contDiffAt, h1, h2, ?_, ?_, ?_⟩
  · intro h
    rw [h1, Nat.choose_eq_zero_of_lt h]; simp
  · rw [h1]; exact ProbabilityTheory.binomial_nonneg
  · rw [h2]; exact measureReal_le_one

end Auxiliary672

/-- The binomial probability is its mass at the singleton m. -/
theorem clock_geometric_filter_binomial_mass_of_inputs
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_stopped_range_smallness :
      ∀ (a : ℝ) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
  ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a)
    (n : ℝ) (hn : 1 ≤ n) (m N : ℕ) (hm : 1 ≤ m) :
    let p : Set.Icc (0 : ℝ) 1 := ⟨(4 * n)⁻¹, by
      constructor
      · exact inv_nonneg.mpr (by linarith)
      · exact inv_le_one_of_one_le₀ (by linarith)⟩
    let f (z : ℝ) := clockTest n z N
    let W := clockFilter m f
    ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧
    W = (N.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m) ∧
    W = (ProbabilityTheory.binomial N p).real {m} ∧
    (N < m → W = 0) ∧ 0 ≤ W ∧ W ≤ 1 := by
  have _ := h_clock_stopped_scale_consequences
  have _ := h_stopped_range_smallness
  exact Auxiliary672.core n hn m N hm

end Z6
