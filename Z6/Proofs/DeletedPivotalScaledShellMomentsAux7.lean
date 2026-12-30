module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux5
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux6

/-! # Bin and tail integrals for the deleted pivotal scaled shell moments -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary529

theorem bin_integral (L : ℕ) (β : ℝ≥0) (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ)
    (a : ℝ) (ha : 0 ≤ a) (R : ℝ) (hR : 0 < R) (j : ℕ) (hβ : 0 < (β : ℝ))
    (hP1 : (∫⁻ ω in {ω : Bond → Bool | ((clusterOff S ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : clusterOff S ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt S ω) u v /
            (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 * Real.exp 1) * Z6.offMoment L β S 1 u) :
    (∫⁻ ω, {ω : Bond → Bool | ((clusterOff S ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}.indicator
        (fun ω => ∑' v : clusterOff S ω u,
          ENNReal.ofReal ((a * (pivotalDist (closeAt S ω) u v : ℝ)) ^ (2 * j)))
        ω ∂percolationMeasure L β) ≤
      ENNReal.ofReal (R ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j))) *
        (ENNReal.ofReal (2 * Real.exp 1) * Z6.offMoment L β S 1 u) := by
  set E : Set (Bond → Bool) := {ω : Bond → Bool | ((clusterOff S ω u).encard : ℝ≥0∞) ≤
    ENNReal.ofReal R} with hE
  have hEm : MeasurableSet E :=
    measurableSet_le (measurable_encard_clusterOff' S u) measurable_const
  set c : ℝ := R ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ ω, E.indicator (fun ω => ∑' v : clusterOff S ω u,
        ENNReal.ofReal ((a * (pivotalDist (closeAt S ω) u v : ℝ)) ^ (2 * j))) ω ≤
      ENNReal.ofReal c * E.indicator (fun ω => ∑' v : clusterOff S ω u,
        ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt S ω) u v /
          (4 * Real.sqrt R)))) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, ← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro v
      dsimp only
      rw [← ENNReal.ofReal_mul hc0]
      apply ENNReal.ofReal_le_ofReal
      have hd : (0 : ℝ) ≤ (pivotalDist (closeAt S ω) u v : ℝ) := by positivity
      have key := pow_two_mul_le_exp a (pivotalDist (closeAt S ω) u v : ℝ) R (β : ℝ) j ha hd hR hβ
      have hexp : c * Real.exp ((β : ℝ) * a * (pivotalDist (closeAt S ω) u v : ℝ) /
            (4 * Real.sqrt R)) =
          R ^ j * ((2 * j).factorial * (4 / (β : ℝ)) ^ (2 * j) *
            Real.exp ((β : ℝ) * a * (pivotalDist (closeAt S ω) u v : ℝ) /
              (4 * Real.sqrt R))) := by
        rw [hc]; ring
      rw [hexp]
      exact key
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  calc (∫⁻ ω, E.indicator (fun ω => ∑' v : clusterOff S ω u,
          ENNReal.ofReal ((a * (pivotalDist (closeAt S ω) u v : ℝ)) ^ (2 * j))) ω
          ∂percolationMeasure L β)
      ≤ ∫⁻ ω, ENNReal.ofReal c * E.indicator (fun ω => ∑' v : clusterOff S ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt S ω) u v /
            (4 * Real.sqrt R)))) ω ∂percolationMeasure L β :=
        lintegral_mono hpt
    _ = ENNReal.ofReal c * ∫⁻ ω in E, ∑' v : clusterOff S ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt S ω) u v /
            (4 * Real.sqrt R))) ∂percolationMeasure L β := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hEm]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (2 * Real.exp 1) * Z6.offMoment L β S 1 u) := by
        gcongr

/-- Pointwise `(a d)^n ≤ 2^n (β a d)^n` for `1/2 ≤ β`. -/
theorem lintegral_pow_le_two_pow (L : ℕ) (β : ℝ≥0) (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ)
    (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hβ : (1 / 2 : ℝ) ≤ (β : ℝ)) :
    (∫⁻ ω, ∑' v : clusterOff S ω u,
        ENNReal.ofReal ((a * (pivotalDist (closeAt S ω) u v : ℝ)) ^ n)
        ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 ^ n) *
        (∫⁻ ω, ∑' v : clusterOff S ω u,
          ENNReal.ofReal (((β : ℝ) * a * (pivotalDist (closeAt S ω) u v : ℝ)) ^ n)
          ∂percolationMeasure L β) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro v
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hd : (0 : ℝ) ≤ (pivotalDist (closeAt S ω) u v : ℝ) := by positivity
  have h2β : (1 : ℝ) ≤ 2 * (β : ℝ) := by linarith
  have hx : a * (pivotalDist (closeAt S ω) u v : ℝ) ≤
      2 * ((β : ℝ) * a * (pivotalDist (closeAt S ω) u v : ℝ)) := by
    have h0 : 0 ≤ a * (pivotalDist (closeAt S ω) u v : ℝ) := by positivity
    nlinarith
  calc (a * (pivotalDist (closeAt S ω) u v : ℝ)) ^ n
      ≤ (2 * ((β : ℝ) * a * (pivotalDist (closeAt S ω) u v : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hx n
    _ = 2 ^ n * (((β : ℝ) * a * (pivotalDist (closeAt S ω) u v : ℝ)) ^ n) := by
        rw [mul_pow]

end Z6.Auxiliary529

end
