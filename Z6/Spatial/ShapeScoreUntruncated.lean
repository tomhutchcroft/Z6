module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec2
import Z6.Evolution.DeficitPositivityAux
import Z6.Spatial.ShapeScoreUntruncatedAux

/-!
# Untruncated shape-score moments

The stopped transcript bound is uniform over size cutoffs. Increasing the cutoff gives the full
shape-score moment.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- **Untruncated shape-score moments.** For `j ≥ 1` there is `C_j` such that for every `L`, `β > 0`,
finite `U` and root `u`: `𝔼^U|s_U(K)|^(2j) ≤ C_j (1 + β⁻²)^j 𝔼^U|K|^j`, on the infinite lattice.
The shape score is `s_U(A) = ∂_β log P_β^U(K_u^U = A)` evaluated at the explored cluster `K =
K_u^U` (`clusterOff`), and `𝔼^U|K|^k = offMoment`. -/
theorem shape_score_untruncated_of_inputs
    (h_transcript_score_moment : ∀ (j : ℕ) (hj : 1 ≤ j),
      ∃ C : ℝ,
        ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
          ∀ R : ℝ, 0 < R → ∀ next : List (Bond × Bool) → Option Bond,
          let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
            (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
          let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
            insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
          let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
            (T.map fun p => if p.2 = true then
                bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                  (1 - Real.exp (-(b * bondRate L p.1)))
              else -bondRate L p.1).sum
          (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
          (∀ ω m e, next (run ω m) = some e →
            ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
          (∀ ω m e, next (run ω m) = some e → ∀ x, x ∈ (e : Bond).1 → x ∉ U) →
          (∀ ω m, ⌊R⌋₊ + 1 ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
          ∀ N : ℕ,
            ∫⁻ ω, ENNReal.ofReal (|score β (run ω N)| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
              ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) *
                ∫⁻ ω, min ((clusterOff U ω u).encard : ℝ≥0∞) (ENNReal.ofReal (R + 1)) ^ j
                  ∂percolationMeasure L β.toNNReal)
    (h_shape_score_truncated : ∀ (j : ℕ) (hj : 1 ≤ j),
      ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
        ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
                (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
          ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j * R ^ (j - 1)) * offMoment L β.toNNReal U 1 u)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      ∫⁻ ω, ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) * offMoment L β.toNNReal U j u := by
  obtain ⟨C₀, hC₀⟩ := h_transcript_score_moment j hj
  let C := max C₀ 1
  refine ⟨C, fun L β hβ U u => ?_⟩
  let μ := percolationMeasure L β.toNNReal
  let v (ω : Bond → Bool) := ((clusterOff U ω u).encard : ℝ≥0∞)
  let f (ω : Bond → Bool) := ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
    (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal)
      β| ^ (2 * j))
  let factor := ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j)
  let M := offMoment L β.toNNReal U j u
  change (∫⁻ ω, f ω ∂μ) ≤ factor * M
  have hj₀ : j ≠ 0 := by omega
  by_cases hM : M = ⊤
  · have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
    have hfactor : 0 < factor := by
      dsimp [factor]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    rw [hM, ENNReal.mul_top hfactor.ne']
    exact le_top
  let S (n : ℕ) := {ω | v ω ≤ ENNReal.ofReal ((n : ℝ) + 1)}
  have hv : Measurable v := Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U u)
  -- A finite positive-order moment makes the finite cutoffs exhaustive almost surely.
  have hcover : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, S n := by
    filter_upwards [ae_lt_top (hv.pow_const j) hM] with ω hω
    have hfin : (clusterOff U ω u).Finite := by
      apply Set.encard_ne_top_iff.1
      intro ht
      simp [v, ht, hj₀] at hω
    refine Set.mem_iUnion.2 ⟨(clusterOff U ω u).ncard, ?_⟩
    change v ω ≤ ENNReal.ofReal (((clusterOff U ω u).ncard : ℝ) + 1)
    dsimp only [v]
    rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  have hmono : Monotone S := by
    intro n m hnm ω hω
    exact (show v ω ≤ ENNReal.ofReal ((n : ℝ) + 1) from hω).trans
      (ENNReal.ofReal_le_ofReal (add_le_add (Nat.cast_le.mpr hnm) le_rfl))
  calc
    _ = ∫⁻ ω in ⋃ n, S n, f ω ∂μ := by rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ⨆ n, ∫⁻ ω in S n, f ω ∂μ := setLIntegral_iUnion_of_directed f hmono.directed_le
    _ ≤ factor * M := by
      apply iSup_le
      intro n
      let R := (n : ℝ) + 1
      have hR : 0 < R := by dsimp [R]; positivity
      by_cases hu : u ∈ U
      · obtain ⟨D, hD⟩ := h_shape_score_truncated j hj
        have hzero := hD L β hβ U u R hR
        rw [offMoment_of_mem L β.toNNReal hu one_ne_zero, mul_zero] at hzero
        exact (show (∫⁻ ω in S n, f ω ∂μ) ≤ 0 from hzero).trans zero_le
      · obtain ⟨next, N, hfresh, hfrontier, havoids, hstop, hJensen⟩ :=
          Auxiliary1106.exists_stopped_transcript L j β hβ U u hu R hR.le
        have hbound := hC₀ L β hβ U u hu R hR next hfresh hfrontier havoids hstop N
        refine (hJensen.trans hbound).trans ?_
        apply mul_le_mul'
        · apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · exact lintegral_mono fun ω => pow_le_pow_left' (min_le_left _ _) _

end Z6
