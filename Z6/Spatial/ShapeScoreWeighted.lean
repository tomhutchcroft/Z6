module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMass

/-!
# Volume-weighted truncated shape-score moments

The weighted moment follows from Cauchy–Schwarz on the cutoff event and the truncated score
estimate.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem weightedScore_coefficient (j : ℕ) (hj : 1 ≤ j) {C a R : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hR : 0 ≤ R) (M : ℝ≥0∞) :
    (ENNReal.ofReal R * M) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (C * a ^ j * R ^ (j - 1)) * M) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (C ^ (1 / 2 : ℝ) * a ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) * M := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hM : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hhalf hhalf]
    norm_num
  have hRj : R * R ^ (j - 1) = R ^ j := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hproduct : R * (C * a ^ j * R ^ (j - 1)) = C * a ^ j * R ^ j := by
    rw [← hRj]
    ac_rfl
  have hroot : (C * a ^ j * R ^ j) ^ (1 / 2 : ℝ) =
      C ^ (1 / 2 : ℝ) * a ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2) := by
    rw [Real.mul_rpow (mul_nonneg hC (pow_nonneg ha _)) (pow_nonneg hR _),
      Real.mul_rpow hC (pow_nonneg ha _),
      ← Real.rpow_natCast_mul ha, ← Real.rpow_natCast_mul hR]
    simp only [div_eq_mul_inv, one_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ENNReal.mul_rpow_of_nonneg _ _ hhalf]
  calc
    _ = ((ENNReal.ofReal R) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (C * a ^ j * R ^ (j - 1))) ^ (1 / 2 : ℝ)) *
          (M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) := by ac_rfl
    _ = _ := by
      rw [hM, ← ENNReal.mul_rpow_of_nonneg _ _ hhalf, ← ENNReal.ofReal_mul hR, hproduct,
        ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ C * a ^ j * R ^ j) hhalf, hroot]

set_option linter.unusedVariables false in
/-- **Volume-weighted truncated shape-score moments.** For `j ≥ 1` there is `C_j` such that for every
`L`, `β > 0`, finite `U`, root `u` and `R > 0`: `𝔼^U[|K| |s_U(K)|^j 1(|K| ≤ R)] ≤ C_j (1 +
β⁻²)^(j/2) R^(j/2) 𝔼^U|K|`. The shape score is `s_U(A) = ∂_β log P_β^U(K_u^U = A)` evaluated at
the explored cluster `K = K_u^U` (`clusterOff`), and `𝔼^U|K|^k = offMoment`. -/
theorem shape_score_weighted_of_inputs
    (h_shape_score_truncated : ∀ (j : ℕ) (hj : 1 ≤ j),
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
      ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j * R ^ (j - 1)) * offMoment L β.toNNReal U 1 u)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
      ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ENNReal.ofReal (((clusterOff U ω u).encard : ℝ≥0∞).toReal *
            |deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ j) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) *
          offMoment L β.toNNReal U 1 u := by
  obtain ⟨C, hC⟩ := h_shape_score_truncated j hj
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  refine ⟨C₀ ^ (1 / 2 : ℝ), ?_⟩
  intro L β hβ U u R hR
  let μ := percolationMeasure L β.toNNReal
  let K := fun ω => clusterOff U ω u
  let v := fun ω => ((K ω).encard : ℝ≥0∞)
  let S := {ω | v ω ≤ ENNReal.ofReal R}
  let score := fun A : Set (Fin 6 → ℤ) =>
    deriv (fun b : ℝ => Real.log (percolationMeasure L b.toNNReal {ω' | K ω' = A}).toReal) β
  let f := fun ω => ENNReal.ofReal (|score (K ω)| ^ j)
  let M := offMoment L β.toNNReal U 1 u
  let a : ℝ := 1 + (β ^ 2)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hK : Measurable K := Auxiliary47.measurable_clusterOff' U u
  have hv : Measurable v := Bridge.measurable_coe_encard.comp hK
  have hS : MeasurableSet S := measurableSet_le hv measurable_const
  have hv_fin (ω) (hω : ω ∈ S) : v ω ≠ ⊤ :=
    ((show v ω ≤ ENNReal.ofReal R from hω).trans_lt ENNReal.ofReal_lt_top).ne

  -- On the cutoff event the score agrees with its measurable lift from finite shapes.
  have hf : AEMeasurable f (μ.restrict S) := by
    let F : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A => ENNReal.ofReal (|score (A : Set (Fin 6 → ℤ))| ^ j)
    refine ((Auxiliary59.measurable_finLift_ennreal F).comp hK).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem (μ := μ) hS] with ω hω
    have hfin : (K ω).Finite := Set.encard_ne_top_iff.mp fun h =>
      hv_fin ω hω (by simp [v, h])
    change finLift F (K ω) = f ω
    simp [finLift, hfin, F, f, hfin.coe_toFinset]

  have hvolume : (∫⁻ ω in S, v ω ^ 2 ∂μ) ≤ ENNReal.ofReal R * M := by
    calc
      _ ≤ ∫⁻ ω in S, ENNReal.ofReal R * v ω ∂μ := by
        apply setLIntegral_mono' hS
        intro ω hω
        rw [pow_two]
        exact mul_le_mul_left (show v ω ≤ ENNReal.ofReal R from hω) _
      _ ≤ ∫⁻ ω, ENNReal.ofReal R * v ω ∂μ := setLIntegral_le_lintegral S _
      _ = ENNReal.ofReal R * M := by
        rw [lintegral_const_mul _ hv]
        simp [M, offMoment, μ, v, K]

  have hscore : (∫⁻ ω in S, f ω ^ 2 ∂μ) ≤ ENNReal.ofReal (C₀ * a ^ j * R ^ (j - 1)) * M := by
    calc
      _ = ∫⁻ ω in S, ENNReal.ofReal (|score (K ω)| ^ (2 * j)) ∂μ := by
        congr 1
        funext ω
        dsimp only [f]
        rw [← ENNReal.ofReal_pow (pow_nonneg (abs_nonneg _) _), ← pow_mul, Nat.mul_comm j 2]
      _ ≤ ENNReal.ofReal (C * a ^ j * R ^ (j - 1)) * M := hC L β hβ U u R hR
      _ ≤ _ := by
        apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _) M
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
          (pow_nonneg ha _)) (pow_nonneg hR.le _)

  change (∫⁻ ω in S, ENNReal.ofReal ((v ω).toReal * |score (K ω)| ^ j) ∂μ) ≤
    ENNReal.ofReal (C₀ ^ (1 / 2 : ℝ) * a ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) * M
  calc
    _ = ∫⁻ ω in S, (v * f) ω ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) hS] with ω hω
      rw [Pi.mul_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hv_fin ω hω)]
    _ ≤ (∫⁻ ω in S, v ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω in S, f ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
      simpa only [ENNReal.rpow_two] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) Real.HolderConjugate.two_two hv.aemeasurable hf
    _ ≤ (ENNReal.ofReal R * M) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (C₀ * a ^ j * R ^ (j - 1)) * M) ^ (1 / 2 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hvolume (by norm_num))
        (ENNReal.rpow_le_rpow hscore (by norm_num))
    _ = _ := weightedScore_coefficient j hj hC₀ ha hR.le M

end Z6
