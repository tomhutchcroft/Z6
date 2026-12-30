module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Leading moment bounds for closing cycles

The volume and spatial moment bounds have fixed orders independent of the rank. We apply
Cauchy–Schwarz to their finite-cluster tests under the rooted law.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem finite_cluster_cs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Finset (Fin 6 → ℤ) → ℝ) (hf : ∀ A, 0 ≤ f A) (hg : ∀ A, 0 ≤ g A) :
    let E := fun u : Finset (Fin 6 → ℤ) → ℝ =>
      volumeBiased L β (finLift fun A => ENNReal.ofReal (u A))
    E (fun A => f A * g A) ≤
      E (fun A => f A ^ 2) ^ (1 / 2 : ℝ) * E (fun A => g A ^ 2) ^ (1 / 2 : ℝ) := by
  intro E
  let F (u : Finset (Fin 6 → ℤ) → ℝ) := finLift fun A => ENNReal.ofReal (u A)
  have hmul (u v : Finset (Fin 6 → ℤ) → ℝ) (hu : ∀ A, 0 ≤ u A) :
      E (fun A => u A * v A) = ∫⁻ p, F u p.1 * F v p.1 ∂rootedLaw L β := by
    rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => F u A * F v A)]
    refine Auxiliary257.volumeBiased_congr hβ fun A hA _ => ?_
    rw [← hA.coe_toFinset]
    simp only [F, finLift_coe, ENNReal.ofReal_mul (hu _)]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (rootedLaw L β) Real.HolderConjugate.two_two
    (Auxiliary257.aemeasurable_rootedLaw L β (fun p => F f p.1))
    (Auxiliary257.aemeasurable_rootedLaw L β (fun p => F g p.1))
  simpa only [Pi.mul_apply, ENNReal.rpow_two, sq, hmul f g hf, hmul f f hf, hmul g g hg] using h

set_option linter.unusedVariables false in
/-- The volume-biased moments use the shape spread of Sec. 7 on finite clusters. The constant is
chosen without a rank parameter. -/
theorem closing_cycle_shape_moment_bounds_of_inputs
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
                C * corrLength L βt ^ (2 * n) ∧
              volumeBiased L βt (finLift fun A => ENNReal.ofReal
                  ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                    ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
              ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
              ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
                |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let S := shapeSpread L β
        let E := fun f : Finset (Fin 6 → ℤ) → ℝ =>
          volumeBiased L β (finLift fun A => ENNReal.ofReal (f A))
        E (fun A => Z A ^ 2) ≤ ENNReal.ofReal C ∧ E (fun A => Z A ^ 3) ≤ ENNReal.ofReal C ∧
        E (fun A => Z A ^ 4) < ⊤ ∧ E (fun A => S A ^ 2) < ⊤ ∧
        E (fun A => Z A ^ 2 * S A) ≤
          E (fun A => Z A ^ 4) ^ (1 / 2 : ℝ) * E (fun A => S A ^ 2) ^ (1 / 2 : ℝ) ∧
        E (fun A => Z A ^ 4) ^ (1 / 2 : ℝ) * E (fun A => S A ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C := by
  obtain ⟨Cv, hCv, Lv, hv⟩ := h_stopped_normalized_volume_moments 5 δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cs, Ls, hs⟩ := h_uniform_spatial_moments 2 (by decide) δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max Cv Cs, hCv.trans_le (le_max_left _ _), max Lv Ls, ?_⟩
  intro L hL T hT β hβ h₀ ht Z S E
  obtain ⟨hLv, hLs⟩ := max_le_iff.mp hL
  -- The volume-biased power j corresponds to the ordinary moment j + 1.
  have hZ (j : ℕ) (hj : j ≤ 4) : E (fun A => Z A ^ j) ≤ ENNReal.ofReal (max Cv Cs) := by
    obtain ⟨_, hb, he⟩ := hv L hLv T hT β hβ h₀ ht (j + 1) (by omega) (by omega)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hb.trans (le_max_left _ _)))
    rw [← he, Nat.add_sub_cancel]
    refine le_of_eq (Auxiliary257.volumeBiased_congr hβ fun A hA _ => ?_)
    rw [← hA.coe_toFinset, finLift_coe]
    apply ENNReal.ofReal_pow
    unfold Z normalizedVolume zetaReal chiReal
    positivity
  -- The spatial bound at order n = 2 controls the squared shape spread.
  have hS : E (fun A => S A ^ 2) ≤ ENNReal.ofReal (max Cv Cs) := by
    have hb := (hs L hLs T hT β hβ h₀ ht).2.1
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right Cv Cs))
    simpa only [E, S, shapeSpread, corrLength_sq, div_eq_inv_mul] using hb
  have h4 := hZ 4 le_rfl
  refine ⟨hZ 2 (by decide), hZ 3 (by decide), h4.trans_lt ENNReal.ofReal_lt_top,
    hS.trans_lt ENNReal.ofReal_lt_top, ?_, ?_⟩
  · have hS₀ (A) : 0 ≤ S A := by
      unfold S shapeSpread
      have := xiSqReal_nonneg L β
      positivity
    have hcs := finite_cluster_cs hβ (fun A => Z A ^ 2) S (fun _ => sq_nonneg _) hS₀
    simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by rfl] using hcs
  · have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    refine (mul_le_mul' (ENNReal.rpow_le_rpow h4 hh) (ENNReal.rpow_le_rpow hS hh)).trans_eq ?_
    rw [← ENNReal.rpow_add_of_nonneg _ _ hh hh, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      ENNReal.rpow_one]

end Z6
