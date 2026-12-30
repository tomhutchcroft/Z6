module

public import Z6.Bridge.Moments
public import Z6.Statements.CriticalIntensity
public import PercLib.Percolation.Bond.Sharpness
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval

/-!
# Bridge: the critical intensity, and sharpness below the percolation threshold

* `boxKernel_transitive`, `boxKernel_summable`: the box kernel is translation invariant and has
finitely supported (hence summable) rows; these are the hypotheses of PercLib's sharpness
theorems.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Bridge

open PercLib.Percolation.Bond

theorem interaction_eq_zero_of_notMem (L : ℕ) (z : Fin 6 → ℤ)
    (hz : z ∉ Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))) :
    interaction L z = 0 := by
  unfold interaction
  rw [ite_eq_right_iff]
  rintro ⟨-, h⟩
  exact absurd (Finset.mem_Icc.2 ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩) hz

theorem summable_interaction (L : ℕ) : Summable (interaction L) :=
  summable_of_ne_finset_zero (s := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)))
    fun z hz => interaction_eq_zero_of_notMem L z hz

/-- Rows of the box kernel are summable. -/
theorem boxKernel_summable (L : ℕ) (u : Fin 6 → ℤ) :
    Summable fun v => (boxKernel L s(u, v) : ℝ) := by
  simp_rw [coe_boxKernel_mk]
  exact (Equiv.subRight u).summable_iff.mpr (summable_interaction L)

/-- The box kernel is invariant under the translation taking `x` to `y`. -/
theorem boxKernel_transitive (L : ℕ) (x y : Fin 6 → ℤ) :
    ∃ σ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ), σ x = y ∧
      ∀ e, boxKernel L (Sym2.map σ e) = boxKernel L e := by
  refine ⟨Equiv.addRight (y - x), by simp, fun e => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, Equiv.coe_addRight, boxKernel_mk, add_sub_add_right_eq_sub]

/-- **The critical intensity.** For every `L`, `Z6.criticalIntensity L` equals PercLib's
percolation threshold `rootCriticalIntensity (boxKernel L) 0`. -/
theorem criticalIntensity_eq_rootCriticalIntensity (L : ℕ) :
    criticalIntensity L = rootCriticalIntensity (boxKernel L) 0 := by
  rw [rootCriticalIntensity_eq_sSup_chi_lt_top _ (boxKernel_transitive L)
    (boxKernel_summable L), sSup_image]
  unfold criticalIntensity
  simp_rw [susceptibility_eq_chi]
  rfl

theorem measurableSet_cluster_encard_eq_top :
    MeasurableSet {ω : Bond → Bool | (Z6.cluster ω 0).encard = ⊤} :=
  measurableSet_eq_fun (measurable_encard.comp (measurable_cluster 0)) measurable_const

/-- The probability of an infinite cluster at the origin, transferred to PercLib. -/
theorem percolationMeasure_cluster_encard_eq_top (L : ℕ) (β : ℝ≥0) :
    percolationMeasure L β {ω | (Z6.cluster ω 0).encard = ⊤} =
      law (intensityProfile (boxKernel L) β)
        {ω | (PercLib.Percolation.Bond.cluster ω 0).Infinite} := by
  rw [percolationMeasure_eq_map, Measure.map_apply measurable_toBondConfig
    measurableSet_cluster_encard_eq_top]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, cluster_toBondConfig, Set.encard_eq_top_iff]

/-- The percolation threshold `inf over β ≥ 0 with P_β(|K| = ∞) > 0`, written with our measure and
cluster, is PercLib's `rootCriticalIntensity` of the box kernel at the origin. -/
theorem iInf_percolation_eq_rootCriticalIntensity (L : ℕ) :
    (⨅ (β' : ℝ≥0) (_ : 0 < percolationMeasure L β' {ω | (Z6.cluster ω 0).encard = ⊤}),
      (β' : ℝ≥0∞)) = rootCriticalIntensity (boxKernel L) 0 := by
  simp_rw [percolationMeasure_cluster_encard_eq_top]
  unfold rootCriticalIntensity
  refine le_antisymm (le_sInf ?_) (le_iInf₂ fun β' hβ' => sInf_le ⟨β', rfl, hβ'⟩)
  rintro _ ⟨β', rfl, hβ'⟩
  exact iInf₂_le β' hβ'

/-- **Sharpness below the percolation threshold (the `χ < ∞` consequence).** For every `L` and every
`β` below the percolation threshold `β_perc(L) = inf over β ≥ 0 with P_β(|K_0| = ∞) > 0`, the
susceptibility is finite. -/
theorem susceptibility_lt_top_of_lt_percolationThreshold (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) <
      ⨅ (β' : ℝ≥0) (_ : 0 < percolationMeasure L β' {ω | (Z6.cluster ω 0).encard = ⊤}),
        (β' : ℝ≥0∞)) :
    susceptibility L β < ⊤ := by
  rw [iInf_percolation_eq_rootCriticalIntensity] at hβ
  rw [susceptibility_eq_chi]
  exact chi_lt_top_of_lt_rootCriticalIntensity _ (boxKernel_transitive L)
    (boxKernel_summable L) hβ

end Z6.Bridge

end
