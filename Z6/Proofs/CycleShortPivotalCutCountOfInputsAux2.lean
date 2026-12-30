module

public import Mathlib
public import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Bridge.Moments
import Z6.Bridge.Law
import Z6.Foundations.TwoPoint

/-! # A joint law of the pair marks and a pivotal distance -/

@[expose] public section

open MeasureTheory Filter Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2117

/-- The marks of a shell triple: the two volume marks, the rate mark and one distance mark. -/
noncomputable def marks (L : ℕ) (nχ ζ gc : ℝ) (ω : Bond → Bool) (A C : Set (Fin 6 → ℤ))
    (x v : Fin 6 → ℤ) : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) :=
  ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ, (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
    mergeRate L A C / ENNReal.ofReal gc,
    fun _ => ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))

/-- The shell sum of a function of the marks. -/
noncomputable def shellSum (L : ℕ) (nχ ζ gc : ℝ)
    (F : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) → ℝ≥0∞) (ω : Bond → Bool)
    (A : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
    (A.encard : ℝ≥0∞) * ∑' u : A, ∑' x : (C : Set (Fin 6 → ℤ)),
      ENNReal.ofReal (interaction L (x.1 - u.1)) *
        ∑' v : (C : Set (Fin 6 → ℤ)), F (marks L nχ ζ gc ω A C x.1 v.1)

theorem inner_sum (K C : Set (Fin 6 → ℤ)) (J : (Fin 6 → ℤ) → ℝ≥0∞) (f : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' u : Fin 6 → ℤ, ∑' v : Fin 6 → ℤ,
      (if u ∈ K then (if v ∈ C then J u * f v else 0) else 0) =
      ∑' u : K, J u * ∑' v : C, f v := by
  rw [tsum_subtype K (fun u => J u * ∑' v : C, f v)]
  refine tsum_congr fun u => ?_
  by_cases hu : u ∈ K
  · simp only [Set.indicator_apply, hu, ↓reduceIte]
    rw [tsum_subtype C f, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ C <;> simp [hv]
  · simp [hu]

theorem exists_joint_measure {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (nχ ζ gc : ℝ) (d : ℝ≥0∞) :
    ∃ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞)),
      ∀ F : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) → ℝ≥0∞, Measurable F →
        (∫⁻ p, F p ∂μ =
          rootBracket L β (fun ω A => shellSum L nχ ζ gc F ω A) / d) ∧
        ∃ T : (Bond → Bool) → ℝ≥0∞, Measurable T ∧
          ∀ᵐ ω ∂percolationMeasure L β,
            shellSum L nχ ζ gc F ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) = T ω := by
  classical
  let sb : (Fin 6 → ℤ) × (Fin 6 → ℤ) × (Fin 6 → ℤ) → (Bond → Bool) →
      ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) := fun t ω =>
    marks L nχ ζ gc ω (cluster ω 0) (cluster ω t.1) t.1 t.2.2
  let wb : (Fin 6 → ℤ) × (Fin 6 → ℤ) × (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ := fun t ω =>
    if t.1 ∈ cluster ω 0 then 0 else
      if t.2.1 ∈ cluster ω 0 then
        (if t.2.2 ∈ cluster ω t.1 then ENNReal.ofReal (interaction L (t.1 - t.2.1)) else 0)
      else 0
  have hmr : ∀ b, Measurable fun ω : Bond → Bool => mergeRate L (cluster ω 0) (cluster ω b) :=
    fun b => (Auxiliary282.measurable_mergeRate L).comp
      ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster b))
  have hsb : ∀ t, Measurable (sb t) := fun t => by
    refine (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).div_const _).prodMk
      (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster t.1)).div_const _).prodMk
        (((hmr t.1).div_const _).prodMk ?_)))
    refine measurable_pi_iff.2 fun _ => ?_
    exact ENNReal.measurable_ofReal.comp
      ((Measurable.of_discrete (f := fun n : ℕ => ((n : ℝ) / nχ))).comp
        (Auxiliary107.pivotalDist_measurable _ _))
  have hwb : ∀ t, Measurable (wb t) := fun t => by
    refine Measurable.ite (measurableSet_mem_cluster t.1) measurable_const ?_
    refine Measurable.ite (measurableSet_mem_cluster t.2.1) ?_ measurable_const
    exact Measurable.ite ((Bridge.measurable_cluster t.1) (measurableSet_mem t.2.2))
      measurable_const measurable_const
  refine ⟨d⁻¹ • Measure.sum fun t => ((percolationMeasure L β).withDensity (wb t)).map (sb t),
    ?_⟩
  intro F hF
  rw [lintegral_smul_measure, lintegral_sum_measure]
  have h1 : ∀ t, ∫⁻ s, F s ∂((percolationMeasure L β).withDensity (wb t)).map (sb t) =
      ∫⁻ ω, wb t ω * F (sb t ω) ∂percolationMeasure L β := by
    intro t
    rw [lintegral_map hF (hsb t)]
    exact lintegral_withDensity_eq_lintegral_mul _ (hwb t) (hF.comp (hsb t))
  simp_rw [h1]
  have hae : ∀ᵐ ω ∂percolationMeasure L β, ∑' t, wb t ω * F (sb t ω) =
      shellSum L nχ ζ gc F ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    have hne0 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 := by
      have h0 : (cluster ω 0).Nonempty := ⟨0, mem_cluster_self ω 0⟩
      have : (cluster ω 0).encard ≠ 0 := Set.encard_ne_zero.mpr h0
      exact_mod_cast this
    have hnetop : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ := by
      have : (cluster ω 0).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (hω 0)
      exact_mod_cast this
    have hiff : ∀ b, cluster ω b = cluster ω 0 ↔ b ∈ cluster ω 0 := fun b =>
      ⟨fun h => h ▸ mem_cluster_self ω b, fun h => cluster_eq_of_mem h⟩
    have hshell : shellSum L nχ ζ gc F ω (cluster ω 0) =
        ((cluster ω 0).encard : ℝ≥0∞) * ∑' C : {C : Set (Fin 6 → ℤ) //
          C ∈ clusters ω ∧ C ≠ cluster ω 0}, ∑' x : (C : Set (Fin 6 → ℤ)),
            ∑' u : cluster ω 0, ENNReal.ofReal (interaction L (x.1 - u.1)) *
              ∑' v : (C : Set (Fin 6 → ℤ)), F (marks L nχ ζ gc ω (cluster ω 0) C x.1 v.1) := by
      unfold shellSum
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun C => ?_
      rw [tsum_comm]
    rw [hshell, ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    rw [Auxiliary59.weighted_cluster_partition ω (cluster ω 0) (fun b C =>
      ∑' u : cluster ω 0, ENNReal.ofReal (interaction L (b - u.1)) *
        ∑' v : C, F (marks L nχ ζ gc ω (cluster ω 0) C b v.1))]
    refine (tsum_prod (f := fun a (bc : (Fin 6 → ℤ) × (Fin 6 → ℤ)) =>
      wb (a, bc) ω * F (sb (a, bc) ω))).trans ?_
    refine tsum_congr fun b => ?_
    refine (tsum_prod (f := fun u v => wb (b, (u, v)) ω * F (sb (b, (u, v)) ω))).trans ?_
    by_cases hb : b ∈ cluster ω 0
    · simp [wb, hb, (hiff b).mpr hb]
    · have hne : cluster ω b ≠ cluster ω 0 := mt (hiff b).mp hb
      simp only [hne, ite_false]
      have := inner_sum (cluster ω 0) (cluster ω b)
        (fun u => ENNReal.ofReal (interaction L (b - u)))
        (fun v => F (marks L nχ ζ gc ω (cluster ω 0) (cluster ω b) b v))
      simp only [wb, sb, hb, ite_false, ite_mul, zero_mul, ite_mul] at this ⊢
      simpa only [mul_assoc] using this

  have hTm : Measurable (fun ω => ∑' t, wb t ω * F (sb t ω)) :=
    Measurable.tsum fun t => (hwb t).mul (hF.comp (hsb t))
  refine ⟨?_, fun ω => ∑' t, wb t ω * F (sb t ω), hTm, ?_⟩
  · unfold rootBracket
    rw [ENNReal.div_eq_inv_mul, smul_eq_mul]
    congr 1
    rw [← lintegral_tsum (f := fun t ω => wb t ω * F (sb t ω))
      fun t => ((hwb t).mul (hF.comp (hsb t))).aemeasurable]
    exact lintegral_congr_ae (hae.mono fun ω h => h)
  · filter_upwards [hae] with ω h using h.symm

end Auxiliary2117
end Z6

end
