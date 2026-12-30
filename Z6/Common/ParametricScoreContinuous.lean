module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.MomentGeneratorAux

/-!
# Continuity of a root score with a parameter-dependent test

Compare the laws at two intensities using the same test at the moving intensity. The flux estimate
is uniform in that test, so the remaining limit needs only dominated convergence under the fixed
law.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary925

open Auxiliary2965 (Site Config size)

private theorem fixed_measure {L p : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (x : Site)
    {I : Set ℝ} {F : ℝ → Set Site → ℂ} {C : ℝ}
    (hF : ∀ t ∈ I, ∀ A : Set Site, A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * (size A).toReal ^ p)
    (hcont : ∀ A : Finset Site, ContinuousOn (fun t => F t A) I) :
    (∀ t ∈ I, Integrable (fun ω => F t (cluster (closeAt U ω) x)) (percolationMeasure L β)) ∧
      ContinuousOn (fun t => ∫ ω, F t (cluster (closeAt U ω) x) ∂percolationMeasure L β) I := by
  classical
  let K := fun ω : Config => cluster (closeAt U ω) x
  have hsub (ω : Config) : K ω ⊆ cluster ω x := cluster_mono (Auxiliary13.closeAt_le U ω) x
  have hfin : ∀ᵐ ω ∂percolationMeasure L β, (K ω).Finite :=
    (Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hω => (hω x).subset (hsub ω)
  have hm (t : ℝ) : AEStronglyMeasurable (fun ω => F t (K ω)) (percolationMeasure L β) := by
    let g : Option (Finset Site) → ℂ := fun o => o.elim 0 (fun A => F t A)
    have hg := (measurable_of_countable g).comp
      ((Auxiliary45.measurable_finiteCluster x).comp (measurable_closeAt U))
    refine hg.aestronglyMeasurable.congr ?_
    filter_upwards [hfin] with ω hω
    change (cluster (closeAt U ω) x).Finite at hω
    simp [Function.comp_def, g, Auxiliary45.finiteCluster, hω, K]
  have hpow : (∫⁻ ω, size (K ω) ^ p ∂percolationMeasure L β) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun ω => size (cluster ω x) ^ p) ?_) ?_
    · intro ω
      exact pow_le_pow_left' (ENat.toENNReal_mono (Set.encard_mono (hsub ω))) p
    · rw [Auxiliary818.lintegral_size_pow]
      exact volumeMoment_lt_top hβ p
  have hmeas : Measurable (fun ω => size (K ω) ^ p) :=
    ((Auxiliary2965.measurable_size x).comp (measurable_closeAt U)).pow_const p
  let bound := fun ω => C * (size (K ω)).toReal ^ p
  have hi : Integrable bound (percolationMeasure L β) := by
    simpa only [bound, ENNReal.toReal_pow] using
      (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hpow.ne).const_mul C
  have hbound (t : ℝ) (ht : t ∈ I) :
      ∀ᵐ ω ∂percolationMeasure L β, ‖F t (K ω)‖ ≤ bound ω :=
    hfin.mono fun ω hω => hF t ht _ hω ⟨x, mem_cluster_self _ _⟩
  refine ⟨fun t ht => hi.mono' (hm t) (hbound t ht),
    continuousOn_of_dominated (fun t _ => hm t) hbound hi ?_⟩
  filter_upwards [hfin] with ω hω
  simpa only [Set.Finite.coe_toFinset] using hcont hω.toFinset

private theorem score_bound {b M : ℝ} {score flux : ℝ → ℝ}
    (hbound : ∀ u ∈ Icc 0 b, ‖flux u‖ ≤ M)
    (hint : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, flux u) = score t - score s)
    {s t : ℝ} (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) :
    ‖score t - score s‖ ≤ M * |t - s| := by
  have he : (∫ u in s..t, flux u) = score t - score s := by
    rcases le_total s t with h | h
    · exact hint s t hs.1 h ht.2
    · rw [intervalIntegral.integral_symm, hint t s ht.1 h hs.2, neg_sub]
  rw [← he]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
    hbound u (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hu))

private theorem continuous_diagonal {I : Set ℝ} {S : ℝ → ℝ → ℂ} {M : ℝ}
    (hfixed : ∀ s ∈ I, ContinuousOn (S s) I)
    (hmove : ∀ s ∈ I, ∀ t ∈ I, ‖S t t - S s t‖ ≤ M * |t - s|) :
    ContinuousOn (fun t => S t t) I := by
  intro s hs
  have hzero : Tendsto (fun t => M * |t - s|) (𝓝[I] s) (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using
      (show Continuous (fun t => M * |t - s|) by fun_prop).continuousWithinAt
        (x := s) (s := I) |>.tendsto
  have hd : Tendsto (fun t => dist (S t t) (S s t)) (𝓝[I] s) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [dist_eq_norm]
    exact hmove s hs t ht
  exact (tendsto_iff_of_dist hd).mpr (hfixed s hs s hs)

end Auxiliary925

namespace Common.ParametricScore

set_option linter.unusedVariables false in
theorem rootScore_param_continuousOn_of_inputs
    (h_rootScoreOff_flux_bound_continuous_integral :
      ∀ (L : ℕ) (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
        (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L),
        ∃ C : ℝ, ∀ (K : ℝ) (F : Set (Fin 6 → ℤ) → ℝ),
          (∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
            ‖F A‖ ≤ K * ((A.encard : ℝ≥0∞)).toReal ^ p) →
        ∀ (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ), x ∉ U →
          let score := fun t : ℝ =>
            ∫ ω, F (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal
          let flux := fun t : ℝ =>
            ∫ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
                (mergeRate L (cluster (closeAt U ω) x) B).toReal *
                  (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x))
              ∂percolationMeasure L t.toNNReal
          (∀ t ∈ Set.Icc (0 : ℝ) b, ‖flux t‖ ≤ C * K) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) b, Integrable (fun ω =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clustersOff U ω ∧ B ≠ cluster (closeAt U ω) x},
                (mergeRate L (cluster (closeAt U ω) x) B).toReal *
                  (F (cluster (closeAt U ω) x ∪ B) - F (cluster (closeAt U ω) x)))
              (percolationMeasure L t.toNNReal)) ∧
          ContinuousOn flux (Set.Icc 0 (b : ℝ)) ∧
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, flux u) = score t - score s)
    {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ U)
    (F : ℝ → Set (Fin 6 → ℤ) → ℂ) (C : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hcont : ∀ A : Finset (Fin 6 → ℤ), ContinuousOn (fun t => F t A) (Set.Icc 0 (b : ℝ))) :
    ContinuousOn
      (fun t : ℝ => ∫ ω, F t (cluster (closeAt U ω) x) ∂percolationMeasure L t.toNNReal)
      (Set.Icc 0 (b : ℝ)) := by
  let S := fun s t : ℝ =>
    ∫ ω, F t (cluster (closeAt U ω) x) ∂percolationMeasure L s.toNNReal
  have hfixed (s : ℝ) (hs : s ∈ Icc 0 (b : ℝ)) :=
    Auxiliary925.fixed_measure
      ((ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans_lt hb)
      U x hF hcont
  obtain ⟨D, hD⟩ := h_rootScoreOff_flux_bound_continuous_integral L hL p hp b hb
  refine Auxiliary925.continuous_diagonal (S := S) (M := D * C + D * C)
    (fun s hs => (hfixed s hs).2) ?_
  intro s hs t ht
  -- The same flux constant works for both projections at every moving t.
  have hproj (π : ℂ →L[ℝ] ℝ) (hπ : ∀ z, |π z| ≤ ‖z‖) :
      |π (S t t - S s t)| ≤ D * C * |t - s| := by
    have hf := hD C (fun A => π (F t A)) (fun A ha hne => by
      rw [Real.norm_eq_abs]
      exact (hπ _).trans (hF t ht A ha hne)) U x hx
    rw [map_sub, ← Real.norm_eq_abs]
    unfold S
    rw [← π.integral_comp_comm ((hfixed t ht).1 t ht),
      ← π.integral_comp_comm ((hfixed s hs).1 t ht)]
    exact Auxiliary925.score_bound hf.1 hf.2.2.2 hs ht
  rw [add_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (hproj Complex.reCLM Complex.abs_re_le_norm) (hproj Complex.imCLM Complex.abs_im_le_norm))

end Common.ParametricScore
end Z6
