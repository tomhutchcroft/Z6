module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Proofs.MomentGeneratorAux
import Z6.Common.AttachMomentDerivative
import Z6.Common.ParametricScoreContinuous
import Z6.Common.RootScore
import Z6.Common.RootScoreComplex
import Z6.Common.RootScoreFlux
import Z6.Common.VarianceBudgetLsc
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.Generator
import Z6.Proofs.MarkedTransformMergerEquationAux

/-!
# Box-to-lattice transfer for the first-exit variance bound

The root score of the moving test converges uniformly on compact subcritical intervals. The
variance budget follows by lower semicontinuity of sums of nonnegative contributions.
-/

public section

open Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology
open Classical

namespace Z6

private theorem boxCluster_subset {S : Finset (Fin 6 → ℤ)} (h0 : 0 ∈ S)
    (ω : Bond → Bool) : cluster (Auxiliary818.window S ω) 0 ⊆ (S : Set (Fin 6 → ℤ)) := by
  intro y hy
  change Relation.ReflTransGen _ 0 y at hy
  induction hy with
  | refl => exact h0
  | @tail a b _ hab _ =>
    change TreeWitnesses.adj (Auxiliary818.window S ω) a b at hab
    obtain ⟨hne, he⟩ := hab
    change (if ∀ u ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)), u ∈ S then
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ else false) = true at he
    split at he
    · rename_i h
      exact h b (Sym2.mem_mk_right _ _)
    · contradiction

private theorem boxCluster_mass_continuousOn (L : ℕ) {S : Finset (Fin 6 → ℤ)}
    (h0 : 0 ∈ S) {I : Set ℝ} (hI : I ⊆ Ici 0) (A : Finset (Fin 6 → ℤ)) :
    ContinuousOn (fun t : ℝ => (percolationMeasure L t.toNNReal).real
      {ω | cluster (Auxiliary818.window S ω) 0 = (A : Set (Fin 6 → ℤ))}) I := by
  let E := {ω | cluster (Auxiliary818.window S ω) 0 = (A : Set (Fin 6 → ℤ))}
  let f := fun B : Set (Fin 6 → ℤ) => if B = (A : Set (Fin 6 → ℤ)) then (1 : ℝ) else 0
  have hE : MeasurableSet E := Auxiliary818.window_measurable S (measurableSet_cluster_eq 0 A)
  have he : Auxiliary852.MarkedTransform.finiteScore L S f =
      fun t : ℝ => (percolationMeasure L t.toNNReal).real E := by
    funext t
    rw [← integral_indicator_one hE]
    rfl
  change ContinuousOn (fun t : ℝ => (percolationMeasure L t.toNNReal).real E) I
  rw [← he]
  intro t ht
  exact (Auxiliary852.MarkedTransform.finite_derivative_within.{0}
    (fun Λ hF hD J hJ g b hb => @merger_generator_deriv Λ hF hD J hJ g b hb)
    L S h0 f (hI ht)).continuousWithinAt.mono hI

private theorem boxRootScore_eq_sum (L : ℕ) {S : Finset (Fin 6 → ℤ)} (h0 : 0 ∈ S)
    (β : ℝ≥0) (F : Set (Fin 6 → ℤ) → ℂ) :
    (∫ ω, F (cluster (Auxiliary818.window S ω) 0) ∂percolationMeasure L β) =
      ∑ A ∈ S.powerset, (percolationMeasure L β).real
        {ω | cluster (Auxiliary818.window S ω) 0 = (A : Set (Fin 6 → ℤ))} • F A := by
  let K := fun ω => cluster (Auxiliary818.window S ω) 0
  let E := fun (A : Finset (Fin 6 → ℤ)) => {ω | K ω = (A : Set (Fin 6 → ℤ))}
  let g := fun (A : Finset (Fin 6 → ℤ)) => (E A).indicator (fun _ => F A)
  have hE (A : Finset (Fin 6 → ℤ)) : MeasurableSet (E A) :=
    Auxiliary818.window_measurable S (measurableSet_cluster_eq 0 A)
  have hpoint (ω : Bond → Bool) : F (K ω) = ∑ A ∈ S.powerset, g A ω := by
    have hKS := boxCluster_subset h0 ω
    have hfin : (K ω).Finite := S.finite_toSet.subset hKS
    have hA : hfin.toFinset ∈ S.powerset := Finset.mem_powerset.2
      (fun _ hx => hKS (hfin.mem_toFinset.1 hx))
    rw [Finset.sum_eq_single_of_mem hfin.toFinset hA]
    · change F (K ω) = (E hfin.toFinset).indicator (fun _ => F hfin.toFinset) ω
      rw [indicator_of_mem (show ω ∈ E hfin.toFinset by simp [E]), Set.Finite.coe_toFinset]
    · intro A _ hne
      apply indicator_of_notMem
      intro hm
      apply hne
      exact Finset.coe_injective ((show K ω = (A : Set (Fin 6 → ℤ)) from hm).symm.trans
        hfin.coe_toFinset.symm)
  let μ := percolationMeasure L β
  calc
    _ = ∫ ω, ∑ A ∈ S.powerset, g A ω ∂μ := integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∑ A ∈ S.powerset, ∫ ω, g A ω ∂μ :=
      integral_finsetSum _ (fun A _ => (integrable_const (F A)).indicator (hE A))
    _ = _ := Finset.sum_congr rfl fun A _ => integral_indicator_const _ (hE A)

private theorem boxRootScore_continuousOn {L n : ℕ} {I : Set ℝ}
    (hI : I ⊆ Ici 0) (F : ℝ → Set (Fin 6 → ℤ) → ℂ)
    (hF : ∀ A : Finset (Fin 6 → ℤ), ContinuousOn (fun t => F t A) I) :
    ContinuousOn (fun t => ∫ ω, F t (cluster (Auxiliary818.window (Auxiliary818.boxSites n) ω) 0)
      ∂percolationMeasure L t.toNNReal) I := by
  let S := Auxiliary818.boxSites n
  let f := fun t : ℝ => ∑ A ∈ S.powerset, (percolationMeasure L t.toNNReal).real
    {ω | cluster (Auxiliary818.window S ω) 0 = (A : Set (Fin 6 → ℤ))} • F t A
  have hf : (fun t : ℝ => ∫ ω, F t (cluster (Auxiliary818.window S ω) 0)
      ∂percolationMeasure L t.toNNReal) = f :=
    funext fun t => boxRootScore_eq_sum L (Auxiliary818.zero_boxSites n) t.toNNReal (F t)
  rw [hf]
  exact continuousOn_finsetSum _ fun A _ =>
    (boxCluster_mass_continuousOn L (Auxiliary818.zero_boxSites n) hI A).smul (hF A)

private theorem rootMoment_ne_top_of_uniformIntegrability {L p : ℕ} {b β : ℝ≥0}
    (hβ : β ≤ b)
    (hui : Tendsto (fun M : ℕ => ⨆ (t : ℝ≥0) (_ : t ≤ b),
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ p},
        ((cluster ω 0).encard : ℝ≥0∞) ^ p ∂percolationMeasure L t) atTop (𝓝 0)) :
    (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ p ∂percolationMeasure L β) ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (hui.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).exists
  let v := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ^ p
  let E := {ω | (M : ℝ≥0∞) ≤ v ω}
  have hm : MeasurableSet E := measurableSet_le measurable_const (measurable_encard_cluster.pow_const p)
  have ht : (∫⁻ ω in E, v ω ∂percolationMeasure L β) < ⊤ :=
    (le_iSup₂_of_le β hβ le_rfl).trans_lt hM
  have hc : (∫⁻ ω in Eᶜ, v ω ∂percolationMeasure L β) < ⊤ := by
    refine (setLIntegral_mono' hm.compl (fun ω hω => (lt_of_not_ge hω).le)).trans_lt ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (measure_ne_top _ _)).lt_top
  rw [← lintegral_add_compl v hm]
  exact ENNReal.add_ne_top.mpr ⟨ht.ne, hc.ne⟩

/-- Transfer a polynomially bounded, intensity-dependent root score from free boxes to the lattice on
a compact subcritical interval. -/
private theorem rootScore_boxToLattice {L p : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hagree : ∀ (R : ℕ) (ω : Bond → Bool),
      (∀ y ∈ cluster ω 0, ∀ i, |y i| ≤ (R : ℤ)) →
      cluster (Auxiliary818.window (Auxiliary818.boxSites (R + L)) ω) 0 = cluster ω 0)
    (htail : Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
      ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
        ((cluster ω 0).encard : ℝ≥0∞) ^ p ∂percolationMeasure L β) atTop (𝓝 0))
    (hui : Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ p},
        ((cluster ω 0).encard : ℝ≥0∞) ^ p ∂percolationMeasure L β) atTop (𝓝 0))
    (F : ℝ → Set (Fin 6 → ℤ) → ℂ) (C : ℝ)
    (hF : ∀ t ∈ Icc 0 (b : ℝ), ∀ A : Set (Fin 6 → ℤ), A.Finite → A.Nonempty →
      ‖F t A‖ ≤ C * ((A.encard : ℝ≥0∞)).toReal ^ p)
    (hcont : ∀ A : Finset (Fin 6 → ℤ), ContinuousOn (fun t => F t A) (Icc 0 (b : ℝ))) :
    ContinuousOn (fun t : ℝ => ∫ ω, F t (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (Icc 0 (b : ℝ)) := by
  let v := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ^ p
  let E := fun R : ℕ => {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|}
  let box := fun R => Auxiliary818.window (Auxiliary818.boxSites (R + L))
  let boxScore := fun R (t : ℝ) => ∫ ω, F t (cluster (box R ω) 0)
    ∂percolationMeasure L t.toNNReal
  have hv : Measurable v := measurable_encard_cluster.pow_const p
  have hE (R : ℕ) : MeasurableSet (E R) := by
    have he : E R = ⋃ y : {y : Fin 6 → ℤ // ∃ i, (R : ℤ) < |y i|},
        {ω | y.val ∈ cluster ω 0} := by
      ext ω
      simp [E, and_comm]
    rw [he]
    exact MeasurableSet.iUnion fun y => measurableSet_mem_cluster y.val
  have hu : TendstoUniformlyOn boxScore
      (fun t : ℝ => ∫ ω, F t (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      atTop (Icc 0 (b : ℝ)) := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    have hD := ENNReal.Tendsto.const_mul htail (a := ENNReal.ofReal (2 * C))
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hD
    filter_upwards [hD.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))]
      with R hR
    intro t ht
    let μ := percolationMeasure L t.toNNReal
    have htβ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
    have htc := (ENNReal.coe_le_coe.2 htβ).trans_lt hb
    have hfin := (Auxiliary45.ae_all_clusters_finite htc).mono fun ω hω => hω 0
    have hi (cfg : (Bond → Bool) → Bond → Bool) (hm : Measurable cfg)
        (hle : ∀ ω, cfg ω ≤ ω) : Integrable (fun ω => F t (cluster (cfg ω) 0)) μ := by
      let f : Option (Finset (Fin 6 → ℤ)) → ℂ := fun A => A.elim 0 (fun A => F t A)
      have hm' := (measurable_of_countable f).comp ((Auxiliary45.measurable_finiteCluster 0).comp hm)
      have ha : AEStronglyMeasurable (fun ω => F t (cluster (cfg ω) 0)) μ := by
        refine hm'.aestronglyMeasurable.congr ?_
        filter_upwards [hfin] with ω hω
        have hf := hω.subset (cluster_mono (hle ω) 0)
        simp [f, Auxiliary45.finiteCluster, hf, Function.comp_def]
      refine ((integrable_toReal_of_lintegral_ne_top hv.aemeasurable
        (rootMoment_ne_top_of_uniformIntegrability htβ hui)).const_mul C).mono' ha ?_
      filter_upwards [hfin] with ω hω
      have hs := cluster_mono (hle ω) 0
      have hsize := ENat.toENNReal_mono (Set.encard_mono hs)
      have htop := (hω.encard_lt_top : (cluster ω 0).encard < ⊤).ne
      have htop' : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ :=
        ENat.toENNReal_ne_top.2 htop
      simpa only [v, ENNReal.toReal_pow] using
        (hF t ht _ (hω.subset hs) ⟨0, mem_cluster_self _ _⟩).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono htop' hsize) _) (by
              have := hF t ht ({0} : Set (Fin 6 → ℤ)) (finite_singleton 0) (singleton_nonempty 0)
              simpa using (norm_nonneg _).trans this))
    have hr : Integrable (fun ω => F t (cluster ω 0)) μ := hi id measurable_id (fun _ => le_rfl)
    have hbox := hi (box R) (Auxiliary818.window_measurable (Auxiliary818.boxSites (R + L)))
      (Auxiliary818.window_le (Auxiliary818.boxSites (R + L)))
    rw [dist_comm, dist_eq_norm]
    change ‖(∫ ω, F t (cluster (box R ω) 0) ∂μ) - ∫ ω, F t (cluster ω 0) ∂μ‖ < ε
    rw [← integral_sub hbox hr, ← ENNReal.ofReal_lt_ofReal_iff hε]
    simp only [ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_lt ?_
    refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal (2 * C) * (E R).indicator v ω) ?_).trans_lt ?_
    · filter_upwards [hfin] with ω hω
      by_cases he : ω ∈ E R
      · rw [indicator_of_mem he, ← ofReal_norm]
        have hs := cluster_mono (Auxiliary818.window_le (Auxiliary818.boxSites (R + L)) ω) 0
        have htop : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ :=
          ENat.toENNReal_ne_top.2 (Set.encard_ne_top_iff.2 hω)
        have h₁ := hF t ht _ (hω.subset hs) ⟨0, mem_cluster_self _ _⟩
        have h₂ := hF t ht _ hω ⟨0, mem_cluster_self _ _⟩
        have hC : 0 ≤ C := by
          have := hF t ht ({0} : Set (Fin 6 → ℤ)) (finite_singleton 0) (singleton_nonempty 0)
          simpa using (norm_nonneg _).trans this
        have hsize := ENNReal.toReal_mono htop (ENat.toENNReal_mono (Set.encard_mono hs))
        have hpow := pow_le_pow_left₀ ENNReal.toReal_nonneg hsize p
        have hnorm := (norm_sub_le _ _).trans
          (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hpow hC)) h₂)
        have hv' : v ω ≠ ⊤ := ENNReal.pow_ne_top htop
        rw [← ENNReal.ofReal_toReal hv', ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
          ENNReal.toReal_pow]
        exact ENNReal.ofReal_le_ofReal (hnorm.trans_eq (by ring))
      · have heq := hagree R ω (fun y hy i => le_of_not_gt (fun h => he ⟨y, hy, i, h⟩))
        simp [box, heq, indicator_of_notMem he]
    · rw [lintegral_const_mul _ (hv.indicator (hE R)), lintegral_indicator (hE R)]
      exact (mul_le_mul_right (le_iSup₂_of_le t.toNNReal htβ le_rfl) _).trans_lt hR
  exact hu.continuousOn (Frequently.of_forall fun R =>
    boxRootScore_continuousOn (L := L) (n := R + L) Icc_subset_Ici_self F hcont)

namespace Auxiliary850

/-- The lattice variance budget is lower semicontinuous after transferring the intensity-dependent
root score from free boxes. -/
theorem varianceBudget_boxToLattice
    (hagree : ∀ (L R : ℕ) (ω : Bond → Bool),
      (∀ y ∈ cluster ω 0, ∀ i, |y i| ≤ (R : ℤ)) →
      cluster (Auxiliary818.window (Auxiliary818.boxSites (R + L)) ω) 0 = cluster ω 0)
    (htail : ∀ (L : ℕ) (b : ℝ≥0), (b : ℝ≥0∞) < criticalIntensity L → ∀ p : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
        ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
          ((cluster ω 0).encard : ℝ≥0∞) ^ p ∂percolationMeasure L β) atTop (𝓝 0))
    (hui : ∀ (L : ℕ), 1 ≤ L → ∀ (b : ℝ≥0), (b : ℝ≥0∞) < criticalIntensity L → ∀ p : ℕ,
      Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ p},
          ((cluster ω 0).encard : ℝ≥0∞) ^ p ∂percolationMeasure L β) atTop (𝓝 0))
    {L : ℕ} (hL : 1 ≤ L) :
    LowerSemicontinuousOn
      (fun b : ℝ => eta1 L b.toNNReal + eta2 L b.toNNReal +
        ⨆ θ : UnitAddTorus (Fin 6), markVariance L b.toNNReal θ)
      {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  have hflux := fun L hL p hp b hb =>
    Common.RootScore.rootScoreOff_flux_bound_continuous_integral (L := L) hL p hp (b := b) hb
  have hoff := fun L hL p hp F K hF U x hx b hb =>
    Common.RootScore.rootScoreOff_hasDerivWithinAt (L := L) hL p hp (F := F) K hF U x hx (β := b) hb
  exact Common.ParametricScore.variance_budget_lowerSemicontinuousOn_of_inputs
    (fun L hL p hp b hb U x hx F C hF hcont => by
      by_cases hroot : U = ∅ ∧ x = 0
      · obtain ⟨rfl, rfl⟩ := hroot
        have hclose (ω : Bond → Bool) : closeAt ∅ ω = ω := by
          funext e
          simp [closeAt]
        simp only [hclose]
        exact rootScore_boxToLattice hb (hagree L) (htail L b hb p) (hui L hL b hb p) F C hF hcont
      · exact Common.ParametricScore.rootScore_param_continuousOn_of_inputs
          hflux hL p hp hb U x hx F C hF hcont)
    (fun _ hL k hk _ hb =>
      Common.ParametricScore.attachMoment_hasDerivWithinAt_of_inputs hoff hflux hL k hk hb)
    (fun _ hL p hp F K hF U x hx _ hb =>
      Common.RootScore.rootScoreOffComplex_hasDerivWithinAt_of_inputs hoff hflux
        hL p hp (F := F) K hF U x hx hb)
    (fun _ hL p hp F K hF _ hb =>
      Common.RootScore.rootScore_hasDerivWithinAt hL p hp (F := F) K hF hb) hL

end Auxiliary850
end Z6
