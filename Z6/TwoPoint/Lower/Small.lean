module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Lower.Loss
public import Z6.TwoPoint.Library
public import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.ConditionalAlternatingExposureChainAux6

/-!
# Exposing a small cluster first
Source: `tp:lower` (second step).
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Lower

/-- Expose the cluster of `a`, then restore its exterior for the other membership. -/
theorem exposure {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (a b u v : Pt) (S : Set Shape) :
    percolationMeasure L β {ω | (u ∈ cluster ω a ∧ cluster ω a ∈ S) ∧ v ∈ cluster ω b ∧
        cluster ω a ≠ cluster ω b} ≤
      percolationMeasure L β {ω | u ∈ cluster ω a ∧ cluster ω a ∈ S} *
        percolationMeasure L β {ω | v ∈ cluster ω b} := by
  classical
  set P := percolationMeasure L β
  let I := {A : Finset Pt // u ∈ A ∧ (A : Shape) ∈ S ∧ b ∉ A}
  let E : I → Set Config := fun A => {ω | cluster ω a = (A.1 : Shape)}
  have hE : ∀ A, MeasurableSet (E A) := fun A =>
    Bridge.measurable_cluster a (measurableSet_singleton (A.1 : Shape))
  have hV : MeasurableSet {ω : Config | v ∈ cluster ω b} := measurableSet_connected b v
  have hcover : P {ω | (u ∈ cluster ω a ∧ cluster ω a ∈ S) ∧ v ∈ cluster ω b ∧
      cluster ω a ≠ cluster ω b} ≤
      P (⋃ A : I, E A ∩ closeAt A.1 ⁻¹' {ω | v ∈ cluster ω b}) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_all_clusters_finite hs] with ω hfin hω
    obtain ⟨⟨hu, hSω⟩, hv, hne⟩ := hω
    have hco : (((hfin a).toFinset : Finset Pt) : Shape) = cluster ω a := (hfin a).coe_toFinset
    have hb : b ∉ (hfin a).toFinset := by
      rw [Set.Finite.mem_toFinset]; exact (cluster_ne_iff ω a b).1 hne
    refine Set.mem_iUnion.2 ⟨⟨(hfin a).toFinset, by rwa [Set.Finite.mem_toFinset],
      by rwa [hco], hb⟩, hco.symm, ?_⟩
    change v ∈ cluster (closeAt (hfin a).toFinset ω) b
    rw [Aux8X.cluster_closeAt_eq (fun y hy => ?_) hb]
    · exact hv
    · rw [Set.Finite.mem_toFinset] at hy
      rw [hco, cluster_eq_of_mem hy]
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro A B hAB
    refine Set.disjoint_left.2 fun ω hA hB => hAB ?_
    exact Subtype.ext (Finset.coe_injective (hA.symm.trans hB))
  calc _ ≤ _ := hcover
    _ ≤ ∑' A : I, P (E A ∩ closeAt A.1 ⁻¹' {ω | v ∈ cluster ω b}) := measure_iUnion_le _
    _ = ∑' A : I, P (E A) * P (closeAt A.1 ⁻¹' {ω | v ∈ cluster ω b}) :=
        tsum_congr fun A => cluster_conditioning_indep L β A.1 a hV
    _ ≤ ∑' A : I, P (E A) * P {ω | v ∈ cluster ω b} := by
        refine (CompleteLattice.summable (α := ℝ≥0∞)).tsum_le_tsum
          (fun A => mul_le_mul' le_rfl (measure_mono fun ω hω => ?_))
          CompleteLattice.summable
        exact cluster_mono (Aux8X.closeAt_le A.1 ω) b hω
    _ = P (⋃ A, E A) * P {ω | v ∈ cluster ω b} := by
        rw [ENNReal.tsum_mul_right, measure_iUnion hdis hE]
    _ ≤ _ := by
        refine mul_le_mul' (measure_mono ?_) le_rfl
        refine Set.iUnion_subset fun A ω hω => ?_
        have h : cluster ω a = (A.1 : Shape) := hω
        change u ∈ cluster ω a ∧ cluster ω a ∈ S
        rw [h]
        exact ⟨A.2.1, A.2.2.1⟩

/-- Shapes below the size cutoff. -/
def smallShapes (L : ℕ) (β : ℝ≥0) (h : ℝ) : Set Shape := {A | normalizedVolume L β A < h}

theorem measurableSet_smallShapes (L : ℕ) (β : ℝ≥0) (h : ℝ) :
    MeasurableSet (smallShapes L β h) :=
  measurableSet_lt (Bridge.measurable_coe_encard.ennreal_toReal.div_const _) measurable_const

theorem smallShapes_shift (L : ℕ) (β : ℝ≥0) (h : ℝ) (A : Shape) (x : Pt) :
    (· + x) '' A ∈ smallShapes L β h ↔ A ∈ smallShapes L β h := by
  simp only [smallShapes, Set.mem_ofPred_eq, normalizedVolume,
    (add_left_injective x).encard_image]

/-- The displacement mass on small clusters, `μ^sm`. -/
def smallLaw (L : ℕ) (β : ℝ≥0) (h : ℝ) (u : Pt) : ℝ :=
  (percolationMeasure L β {ω | u ∈ cluster ω 0 ∧ cluster ω 0 ∈ smallShapes L β h}).toReal /
    chiReal L β

theorem measurableSet_mem_small (L : ℕ) (β : ℝ≥0) (h : ℝ) (x v : Pt) :
    MeasurableSet {ω : Config | v ∈ cluster ω x ∧ cluster ω x ∈ smallShapes L β h} :=
  (measurableSet_connected x v).inter
    (Bridge.measurable_cluster x (measurableSet_smallShapes L β h))

theorem prob_small_shift (L : ℕ) (β : ℝ≥0) (h : ℝ) (x v : Pt) :
    percolationMeasure L β {ω | v ∈ cluster ω x ∧ cluster ω x ∈ smallShapes L β h} =
      percolationMeasure L β {ω | v - x ∈ cluster ω 0 ∧ cluster ω 0 ∈ smallShapes L β h} := by
  classical
  have e := lintegral_cluster_at L β x
    ({A : Shape | v ∈ A ∧ A ∈ smallShapes L β h}.indicator 1)
  rw [← lintegral_indicator_one (measurableSet_mem_small L β h x v),
    ← lintegral_indicator_one (measurableSet_mem_small L β h 0 (v - x))]
  refine Eq.trans (lintegral_congr fun ω => rfl) (e.trans (lintegral_congr fun ω => ?_))
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, smallShapes_shift, Pi.one_apply]
  simp only [Set.image_add_right, Set.mem_preimage, sub_eq_add_neg]

theorem smallLaw_nonneg (L : ℕ) (β : ℝ≥0) (h : ℝ) (u : Pt) : 0 ≤ smallLaw L β h u :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem smallLaw_le (L : ℕ) (β : ℝ≥0) (h : ℝ) (u : Pt) :
    smallLaw L β h u ≤ normalizedTwoPoint L β u := by
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (twoPoint_ne_top L β u)
    (measure_mono fun ω hω => hω.1)) ENNReal.toReal_nonneg

/-- The mass of `μ^sm` is the size-biased probability of a small cluster. -/
theorem tsum_smallLaw_le {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (h δ : ℝ) (hδ : 0 ≤ δ)
    (hv : volumeBiased L β (fun A => if normalizedVolume L β A < h then 1 else 0) ≤
      ENNReal.ofReal δ) :
    ∑' u, smallLaw L β h u ≤ δ := by
  classical
  have e : ∑' u, percolationMeasure L β
      {ω | u ∈ cluster ω 0 ∧ cluster ω 0 ∈ smallShapes L β h} =
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        (if normalizedVolume L β (cluster ω 0) < h then 1 else 0) ∂percolationMeasure L β := by
    simp_rw [← lintegral_indicator_one (measurableSet_mem_small L β h 0 _)]
    rw [← lintegral_tsum fun u =>
      (measurable_one.indicator (measurableSet_mem_small L β h 0 u)).aemeasurable]
    refine lintegral_congr fun ω => ?_
    by_cases hω : normalizedVolume L β (cluster ω 0) < h
    · rw [ite_eq_left hω, mul_one, ← ENNReal.tsum_set_one, tsum_subtype (cluster ω 0) fun _ =>
        (1 : ℝ≥0∞)]
      refine tsum_congr fun u => ?_
      simp [Set.indicator_apply, smallShapes, hω]
    · simp [smallShapes, hω]
  have hχ0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχ := (susceptibility_lt_top hs).ne
  rw [volumeBiased, ← e, ENNReal.div_le_iff hχ0 hχ] at hv
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ) hv
  rw [ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hδ, ← chiReal_coe] at h2
  simp only [smallLaw]
  rw [tsum_div_const, div_le_iff₀ (chiReal_pos (ofReal_lt_critical hs))]
  exact h2

end Z6.TwoPoint.Lower
end
