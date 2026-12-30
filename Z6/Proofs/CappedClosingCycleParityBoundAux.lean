module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
public import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TwoStageClusterExplorationTranscript

import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-!
# Conditional comparisons for the closing cycle

Compare finite shape distributions at fixed contact labels. The sequential
comparison applies to the remaining parity class after fixing the first class.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators RealInnerProductSpace

namespace Z6.Auxiliary576

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Shape := Finset Site

private theorem lattice_sub (x y : Site) :
    latticeEuclid (x - y) = latticeEuclid x - latticeEuclid y := by
  ext i
  simp [latticeEuclid]

-- The squared distance sum about the centroid is the minimum over all centers.
-- See the finite-sum calculation in SpatialMassFirstDerivative.
private theorem inertia_identity (A : Shape) (v : EuclideanSpace ℝ (Fin 6)) :
    ∑ x ∈ A, ‖v - latticeEuclid x‖ ^ 2 =
      clusterInertia A + (A.card : ℝ) * ‖v - clusterCentre A‖ ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [clusterInertia]
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  have hzero : ∑ x ∈ A, (latticeEuclid x - clusterCentre A) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      clusterCentre, smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]
  have h (x : Site) : v - latticeEuclid x =
      (v - clusterCentre A) - (latticeEuclid x - clusterCentre A) := by abel
  calc
    _ = ∑ x ∈ A, (‖v - clusterCentre A‖ ^ 2 -
          2 * ⟪v - clusterCentre A, latticeEuclid x - clusterCentre A⟫ +
          ‖latticeEuclid x - clusterCentre A‖ ^ 2) :=
      Finset.sum_congr rfl fun x _ =>
        (congrArg (fun u => ‖u‖ ^ 2) (h x)).trans (norm_sub_sq_real _ _)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← inner_sum]
      rw [Finset.sum_sub_distrib] at hzero
      rw [hzero, inner_zero_right, mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul,
        clusterInertia, add_comm]
theorem inertia_mono : Monotone (clusterInertia : Shape → ℝ) := by
  intro A B hab
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x => ‖clusterCentre B - latticeEuclid x‖ ^ 2)
    hab (fun _ _ _ => sq_nonneg _)
  rw [inertia_identity, inertia_identity] at h
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
  exact le_trans (le_add_of_nonneg_right (by positivity)) h
theorem pair_energy (A : Shape) :
    (∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ 2) =
      (A.card : ℝ) * (2 * clusterInertia A) := by
  simp_rw [lattice_sub, inertia_identity, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  change (A.card : ℝ) * clusterInertia A + (A.card : ℝ) * clusterInertia A = _
  ring

/-- Monotone extension to possibly infinite vertex sets. -/
private noncomputable def extend {ι : Type*} (w : (ι → Shape) → ℝ≥0∞)
    (K : ι → Set Site) : ℝ≥0∞ :=
  ⨆ A : ι → Shape, if ∀ i, (A i : Set Site) ⊆ K i then w A else 0

private theorem extend_mono {ι : Type*} (w : (ι → Shape) → ℝ≥0∞) :
    Monotone (extend w) := by
  intro K K' h
  refine iSup_le fun A => ?_
  by_cases hA : ∀ i, (A i : Set Site) ⊆ K i
  · rw [extend, ite_eq_left hA]
    exact le_iSup_of_le A (le_of_eq (ite_eq_left (fun i => (hA i).trans (h i))).symm)
  · simp [extend, hA]

private theorem extend_meas {ι : Type*} [Fintype ι] (w : (ι → Shape) → ℝ≥0∞) :
    Measurable (extend w) := by
  refine Measurable.iSup fun A => Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    ((measurable_const (a := (A i : Set Site))).subset (measurable_pi_apply i)).setOf

private theorem extend_finset {ι : Type*} {w : (ι → Shape) → ℝ≥0∞}
    (hw : Monotone w) (A : ι → Shape) :
    extend w (fun i => (A i : Set Site)) = w A := by
  refine le_antisymm (iSup_le fun B => ?_) (le_iSup_of_le A ?_)
  · split_ifs with h
    · exact hw (fun i => Finset.coe_subset.mp (h i))
    · exact zero_le
  · simp

/-- Expand a cluster test by its countable finite fibers. -/
private theorem series_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (K : Ω → ι → Set Site) (hK : Measurable K)
    (hf : ∀ᵐ ω ∂μ, ∀ i, (K ω i).Finite) (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w) :
    (∑' A : ι → Shape, μ.restrict E {ω | ∀ i, K ω i = (A i : Set Site)} * w A) =
      ∫⁻ ω in E, extend w (K ω) ∂μ := by
  let F (A : ι → Shape) : Set Ω := {ω | ∀ i, K ω i = (A i : Set Site)}
  have hF (A : ι → Shape) : MeasurableSet (F A) := by
    change MeasurableSet {ω | ∀ i, K ω i = (A i : Set Site)}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp hK) (measurableSet_singleton _)
  change (∑' A, μ.restrict E (F A) * w A) = _
  have hin (A : ι → Shape) : μ.restrict E (F A) * w A =
      ∫⁻ ω in E, (F A).indicator (fun _ => w A) ω ∂μ := by
    rw [lintegral_indicator_const (hF A), mul_comm]
  simp_rw [hin]
  rw [← lintegral_tsum (fun A => (measurable_const.indicator (hF A)).aemeasurable)]
  refine lintegral_congr_ae ((ae_restrict_of_ae hf).mono fun ω hω => ?_)
  let A : ι → Shape := fun i => (hω i).toFinset
  have hA (i : ι) : (A i : Set Site) = K ω i := (hω i).coe_toFinset
  change (∑' B, (F B).indicator (fun _ => w B) ω) = extend w (K ω)
  rw [tsum_eq_single A]
  · rw [Set.indicator_of_mem (show ω ∈ F A from fun i => (hA i).symm)]
    exact ((congrArg (extend w) (funext hA)).symm.trans (extend_finset hw A)).symm
  · intro B hB
    refine Set.indicator_of_notMem (fun h => hB (funext fun i => ?_)) _
    exact Finset.coe_injective ((h i).symm.trans (hA i).symm)

noncomputable abbrev cut := Auxiliary78.Domain.cut

private theorem cut_le (D : Set Site) (ω : Config) : cut D ω ≤ ω := by
  intro e
  unfold cut Auxiliary78.Domain.cut
  split_ifs
  · rfl
  · exact Bool.false_le _

private theorem cut_mono {D D' : Set Site} (h : D ⊆ D') (ω : Config) :
    cut D ω ≤ cut D' ω := by
  intro e
  unfold cut Auxiliary78.Domain.cut
  split_ifs with he he'
  · rfl
  · exact (he' fun x hx => h (he x hx)).elim
  · exact Bool.false_le _
  · exact le_rfl

private theorem meas_cut (D : Set Site) : Measurable (cut D) := by
  refine Measurable.of_eval fun e => ?_
  change Measurable (fun ω : Config => if ∀ x ∈ e.1, x ∈ D then ω e else false)
  split_ifs
  · exact measurable_pi_apply e
  · exact measurable_const

private theorem cut_cluster_meas {ι : Type*} (D : ι → Set Site) (r : ι → Site) :
    Measurable (fun ω : ι → Config => fun i => cluster (cut (D i) (ω i)) (r i)) :=
  Measurable.of_eval fun i =>
    (Bridge.measurable_cluster _).comp ((meas_cut _).comp (measurable_pi_apply i))

private theorem mem_off {ω : Config} {U A : Shape} {r : Site} (hr : r ∈ A) :
    (A : Set Site) ∈ clustersOff U ω ↔
      r ∉ U ∧ cluster (closeAt U ω) r = A := by
  constructor
  · rintro ⟨x, hx, hA⟩
    have hm : r ∈ cluster (closeAt U ω) x := hA ▸ hr
    have hn : r ∉ U := by
      rcases Relation.ReflTransGen.cases_tail hm with rfl | ⟨b, _, _, hb⟩
      · exact hx
      · intro hy
        unfold closeAt at hb
        rw [ite_eq_left ⟨r, hy, Sym2.mem_mk_right b r⟩] at hb
        exact Bool.false_ne_true hb
    exact ⟨hn, (cluster_eq_of_mem hm).trans hA.symm⟩
  · exact fun h => ⟨r, h.1, h.2.symm⟩

private theorem cut_off (U : Shape) (ω : Config) : cut ((U : Set Site)ᶜ) ω = closeAt U ω := by
  funext e
  unfold cut Auxiliary78.Domain.cut closeAt
  split_ifs with h k k
  · obtain ⟨x, hx, he⟩ := k
    exact (h x he hx).elim
  · rfl
  · rfl
  · exact (h fun x he hx => k ⟨x, hx, he⟩).elim

private theorem cut_univ (ω : Config) : cut Set.univ ω = ω := by
  funext e
  simp [Auxiliary78.Domain.cut]

theorem off_empty (A : Shape) (ω : Config) :
    (A : Set Site) ∈ clustersOff ∅ ω ↔ (A : Set Site) ∈ clusters ω := by
  have he : closeAt (∅ : Shape) ω = ω := by
    rw [← cut_off]
    simpa using cut_univ ω
  simp [clustersOff, clusters, he, eq_comm]

private theorem ae_cut_prod {ι : Type*} [Fintype ι] {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : ι → Set Site) (r : ι → Site) :
    ∀ᵐ ω ∂Measure.pi (fun _ : ι => percolationMeasure L β),
      ∀ i, (cluster (cut (D i) (ω i)) (r i)).Finite := by
  rw [ae_all_iff]
  intro i
  refine ((measurePreserving_eval (fun _ : ι => percolationMeasure L β) i).quasiMeasurePreserving.ae
    (Auxiliary45.ae_all_clusters_finite hb)).mono fun ω hω => ?_
  exact (hω (r i)).subset (cluster_mono (cut_le _ _) _)

private theorem ae_cut_shared {ι : Type*} [Fintype ι] {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) (r : ι → Site) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ i, (cluster (cut D ω) (r i)).Finite :=
  (Auxiliary45.ae_all_clusters_finite hb).mono fun _ω hω i =>
    (hω (r i)).subset (cluster_mono (cut_le _ _) _)

private noncomputable def independentMass {ι : Type*} [Fintype ι]
    (L : ℕ) (β : ℝ≥0) (U A : ι → Shape) : ℝ≥0∞ :=
  ∏ i, percolationMeasure L β {ω | (A i : Set Site) ∈ clustersOff (U i) ω}

private noncomputable def distinctMass {ι : Type*} (L : ℕ) (β : ℝ≥0)
    (U : Shape) (A : ι → Shape) : ℝ≥0∞ :=
  percolationMeasure L β {ω | (∀ i, (A i : Set Site) ∈ clustersOff U ω) ∧ Function.Injective A}

private theorem independent_series {ι : Type*} [Fintype ι] {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U : ι → Shape) (r : ι → Site) (hr : ∀ i, r i ∉ U i)
    (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w)
    (hroot : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    (∑' A, independentMass L β U A * w A) =
      ∫⁻ ω, extend w (fun i => cluster (cut ((U i : Set Site)ᶜ) (ω i)) (r i))
        ∂Measure.pi (fun _ : ι => percolationMeasure L β) := by
  rw [← setLIntegral_univ, ← series_eq _ _ _ (cut_cluster_meas _ _) (ae_cut_prod hb _ _) _ hw]
  refine tsum_congr fun A => ?_
  by_cases hA : w A = 0
  · simp [hA]
  have he (i : ι) : {ω : Config | (A i : Set Site) ∈ clustersOff (U i) ω} =
      {ω | cluster (cut ((U i : Set Site)ᶜ) ω) (r i) = (A i : Set Site)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_off (hroot A hA i), hr i, not_false_eq_true, true_and, cut_off]
  simp only [independentMass, Measure.restrict_univ, he]
  rw [← Measure.pi_pi]
  congr 1
  congr 1
  ext ω
  simp [Set.mem_pi]

private theorem distinct_series {ι : Type*} [Fintype ι] {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Shape) (r : ι → Site) (hr : ∀ i, r i ∉ U)
    (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w)
    (hroot : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    let K := fun (ω : Config) i => cluster (cut ((U : Set Site)ᶜ) ω) (r i)
    (∑' A, distinctMass L β U A * w A) =
      ∫⁻ ω in {ω | Function.Injective (K ω)}, extend w (K ω) ∂percolationMeasure L β := by
  dsimp only
  let K := fun (ω : Config) i => cluster (cut ((U : Set Site)ᶜ) ω) (r i)
  have hK : Measurable K := Measurable.of_eval fun i =>
    (Bridge.measurable_cluster _).comp (meas_cut _)
  have he : MeasurableSet {ω | Function.Injective (K ω)} := by
    change MeasurableSet {ω | ∀ i j, K ω i = K ω j → i = j}
    simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      rw [show {ω | ¬ K ω i = K ω j} = {ω | K ω i = K ω j}ᶜ by rfl]
      apply MeasurableSet.compl
      simp_rw [Set.ext_iff, Set.ofPred_forall]
      exact MeasurableSet.iInter fun x : Site =>
        ((((measurable_set_mem x).comp ((measurable_pi_apply i).comp hK)).iff
          ((measurable_set_mem x).comp ((measurable_pi_apply j).comp hK)))).setOf
  rw [← series_eq _ _ K hK (ae_cut_shared hb _ _) _ hw]
  refine tsum_congr fun A => ?_
  by_cases hA : w A = 0
  · simp [hA]
  have hmeas : MeasurableSet {ω | ∀ i, K ω i = (A i : Set Site)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      ((measurable_pi_apply i).comp hK) (measurableSet_singleton _)
  rw [Measure.restrict_apply hmeas]
  unfold distinctMass
  congr 1
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have he' (i : ι) : (A i : Set Site) ∈ clustersOff U ω ↔ K ω i = (A i : Set Site) := by
    simp only [mem_off (hroot A hA i), hr i, not_false_eq_true, true_and, K, cut_off]
  simp only [he']
  have hk (h : ∀ i, K ω i = (A i : Set Site)) : Function.Injective (K ω) ↔ Function.Injective A := by
    rw [funext h]
    exact ⟨fun hi i j hij => hi (congrArg (fun B : Shape => (B : Set Site)) hij),
      fun hi i j hij => hi (Finset.coe_injective hij)⟩
  exact and_congr_right fun h => (hk h).symm

@[expose] def Sequential (L : ℕ) (β : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (U : Shape) (r : Fin n → Site), (∀ i, r i ∉ U) →
    ∀ f : (Fin n → Set Site) → ℝ≥0∞, Monotone f → Measurable f →
      (∫⁻ ω in {ω | Function.Injective (fun i => cluster (cut ((U : Set Site)ᶜ) ω) (r i))},
        f (fun i => cluster (cut ((U : Set Site)ᶜ) ω) (r i)) ∂percolationMeasure L β) ≤
      ∫⁻ ω, f (fun i => cluster (cut ((U : Set Site)ᶜ) (ω i)) (r i))
        ∂Measure.pi (fun _ : Fin n => percolationMeasure L β)

private theorem distinct_le_independent {ι : Type*} [Fintype ι] {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hseq : Sequential L β)
    (U : Shape) (r : ι → Site) (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w)
    (hroot : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    (∑' A, distinctMass L β U A * w A) ≤ ∑' A, independentMass L β (fun _ => U) A * w A := by
  by_cases hr : ∀ i, r i ∉ U
  · let e := (Fintype.equivFin ι).symm
    let b := Equiv.piCongrLeft (fun _ : ι => Shape) e
    let w' (A : Fin (Fintype.card ι) → Shape) := w (b A)
    have hbA (A) (i) : b A i = A (e.symm i) := by
      simp [b, Equiv.piCongrLeft_apply]
    have hw' : Monotone w' := fun _ _ h => hw fun i => by
      simpa only [hbA] using h (e.symm i)
    have hroot' (A) (hA : w' A ≠ 0) (i) : r (e i) ∈ A i := by
      simpa [b, Equiv.piCongrLeft_apply] using hroot (b A) hA (e i)
    rw [← b.tsum_eq, ← b.tsum_eq]
    have hd (A : Fin (Fintype.card ι) → Shape) :
        distinctMass L β U (b A) = distinctMass L β U A := by
      unfold distinctMass
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, hbA]
      rw [show b A = A ∘ e.symm from funext (hbA A)]
      exact and_congr (e.symm.forall_congr fun _ => Iff.rfl)
        ⟨fun h i j hij => e.injective (h (by simpa using hij)),
          fun h => h.comp e.symm.injective⟩
    have hi (A : Fin (Fintype.card ι) → Shape) :
        independentMass L β (fun _ => U) (b A) = independentMass L β (fun _ => U) A := by
      simp only [independentMass, hbA]
      exact e.symm.prod_comp (fun i => percolationMeasure L β
        {ω | (A i : Set Site) ∈ clustersOff U ω})
    simp only [hd, hi]
    change (∑' A, distinctMass L β U A * w' A) ≤
      ∑' A, independentMass L β (fun _ => U) A * w' A
    rw [distinct_series hb U (r ∘ e) (fun i => hr (e i)) w' hw' hroot',
      independent_series hb (fun _ => U) (r ∘ e) (fun i => hr (e i)) w' hw' hroot']
    exact hseq _ U (r ∘ e) (fun i => hr (e i)) _ (extend_mono _) (extend_meas _)
  · push Not at hr
    obtain ⟨i, hi⟩ := hr
    refine (le_of_eq ?_).trans zero_le
    refine tsum_eq_zero_iff.mpr fun A => ?_
    by_cases hA : w A = 0
    · simp [hA]
    have he : {ω : Config | (∀ j, (A j : Set Site) ∈ clustersOff U ω) ∧
        Function.Injective A} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun ω h =>
        (mem_off (hroot A hA i)).mp (h.1 i) |>.1 hi
    simp [distinctMass, he]

private theorem independent_domain_le {ι : Type*} [Fintype ι] {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U V : ι → Shape) (hVU : ∀ i, V i ⊆ U i) (r : ι → Site)
    (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w)
    (hroot : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    (∑' A, independentMass L β U A * w A) ≤ ∑' A, independentMass L β V A * w A := by
  by_cases hr : ∀ i, r i ∉ U i
  · rw [independent_series hb U r hr w hw hroot,
      independent_series hb V r (fun i hi => hr i (hVU i hi)) w hw hroot]
    exact lintegral_mono fun ω => extend_mono w fun i =>
      cluster_mono (cut_mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (hVU i))) (ω i)) (r i)
  · push Not at hr
    obtain ⟨i, hi⟩ := hr
    refine (le_of_eq ?_).trans zero_le
    refine tsum_eq_zero_iff.mpr fun A => ?_
    by_cases hA : w A = 0
    · simp [hA]
    have he : {ω : Config | (A i : Set Site) ∈ clustersOff (U i) ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω h =>
        (mem_off (hroot A hA i)).mp h |>.1 hi
    unfold independentMass
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he, measure_empty]), zero_mul]

section Layers

variable {ι : Type*} [Fintype ι]

abbrev distinctEvent (U : Shape) (A : ι → Shape) : Set Config :=
  {ω | (∀ i, (A i : Set Site) ∈ clustersOff U ω) ∧ Function.Injective A}

private theorem meas_distinct (U : Shape) (A : ι → Shape) :
    MeasurableSet (distinctEvent U A) := by
  by_cases h : Function.Injective A
  · simp only [distinctEvent, h, and_true, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => Auxiliary45.measurableSet_mem_clustersOff U _
  · simp [distinctEvent, h]

abbrev unionShapes (A : ι → Shape) : Shape := Finset.univ.biUnion A

private theorem mem_union (A : ι → Shape) (i : ι) {x : Site} (hx : x ∈ A i) :
    x ∈ unionShapes A := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

private theorem outside_iff (B : ι → Shape) {ω : Config}
    (hB : ω ∈ distinctEvent ∅ B) (A : Shape) :
    (A : Set Site) ∈ clustersOff (unionShapes B) ω ↔
      (A : Set Site) ∈ clusters ω ∧ A ∉ Set.range B := by
  have hfull i := (off_empty (B i) ω).mp (hB.1 i)
  have heq (x : Site) (hx : x ∉ unionShapes B) :
      cluster (closeAt (unionShapes B) ω) x = cluster ω x := by
    have hd : cluster ω x ⊆ ((unionShapes B : Shape) : Set Site)ᶜ := by
      intro y hy hyU
      obtain ⟨j, -, hyj⟩ := Finset.mem_biUnion.mp hyU
      obtain ⟨r, hr⟩ := hfull j
      have hy' : y ∈ cluster ω r := hr ▸ hyj
      have hxr := (cluster_eq_of_mem hy).symm.trans (cluster_eq_of_mem hy')
      apply hx
      apply mem_union B j
      change x ∈ (B j : Set Site)
      rw [← hr, ← hxr]
      exact mem_cluster_self ω x
    refine (cluster_mono (by rw [← cut_off]; exact cut_le _ _) x).antisymm ?_
    intro y hy
    change Relation.ReflTransGen _ x y at hy ⊢
    induction hy with
    | refl => exact .refl
    | @tail a b ha hab ih =>
      refine ih.tail ⟨hab.1, ?_⟩
      unfold closeAt
      rw [ite_eq_right]
      · exact hab.2
      · rintro ⟨z, hz, he⟩
        rcases Sym2.mem_iff.mp he with rfl | rfl
        · exact hd ha hz
        · exact hd (ha.tail hab) hz
  constructor
  · rintro ⟨x, hx, ha⟩
    rw [heq x hx] at ha
    refine ⟨⟨x, ha.symm⟩, ?_⟩
    rintro ⟨j, rfl⟩
    apply hx
    apply mem_union B j
    change x ∈ (B j : Set Site)
    rw [ha]
    exact mem_cluster_self ω x
  · rintro ⟨⟨x, ha⟩, hn⟩
    have hx : x ∉ unionShapes B := by
      intro h
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
      obtain ⟨r, hr⟩ := hfull j
      exact hn ⟨j, Finset.coe_injective
        (hr.symm.trans ((cluster_eq_of_mem (hr ▸ hj)).symm.trans ha))⟩
    exact ⟨x, hx, ((heq x hx).trans ha).symm⟩

private theorem distinct_inter {κ : Type*} [Fintype κ] (L : ℕ) (β : ℝ≥0)
    (B : ι → Shape) (A : κ → Shape) :
    percolationMeasure L β (distinctEvent ∅ B ∩ distinctEvent (unionShapes B) A) =
      distinctMass L β ∅ B * distinctMass L β (unionShapes B) A := by
  let touch : Set Bond := {e | ∃ x ∈ unionShapes B, x ∈ e.1}
  apply Auxiliary218.indep_percolation L β (S := touch) (T := touchᶜ) disjoint_compl_right
    (meas_distinct _ _) (meas_distinct _ _)
  · intro ω η he
    have transfer (ω η : Config) (he : ∀ e ∈ touch, ω e = η e) :
        ω ∈ distinctEvent ∅ B → η ∈ distinctEvent ∅ B := by
      rintro ⟨hB, hi⟩
      refine ⟨fun i => (off_empty _ _).mpr ?_, hi⟩
      obtain ⟨r, hr⟩ := (off_empty _ _).mp (hB i)
      have hm : r ∈ B i := by change r ∈ (B i : Set Site); rw [← hr]; exact mem_cluster_self ω r
      exact ⟨r, (Auxiliary59.cluster_eq_of_agree_touching (B i) r hm ω η
        (fun e ⟨x, hx, hxe⟩ => he e ⟨x, mem_union B i hx, hxe⟩)).mp hr⟩
    exact ⟨transfer ω η he, transfer η ω fun e h => (he e h).symm⟩
  · intro ω η he
    have hclose : closeAt (unionShapes B) ω = closeAt (unionShapes B) η := by
      funext e
      unfold closeAt
      by_cases h : e ∈ touch
      · simp only [show (∃ x ∈ unionShapes B, x ∈ e.1) from h, ite_true]
      · exact (ite_eq_right h).trans ((he e h).trans (ite_eq_right h).symm)
    simp only [distinctEvent, Set.mem_ofPred_eq, clustersOff, hclose]

abbrev Sample (ι : Type*) := Option ι → Config
abbrev Law (ι : Type*) := Sample ι → (ι → Shape) → Prop

noncomputable abbrev ensemble (L : ℕ) (β : ℝ≥0) (ι : Type*) [Fintype ι] :
    Measure (Sample ι) := Measure.pi fun _ => percolationMeasure L β

abbrev genuineLaw : Law ι :=
  fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A

abbrev hybridLaw (p : ι → Prop) (U : (ι → Shape) → Shape)
    (V : (ι → Shape) → ι → Shape) : Law ι :=
  fun ω A =>
    ω none ∈ distinctEvent (U A) (fun i : Subtype p => A i) ∧
      ∀ i : {i // ¬ p i}, (A i : Set Site) ∈ clustersOff (V A i) (ω (some i.val))

abbrev separateLaw (U : (ι → Shape) → ι → Shape) : Law ι :=
  fun ω A => ∀ i, (A i : Set Site) ∈ clustersOff (U A i) (ω (some i))

omit [Fintype ι] in
private theorem hybrid_event (p : ι → Prop) (U V) (A : ι → Shape) :
    {ω : Sample ι | hybridLaw p U V ω A} = Set.univ.pi
      (fun j : Option ι => match j with
        | none => distinctEvent (U A) (fun i : Subtype p => A i)
        | some i => if p i then Set.univ else {ω | (A i : Set Site) ∈ clustersOff (V A i) ω}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, hybridLaw, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨h, h'⟩ (i | i)
    · exact h
    · by_cases hi : p i
      · simp [hi]
      · simpa only [hi, ite_false, Set.mem_ofPred_eq] using h' ⟨i, hi⟩
  · intro h
    refine ⟨h none, fun i => ?_⟩
    simpa only [i.2, ite_false, Set.mem_ofPred_eq] using h (some i.val)

theorem meas_hybrid (p : ι → Prop) (U V) (A : ι → Shape) :
    MeasurableSet {ω : Sample ι | hybridLaw p U V ω A} := by
  rw [hybrid_event]
  refine MeasurableSet.pi (Set.to_countable _) fun j _ => ?_
  cases j with
  | none => exact meas_distinct _ _
  | some i =>
    dsimp only
    split_ifs
    · exact MeasurableSet.univ
    · exact Auxiliary45.measurableSet_mem_clustersOff _ _

private theorem hybrid_prob (L : ℕ) (β : ℝ≥0) (p : ι → Prop) (U V) (A : ι → Shape) :
    ensemble L β ι {ω | hybridLaw p U V ω A} =
      distinctMass L β (U A) (fun i : Subtype p => A i) *
        independentMass L β (fun i : {i // ¬ p i} => V A i) (fun i => A i) := by
  rw [hybrid_event, Measure.pi_pi, Fintype.prod_option]
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  have hp : (∏ i : Subtype p, percolationMeasure L β
      (if p i.val then Set.univ else {ω | (A i : Set Site) ∈ clustersOff (V A i) ω})) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [i.2]
  rw [hp, one_mul]
  exact Finset.prod_congr rfl fun i _ => by simp only [i.2, ite_false]

theorem meas_genuine (A : ι → Shape) : MeasurableSet {ω : Sample ι | genuineLaw ω A} := by
  have he : {ω : Sample ι | genuineLaw ω A} = Function.eval none ⁻¹' distinctEvent ∅ A := by
    ext ω
    simp [genuineLaw, distinctEvent, off_empty]
  rw [he]
  exact (meas_distinct _ _).preimage (measurable_pi_apply none)

theorem meas_separate (U) (A : ι → Shape) :
    MeasurableSet {ω : Sample ι | separateLaw U ω A} := by
  change MeasurableSet {ω : Sample ι | ∀ i, (A i : Set Site) ∈ clustersOff (U A i) (ω (some i))}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (Auxiliary45.measurableSet_mem_clustersOff _ _).preimage (measurable_pi_apply (some i))

private theorem separate_prob (L : ℕ) (β : ℝ≥0) (U) (A : ι → Shape) :
    ensemble L β ι {ω | separateLaw U ω A} = independentMass L β (U A) A := by
  let E : Option ι → Set Config := fun
    | none => Set.univ
    | some i => {ω | (A i : Set Site) ∈ clustersOff (U A i) ω}
  have he : {ω | separateLaw U ω A} = Set.univ.pi E := by
    ext ω
    simp only [separateLaw, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i => by cases i <;> simp [E, h], fun h i => h (some i)⟩
  rw [he, Measure.pi_pi, Fintype.prod_option]
  simp [E, independentMass]

private noncomputable abbrev splitShapes (p : ι → Prop) :=
  Equiv.piEquivPiSubtypeProd p (fun _ => Shape)

private theorem genuine_prob (L : ℕ) (β : ℝ≥0) (p : ι → Prop) (A : ι → Shape) :
    ensemble L β ι {ω | genuineLaw ω A} =
      distinctMass L β ∅ (fun i : Subtype p => A i) *
        distinctMass L β (unionShapes (fun i : Subtype p => A i))
          (fun i : {i // ¬ p i} => A i) := by
  let B : Subtype p → Shape := fun i => A i
  let C : {i // ¬ p i} → Shape := fun i => A i
  have he : {ω : Sample ι | genuineLaw ω A} =
      Function.eval none ⁻¹' (distinctEvent ∅ B ∩ distinctEvent (unionShapes B) C) := by
    ext ω
    change _ ↔ ω none ∈ distinctEvent ∅ B ∧ ω none ∈ distinctEvent (unionShapes B) C
    constructor
    · rintro ⟨h, hi⟩
      have hB : ω none ∈ distinctEvent ∅ B :=
        ⟨fun i => (off_empty _ _).mpr (h i), fun _ _ e => Subtype.ext (hi e)⟩
      refine ⟨hB, fun i => (outside_iff B hB _).2 ⟨h i, ?_⟩, ?_⟩
      · rintro ⟨j, hj⟩
        exact i.2 (hi hj ▸ j.2)
      · exact fun _ _ e => Subtype.ext (hi e)
    · rintro ⟨hB, hC⟩
      have hC' (i : {i // ¬ p i}) := (outside_iff B hB _).1 (hC.1 i)
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · by_cases hi : p i
        · exact (off_empty _ _).mp (hB.1 ⟨i, hi⟩)
        · exact (hC' ⟨i, hi⟩).1
      · by_cases hi : p i <;> by_cases hj : p j
        · exact congrArg Subtype.val (hB.2 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij)
        · exact ((hC' ⟨j, hj⟩).2 ⟨⟨i, hi⟩, hij⟩).elim
        · exact ((hC' ⟨i, hi⟩).2 ⟨⟨j, hj⟩, hij.symm⟩).elim
        · exact congrArg Subtype.val (hC.2 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij)
  rw [he, (measurePreserving_eval (fun _ : Option ι => percolationMeasure L β) none).measure_preimage
    ((meas_distinct _ _).inter (meas_distinct _ _)).nullMeasurableSet, distinct_inter]

@[expose] noncomputable def atomSum (L : ℕ) (β : ℝ≥0) (law : Law ι)
    (w : (ι → Shape) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A, ensemble L β ι {ω | law ω A} * w A

omit [Fintype ι] in
private theorem restrict_merge (p : ι → Prop) (B : Subtype p → Shape)
    (C : {i // ¬ p i} → Shape) :
    (∀ i : Subtype p, (splitShapes p).symm (B, C) i = B i) ∧
      (∀ i : {i // ¬ p i}, (splitShapes p).symm (B, C) i = C i) := by
  exact ⟨fun i => congrFun (congrArg Prod.fst ((splitShapes p).apply_symm_apply (B, C))) i,
    fun i => congrFun (congrArg Prod.snd ((splitShapes p).apply_symm_apply (B, C))) i⟩

omit [Fintype ι] in
private theorem merge_mono (p : ι → Prop) (B : Subtype p → Shape) :
    Monotone (fun C : {i // ¬ p i} → Shape => (splitShapes p).symm (B, C)) := by
  intro A C h i
  change (splitShapes p).symm (B, A) i ⊆ (splitShapes p).symm (B, C) i
  by_cases hi : p i
  · rw [(restrict_merge p B A).1 ⟨i, hi⟩, (restrict_merge p B C).1 ⟨i, hi⟩]
  · rw [(restrict_merge p B A).2 ⟨i, hi⟩, (restrict_merge p B C).2 ⟨i, hi⟩]
    exact h ⟨i, hi⟩

private theorem atomSum_split (L : ℕ) (β : ℝ≥0) (p : ι → Prop) (law : Law ι)
    (w : (ι → Shape) → ℝ≥0∞) (a : (Subtype p → Shape) → ℝ≥0∞)
    (b : (Subtype p → Shape) → ({i // ¬ p i} → Shape) → ℝ≥0∞)
    (h : ∀ A, ensemble L β ι {ω | law ω A} = a (fun i => A i) * b (fun i => A i) (fun i => A i)) :
    atomSum L β law w = ∑' B, a B * ∑' C, b B C * w ((splitShapes p).symm (B, C)) := by
  unfold atomSum
  rw [← (splitShapes p).symm.tsum_eq, tsum_prod']
  refine tsum_congr fun B => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  rw [h, funext (restrict_merge p B C).1, funext (restrict_merge p B C).2, mul_assoc]

theorem genuine_le_hybrid {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : Sequential L β) (p : ι → Prop) (r : ι → Site) (w : (ι → Shape) → ℝ≥0∞)
    (hw : Monotone w) (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    atomSum L β genuineLaw w ≤
      atomSum L β (hybridLaw p (fun _ => ∅) (fun A _ => unionShapes (fun i : Subtype p => A i))) w := by
  let V (A : ι → Shape) (_ : ι) := unionShapes (fun i : Subtype p => A i)
  let law := hybridLaw p (fun _ => ∅) V
  change atomSum L β genuineLaw w ≤ atomSum L β law w
  have h₁ := atomSum_split L β p genuineLaw w (distinctMass L β ∅)
    (fun B => distinctMass L β (unionShapes B)) (genuine_prob L β p)
  have h₂ := atomSum_split L β p law w (distinctMass L β ∅)
    (fun B => independentMass L β (fun _ => unionShapes B))
    (hybrid_prob L β p (fun _ => ∅) V)
  rw [h₁, h₂]
  refine tsum_le_tsum fun B => mul_le_mul_right ?_ _
  exact distinct_le_independent hb hs (unionShapes B) (fun i : {i // ¬ p i} => r i) _
    (hw.comp (merge_mono p B)) fun C hC i => by
      simpa only [(restrict_merge p B C).2 i] using hr ((splitShapes p).symm (B, C)) hC i

theorem hybrid_le_separate {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hs : Sequential L β)
    (p : ι → Prop) (r : ι → Site) (U : ({i // ¬ p i} → Shape) → Shape)
    (V : ({i // ¬ p i} → Shape) → Subtype p → Shape)
    (hV : ∀ B i, V B i ⊆ U B)
    (D : (ι → Shape) → ι → Shape)
    (hDp : ∀ A (i : Subtype p), D A i = V (fun j => A j) i)
    (hDq : ∀ A (i : {i // ¬ p i}), D A i = ∅)
    (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w)
    (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    atomSum L β (hybridLaw p (fun A => U (fun j => A j)) (fun _ _ => ∅)) w ≤
      atomSum L β (separateLaw D) w := by
  let q : ι → Prop := fun i => ¬ p i
  let ep : {i // ¬ q i} ≃ Subtype p :=
    Equiv.subtypeEquivRight (fun _ => not_not)
  let u (B : Subtype q → Shape) := independentMass L β (fun _ => ∅) B
  let v (B : Subtype q → Shape) (A : {i // ¬ q i} → Shape) :=
    distinctMass L β (U B) (A ∘ ep.symm)
  let v' (B : Subtype q → Shape) (A : {i // ¬ q i} → Shape) :=
    independentMass L β (fun i => V B (ep i)) A
  have h1 (A : ι → Shape) :
      ensemble L β ι {ω | hybridLaw p (fun A => U (fun j => A j)) (fun _ _ => ∅) ω A} =
        u (fun i => A i) * v (fun i => A i) (fun i => A i) := by
    rw [hybrid_prob, mul_comm]
    rfl
  have h2 (A : ι → Shape) :
      ensemble L β ι {ω | separateLaw D ω A} =
        u (fun i => A i) * v' (fun i => A i) (fun i => A i) := by
    rw [separate_prob]
    unfold u v' independentMass
    rw [← Fintype.prod_subtype_mul_prod_subtype q]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [hDq A i]
    · exact Finset.prod_congr rfl fun i _ => by
        have he : (ep i).val = i.val := rfl
        simpa only [he] using congrArg (fun S => percolationMeasure L β
          {ω | (A i : Set Site) ∈ clustersOff S ω}) (hDp A (ep i))
  rw [atomSum_split L β q _ w u v h1, atomSum_split L β q _ w u v' h2]
  refine tsum_le_tsum fun B => mul_le_mul_right ?_ _
  let r' (i : {i // ¬ q i}) := r i
  let w' (A : {i // ¬ q i} → Shape) := w ((splitShapes q).symm (B, A))
  have hw' : Monotone w' := hw.comp (merge_mono q B)
  have hr' (A) (hA : w' A ≠ 0) (i) : r' i ∈ A i := by
    simpa only [r', (restrict_merge q B A).2 i] using hr ((splitShapes q).symm (B, A)) hA i
  have hv (A : {i // ¬ q i} → Shape) : v B A = distinctMass L β (U B) A := by
    unfold v distinctMass
    congr 1
    ext ω
    exact and_congr (ep.symm.forall_congr fun _ => Iff.rfl)
      ⟨fun hi i j h => ep.injective (hi (by simpa using h)),
        fun hi => hi.comp ep.symm.injective⟩
  simp only [hv]
  exact (distinct_le_independent hb hs (U B) r' w' hw' hr').trans
    (independent_domain_le hb _ _ (fun i => hV B (ep i)) r' w' hw' hr')

theorem separate_le_full {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (p : ι → Prop) (r : ι → Site)
    (V : (Subtype p → Shape) → {i // ¬ p i} → Shape)
    (D : (ι → Shape) → ι → Shape)
    (hDp : ∀ A (i : Subtype p), D A i = ∅)
    (hDq : ∀ A (i : {i // ¬ p i}), D A i = V (fun j => A j) i)
    (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w)
    (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    atomSum L β (separateLaw D) w ≤ atomSum L β (separateLaw (fun _ _ => ∅)) w := by
  let u (B : Subtype p → Shape) := independentMass L β (fun _ => ∅) B
  have he (A : ι → Shape) :
      ensemble L β ι {ω | separateLaw D ω A} =
        u (fun i => A i) * independentMass L β (V (fun i => A i)) (fun i => A i) := by
    rw [separate_prob]
    unfold u independentMass
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [hDp A i]
    · exact Finset.prod_congr rfl fun i _ => by rw [hDq A i]
  have hf (A : ι → Shape) :
      ensemble L β ι {ω | separateLaw (fun _ _ => ∅) ω A} =
        u (fun i => A i) * independentMass L β (fun _ : {i // ¬ p i} => ∅) (fun i => A i) := by
    rw [separate_prob]
    unfold u independentMass
    exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
  rw [atomSum_split L β p _ w u (fun B => independentMass L β (V B)) he,
    atomSum_split L β p _ w u (fun _ => independentMass L β (fun _ => ∅)) hf]
  refine tsum_le_tsum fun B => mul_le_mul_right ?_ _
  exact independent_domain_le hb _ _ (fun _ => Finset.empty_subset _) (fun i : {i // ¬p i} => r i) _
    (hw.comp (merge_mono p B)) fun C hC i => by
      simpa only [(restrict_merge p B C).2 i] using hr ((splitShapes p).symm (B, C)) hC i

end Layers

end Z6.Auxiliary576
