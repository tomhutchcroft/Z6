module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.ExteriorDeficitByRootExposureAux

/-! # Deficits revealed by exposing the first root cluster -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Z6.Auxiliary558

private theorem measure_partition {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (x : {x : Site // x ∉ U}) (S : Set Config) (hS : MeasurableSet S) :
    percolationMeasure L β S =
      ∑' C : ExteriorSet U, percolationMeasure L β (S ∩ clusterEvent U x C.val) := by
  have h := lintegral_exterior_partition hβ U x (S.indicator 1)
  rw [lintegral_indicator_one hS] at h
  rw [h]
  refine tsum_congr fun C => ?_
  rw [lintegral_indicator_one hS, Measure.restrict_apply hS]

private theorem measurable_finLift_off {R : Type*} [Zero R] [MeasurableSpace R]
    (U : Finset Site) (x : Site) (F : Finset Site → R) :
    Measurable fun ω => finLift F (clusterOff U ω x) := by
  by_cases hx : x ∈ U
  · have heq : (fun ω : Config => finLift F (clusterOff U ω x)) = fun _ => finLift F ∅ := by
      funext ω
      rw [clusterOff_of_mem hx]
    rw [heq]
    exact measurable_const
  · have heq : (fun ω : Config => finLift F (clusterOff U ω x)) =
        fun ω => finLift F (cluster (closeAt U ω) x) := by
      funext ω
      rw [clusterOff_of_notMem hx]
    rw [heq]
    classical
    let g : Option (Finset Site) → R := fun C => C.elim 0 F
    have heq' (ω : Config) :
        finLift F (cluster (closeAt U ω) x) = g (Auxiliary45.finiteCluster x (closeAt U ω)) := by
      by_cases h : (cluster (closeAt U ω) x).Finite <;> simp [finLift, Auxiliary45.finiteCluster, g, h]
    simp only [heq']
    exact (measurable_of_countable g).comp
      ((Auxiliary45.measurable_finiteCluster x).comp (measurable_closeAt U))

private theorem lintegral_finLift_off {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (u : Site) (hu : u ∉ U)
    (F : Finset Site → ℝ≥0∞) :
    (∫⁻ ω, finLift F (clusterOff U ω u) ∂percolationMeasure L β) =
      ∑' C : ExteriorSet U, percolationMeasure L β (clusterEvent U u C.val) * F C.val := by
  simp only [clusterOff_of_notMem hu]
  exact lintegral_finLift_cluster hβ U ⟨u, hu⟩ F

private theorem integral_finLift_off {L : ℕ} {β : ℝ≥0} (U : Finset Site) (u : Site)
    (G : Finset Site → ℝ≥0∞)
    (hG : (∫⁻ ω, finLift G (clusterOff U ω u) ∂percolationMeasure L β) ≠ ⊤) :
    Integrable (fun ω => (finLift G (clusterOff U ω u)).toReal) (percolationMeasure L β) ∧
      (∫ ω, (finLift G (clusterOff U ω u)).toReal ∂percolationMeasure L β) =
        (∫⁻ ω, finLift G (clusterOff U ω u) ∂percolationMeasure L β).toReal := by
  have hm := measurable_finLift_off U u G
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hG,
    integral_toReal hm.aemeasurable (ae_lt_top hm hG)⟩

private theorem offMoment_one_partition {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (u : Site) (hu : u ∉ U) :
    offMoment L β U 1 u =
      ∑' C : ExteriorSet U, percolationMeasure L β (clusterEvent U u C.val) *
        (C.val.card : ℝ≥0∞) := by
  unfold offMoment
  rw [lintegral_exterior_partition hβ U ⟨u, hu⟩]
  refine tsum_congr fun C => ?_
  rw [setLIntegral_congr_fun (measurable_clusterEvent U u C.val)
    (g := fun _ => (C.val.card : ℝ≥0∞)) (fun ω hω => by
      rw [pt_u hu hω, pow_one, Set.encard_coe_eq_coe_finsetCard]; simp),
    setLIntegral_const, mul_comm]

private theorem measurableSet_ne (U : Finset Site) (u v : Site) :
    MeasurableSet {ω : Config | clusterOff U ω u ≠ clusterOff U ω v} :=
  Auxiliary47.measurable_off_distinct U u v

private theorem T_partition {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (m : ℕ) (hu : u ∉ U) (hc : Cond L β u) (hm : m ≠ 0) :
    (∫⁻ ω in {ω | clusterOff U ω u ≠ clusterOff U ω v},
      ((clusterOff U ω u).encard : ℝ≥0∞) ^ 1 * ((clusterOff U ω v).encard : ℝ≥0∞) ^ m
        ∂percolationMeasure L β) =
      ∑' C : ExteriorSet U, percolationMeasure L β (clusterEvent U u C.val) *
        ((C.val.card : ℝ≥0∞) * offMoment L β (U ∪ C.val) m v) := by
  set S := {ω : Config | clusterOff U ω u ≠ clusterOff U ω v} with hS
  rw [← lintegral_indicator (measurableSet_ne U u v)]
  rw [lintegral_exterior_partition hβ U ⟨u, hu⟩]
  refine tsum_congr fun C => ?_
  have hpt : ∀ ω ∈ clusterEvent U u C.val,
      S.indicator (fun ω => ((clusterOff U ω u).encard : ℝ≥0∞) ^ 1 *
        ((clusterOff U ω v).encard : ℝ≥0∞) ^ m) ω =
      (C.val.card : ℝ≥0∞) * ((clusterOff (U ∪ C.val) ω v).encard : ℝ≥0∞) ^ m := by
    intro ω hω
    have hKu := pt_u hu hω
    by_cases hvC : v ∈ C.val
    · have hKv := pt_in hω C.property hvC
      have hnS : ω ∉ S := by simp [S, hKu, hKv]
      rw [Set.indicator_of_notMem hnS, pt_in_W ω hvC]
      simp [hm]
    · by_cases hvU : v ∈ U
      · have hvW : v ∈ U ∪ C.val := Finset.mem_union_left _ hvU
        have h1 := clusterOff_of_mem hvU ω
        have h2 := clusterOff_of_mem hvW ω
        simp [Set.indicator_apply, h1, h2, hm]
      · have hvK : v ∈ clusterOff U ω v := by
          rw [clusterOff_of_notMem hvU]
          exact mem_cluster_self _ v
        have hmem : ω ∈ S := by
          intro h
          rw [hKu] at h
          exact hvC (show v ∈ (C.val : Set Site) from h ▸ hvK)
        rw [Set.indicator_of_mem hmem, hKu, pt_out hω hvC, pow_one,
          Set.encard_coe_eq_coe_finsetCard]
        simp
  rw [setLIntegral_congr_fun (measurable_clusterEvent U u C.val) hpt,
    lintegral_const_mul' _ _ (by simp),
    moment_cond L β U u v C.val C.property hc m, mul_left_comm]

private theorem order_identity {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (m : ℕ) (hu : u ∉ U) (hc : Cond L β u) (hm : m ≠ 0) :
    (∫⁻ ω, finLift (fun C : Finset Site => (C.card : ℝ≥0∞) *
        (offMoment L β U m v - offMoment L β (U ∪ C) m v)) (clusterOff U ω u)
        ∂percolationMeasure L β) +
      (∫⁻ ω in {ω | clusterOff U ω u ≠ clusterOff U ω v},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ 1 * ((clusterOff U ω v).encard : ℝ≥0∞) ^ m
          ∂percolationMeasure L β) =
      offMoment L β U 1 u * offMoment L β U m v := by
  rw [lintegral_finLift_off hβ U u hu, T_partition hβ U u v m hu hc hm,
    offMoment_one_partition hβ U u hu, ← tsum_add, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun C => ?_
  rw [← mul_add, ← mul_add, tsub_add_cancel_of_le (offMoment_union_le L β U C.val m v), mul_assoc]

private theorem order_core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (m : ℕ) (hu : u ∉ U) (hc : Cond L β u) (hm : m ≠ 0) :
    (∫⁻ ω, finLift (fun C : Finset Site => (C.card : ℝ≥0∞) *
        (offMoment L β U m v - offMoment L β (U ∪ C) m v)) (clusterOff U ω u)
        ∂percolationMeasure L β) ≠ ⊤ ∧
    offDeficit L β U 1 m u v =
      (∫⁻ ω, finLift (fun C : Finset Site => (C.card : ℝ≥0∞) *
        (offMoment L β U m v - offMoment L β (U ∪ C) m v)) (clusterOff U ω u)
        ∂percolationMeasure L β).toReal := by
  have h := order_identity hβ U u v m hu hc hm
  have hMB : offMoment L β U 1 u * offMoment L β U m v ≠ ⊤ :=
    ENNReal.mul_ne_top (Auxiliary47.offMoment_lt_top hβ U 1 u).ne (Auxiliary47.offMoment_lt_top hβ U m v).ne
  have hI := ne_top_of_le_ne_top hMB (h ▸ le_self_add)
  have hT := ne_top_of_le_ne_top hMB (h ▸ le_add_self)
  refine ⟨hI, ?_⟩
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hI hT, ENNReal.toReal_mul] at h2
  unfold offDeficit
  linarith

private theorem order_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (m : ℕ+) :
    (fun ω => finLift (fun C : Finset Site => (C.card : ℝ) * momentDeletionIncrement L β U C m v)
        (clusterOff U ω u)) =
      fun ω => (finLift (fun C : Finset Site => (C.card : ℝ≥0∞) *
        (offMoment L β U m v - offMoment L β (U ∪ C) m v)) (clusterOff U ω u)).toReal := by
  funext ω
  simp only [finLift]
  split_ifs with h
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, momentDeletionIncrement,
      ENNReal.toReal_sub_of_le (offMoment_union_le L β U _ m v)
        (Auxiliary47.offMoment_lt_top hβ U m v).ne]
  · simp

private theorem tau_tsum (L : ℕ) (β : ℝ≥0) (W : Finset Site) (v : Site) :
    ∑' y, twoPointOff L β W v y = offMoment L β W 1 v := by
  have hm : ∀ y, MeasurableSet {ω : Config | y ∈ clusterOff W ω v} := fun y =>
    (Auxiliary47.measurable_clusterOff' W v) (measurableSet_mem y)
  have h1 : ∀ y, twoPointOff L β W v y =
      ∫⁻ ω, {ω : Config | y ∈ clusterOff W ω v}.indicator 1 ω ∂percolationMeasure L β :=
    fun y => (lintegral_indicator_one (hm y)).symm
  simp only [h1]
  rw [← lintegral_tsum fun y => (measurable_one.indicator (hm y)).aemeasurable]
  unfold offMoment
  refine lintegral_congr fun ω => ?_
  have h2 : ∀ y, {ω : Config | y ∈ clusterOff W ω v}.indicator (1 : Config → ℝ≥0∞) ω =
      (clusterOff W ω v).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    simp [Set.indicator_apply]
  simp only [h2]
  rw [← tsum_subtype (clusterOff W ω v) (fun _ => (1 : ℝ≥0∞)), ENNReal.tsum_set_one, pow_one]

private theorem tau_summable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (W : Finset Site) (v : Site) : Summable fun y => (twoPointOff L β W v y).toReal := by
  apply ENNReal.summable_toReal
  rw [tau_tsum]
  exact (Auxiliary47.offMoment_lt_top hβ W 1 v).ne

private noncomputable def Genn (L : ℕ) (β : ℝ≥0) (U : Finset Site) (v z y : Site)
    (C : Finset Site) : ℝ≥0∞ :=
  if z ∈ C then twoPointOff L β U v y - twoPointOff L β (U ∪ C) v y else 0

private theorem twoPointOff_ne_top (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x y : Site) :
    twoPointOff L β U x y ≠ ⊤ := measure_ne_top _ _

private theorem Genn_ne_top (L : ℕ) (β : ℝ≥0) (U : Finset Site) (v z y : Site)
    (C : Finset Site) : Genn L β U v z y C ≠ ⊤ := by
  unfold Genn
  split_ifs
  · exact ne_top_of_le_ne_top (twoPointOff_ne_top L β U v y) tsub_le_self
  · simp

private theorem genn_identity {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (hu : u ∉ U) (hc : Cond L β u) (z y : Site) :
    (∫⁻ ω, finLift (Genn L β U v z y) (clusterOff U ω u) ∂percolationMeasure L β) +
      percolationMeasure L β {ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v ∧
        v ∉ clusterOff U ω u} =
      twoPointOff L β U u z * twoPointOff L β U v y := by
  have hE : percolationMeasure L β {ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v ∧
        v ∉ clusterOff U ω u} =
      ∑' C : ExteriorSet U, percolationMeasure L β (clusterEvent U u C.val) *
        (if z ∈ C.val then twoPointOff L β (U ∪ C.val) v y else 0) := by
    rw [measure_partition hβ U ⟨u, hu⟩ _ (Auxiliary47.measurable_off_pair U u v z y)]
    refine tsum_congr fun C => ?_
    by_cases hz : z ∈ C.val
    · rw [ite_eq_left hz, ← tau_cond L β U u v y C.val C.property hc, Set.inter_comm]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hω, _, hy, hvK⟩
        have hvC : v ∉ C.val := by
          rw [pt_u hu hω] at hvK
          exact fun h => hvK (Finset.mem_coe.mpr h)
        exact ⟨hω, by rw [← pt_out hω hvC]; exact hy⟩
      · rintro ⟨hω, hy⟩
        have hvC : v ∉ C.val := fun h => by rw [pt_in_W ω h] at hy; exact hy
        refine ⟨hω, ?_, by rw [pt_out hω hvC]; exact hy, ?_⟩
        · rw [pt_u hu hω]; exact Finset.mem_coe.mpr hz
        · rw [pt_u hu hω]; exact fun h => hvC (Finset.mem_coe.mp h)
    · rw [ite_eq_right hz, mul_zero]
      have : ({ω | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v ∧ v ∉ clusterOff U ω u} ∩
          clusterEvent U u C.val) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨⟨hzK, _⟩, hω'⟩ := hω
        rw [pt_u hu hω'] at hzK
        exact hz (Finset.mem_coe.mp hzK)
      rw [this, measure_empty]
  have hA : twoPointOff L β U u z =
      ∑' C : ExteriorSet U, (if z ∈ C.val then percolationMeasure L β (clusterEvent U u C.val)
        else 0) := by
    have hm : MeasurableSet {ω : Config | z ∈ clusterOff U ω u} :=
      (Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem z)
    change percolationMeasure L β {ω : Config | z ∈ clusterOff U ω u} = _
    rw [measure_partition hβ U ⟨u, hu⟩ _ hm]
    refine tsum_congr fun C => ?_
    by_cases hz : z ∈ C.val
    · rw [ite_eq_left hz]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.2
      · intro hω
        exact ⟨by rw [pt_u hu hω]; exact Finset.mem_coe.mpr hz, hω⟩
    · rw [ite_eq_right hz]
      refine measure_mono_null (t := ∅) ?_ measure_empty
      intro ω hω
      have h1 : z ∈ clusterOff U ω u := hω.1
      have h2 : ω ∈ clusterEvent U u C.val := hω.2
      rw [pt_u hu h2] at h1
      exact hz (Finset.mem_coe.mp h1)
  rw [lintegral_finLift_off hβ U u hu, hE, hA, ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun C => ?_
  by_cases hz : z ∈ C.val
  · simp only [Genn, ite_eq_left hz]
    rw [← mul_add, tsub_add_cancel_of_le (twoPointOff_union_le L β U C.val v y)]
  · simp [Genn, hz]

private theorem vertex_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (hu : u ∉ U) (hc : Cond L β u) (z y : Site) :
    vertexDeficit L β U u z v y =
      (∫⁻ ω, finLift (Genn L β U v z y) (clusterOff U ω u) ∂percolationMeasure L β).toReal := by
  have h := genn_identity hβ U u v hu hc z y
  have hI : (∫⁻ ω, finLift (Genn L β U v z y) (clusterOff U ω u)
      ∂percolationMeasure L β) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (twoPointOff_ne_top L β U _ _)
      (twoPointOff_ne_top L β U _ _)) (h ▸ le_self_add)
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hI (measure_ne_top _ _)] at h2
  unfold vertexDeficit
  linarith

private theorem Genn_tsum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (v : Site) (C : Finset Site) :
    ∑' p : Site × Site, Genn L β U v p.1 p.2 C =
      (C.card : ℝ≥0∞) * (offMoment L β U 1 v - offMoment L β (U ∪ C) 1 v) := by
  have hW : ∑' y, twoPointOff L β (U ∪ C) v y ≠ ⊤ := by
    rw [tau_tsum]
    exact (Auxiliary47.offMoment_lt_top hβ _ 1 v).ne
  have hy : ∑' y, (twoPointOff L β U v y - twoPointOff L β (U ∪ C) v y) =
      offMoment L β U 1 v - offMoment L β (U ∪ C) 1 v := by
    rw [← tau_tsum, ← tau_tsum]
    apply ENNReal.eq_sub_of_add_eq hW
    rw [← tsum_add]
    exact tsum_congr fun y => tsub_add_cancel_of_le (twoPointOff_union_le L β U C v y)
  have hz : ∀ z, ∑' y, Genn L β U v z y C =
      if z ∈ C then offMoment L β U 1 v - offMoment L β (U ∪ C) 1 v else 0 := by
    intro z
    by_cases hzC : z ∈ C
    · simp only [Genn, ite_eq_left hzC]
      exact hy
    · simp [Genn, hzC]
  rw [tsum_prod']
  simp only [hz]
  rw [tsum_eq_sum (s := C) (fun z hz' => by simp [hz'])]
  simp

private theorem genn_tsum_ne_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (hu : u ∉ U) (hc : Cond L β u) :
    ∑' p : Site × Site, ∫⁻ ω, finLift (Genn L β U v p.1 p.2) (clusterOff U ω u)
      ∂percolationMeasure L β ≠ ⊤ := by
  rw [← lintegral_tsum fun p : Site × Site =>
    (measurable_finLift_off U u (Genn L β U v p.1 p.2)).aemeasurable]
  have hpt : ∀ ω : Config, ∑' p : Site × Site, finLift (Genn L β U v p.1 p.2) (clusterOff U ω u) =
      finLift (fun C : Finset Site => (C.card : ℝ≥0∞) *
        (offMoment L β U 1 v - offMoment L β (U ∪ C) 1 v)) (clusterOff U ω u) := by
    intro ω
    simp only [finLift]
    split_ifs with h
    · exact Genn_tsum hβ U v _
    · simp
  simp only [hpt]
  exact (order_core hβ U u v 1 hu hc one_ne_zero).1

private theorem norm_phase (k : EuclideanSpace ℝ (Fin 6)) (y : Site) :
    ‖F16.latticePhase k y‖ = 1 := by
  rw [F16.latticePhase, Complex.norm_exp_I_mul_ofReal]

private theorem phase_sub (k : EuclideanSpace ℝ (Fin 6)) (y z : Site) :
    F16.latticePhase k (y - z) = F16.latticePhase (-k) z * F16.latticePhase k y := by
  unfold F16.latticePhase
  rw [← Complex.exp_add]
  have h : latticeEuclid (y - z) = latticeEuclid y - latticeEuclid z := by
    ext i
    simp [latticeEuclid]
  rw [h, inner_sub_right, inner_neg_left]
  congr 1
  push_cast
  ring

private noncomputable def Fph (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u v : Site)
    (k : EuclideanSpace ℝ (Fin 6)) (p : Site × Site) (ω : Config) : ℂ :=
  F16.latticePhase k (p.2 - p.1) *
    ((finLift (Genn L β U v p.1 p.2) (clusterOff U ω u)).toReal : ℂ)

private theorem Fph_tsum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (k : EuclideanSpace ℝ (Fin 6)) (ω : Config) :
    ∑' p, Fph L β U u v k p ω =
      finLift (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k)
        (clusterOff U ω u) := by
  by_cases h : (clusterOff U ω u).Finite
  · set C0 := h.toFinset with hC0
    simp only [Fph, finLift, dite_eq_left h]
    let a : Site → ℂ := fun z => if z ∈ C0 then F16.latticePhase (-k) z else 0
    let b : Site → ℂ := fun y => F16.latticePhase k y *
      (((twoPointOff L β U v y).toReal - (twoPointOff L β (U ∪ C0) v y).toReal : ℝ) : ℂ)
    have hterm : ∀ p : Site × Site, F16.latticePhase k (p.2 - p.1) *
        ((Genn L β U v p.1 p.2 C0).toReal : ℂ) = a p.1 * b p.2 := by
      intro p
      by_cases hz : p.1 ∈ C0
      · simp only [a, b, Genn, ite_eq_left hz, phase_sub]
        rw [ENNReal.toReal_sub_of_le (twoPointOff_union_le L β U C0 v p.2)
          (twoPointOff_ne_top L β U v p.2)]
        ring
      · simp [a, Genn, hz]
    have hna : Summable fun z => ‖a z‖ :=
      summable_of_ne_finset_zero (s := C0) fun z hz => by simp [a, hz]
    have hnb : Summable fun y => ‖b y‖ := by
      refine Summable.of_norm_bounded
        ((tau_summable hβ U v).add (tau_summable hβ (U ∪ C0) v)) fun y => ?_
      simp only [b, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := ENNReal.toReal_nonneg (a := twoPointOff L β U v y)
      have h2 := ENNReal.toReal_nonneg (a := twoPointOff L β (U ∪ C0) v y)
      simp only [abs_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [tsum_congr hterm, ← tsum_mul_tsum_of_summable_norm hna hnb]
    congr 1
    rw [tsum_eq_sum (s := C0) fun z hz => by simp [a, hz]]
    simp only [a, fourierVolume]
    simp
    rfl
  · simp [Fph, finLift, h]

private theorem enorm_Fph {L : ℕ} {β : ℝ≥0} (U : Finset Site) (u v : Site)
    (k : EuclideanSpace ℝ (Fin 6)) (p : Site × Site) (ω : Config) :
    ‖Fph L β U u v k p ω‖ₑ = finLift (Genn L β U v p.1 p.2) (clusterOff U ω u) := by
  have hx : finLift (Genn L β U v p.1 p.2) (clusterOff U ω u) ≠ ⊤ := by
    simp only [finLift]
    split_ifs
    · exact Genn_ne_top L β U v _ _ _
    · simp
  rw [← ofReal_norm, Fph, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]

private theorem phase_core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) (k : EuclideanSpace ℝ (Fin 6)) (hu : u ∉ U)
    (hc : Cond L β u) :
    Summable (fun p : Site × Site =>
      F16.latticePhase k (p.2 - p.1) * (vertexDeficit L β U u p.1 v p.2 : ℂ)) ∧
    Integrable (fun ω => finLift
      (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k)
      (clusterOff U ω u)) (percolationMeasure L β) ∧
    ∑' p : Site × Site, F16.latticePhase k (p.2 - p.1) * (vertexDeficit L β U u p.1 v p.2 : ℂ) =
      ∫ ω, finLift (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k)
        (clusterOff U ω u) ∂percolationMeasure L β := by
  have hfin := genn_tsum_ne_top hβ U u v hu hc
  have hI : ∀ p : Site × Site, (∫⁻ ω, finLift (Genn L β U v p.1 p.2) (clusterOff U ω u)
      ∂percolationMeasure L β) ≠ ⊤ := fun p => ne_top_of_tsum_ne_top hfin p
  have hFint : ∀ p, Integrable (Fph L β U u v k p) (percolationMeasure L β) := fun p => by
    unfold Fph
    exact ((integral_finLift_off U u _ (hI p)).1.ofReal).const_mul _
  have hint : ∀ p : Site × Site, ∫ ω, Fph L β U u v k p ω ∂percolationMeasure L β =
      F16.latticePhase k (p.2 - p.1) * (vertexDeficit L β U u p.1 v p.2 : ℂ) := by
    intro p
    unfold Fph
    rw [integral_const_mul, integral_complex_ofReal, (integral_finLift_off U u _ (hI p)).2,
      vertex_eq hβ U u v hu hc]
  have hf' : ∑' p, ∫⁻ ω, ‖Fph L β U u v k p ω‖ₑ ∂percolationMeasure L β ≠ ⊤ := by
    simp only [enorm_Fph]
    exact hfin
  have hEq := integral_tsum (fun p => (hFint p).1) hf'
  have hsum : (fun ω => ∑' p, Fph L β U u v k p ω) = fun ω => finLift
      (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k)
      (clusterOff U ω u) := funext (Fph_tsum hβ U u v k)
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun p => ?_
    rw [vertex_eq hβ U u v hu hc, norm_mul, norm_phase, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  · refine ⟨(measurable_finLift_off U u _).aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ ω, ‖finLift
        (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k)
        (clusterOff U ω u)‖ₑ ∂percolationMeasure L β ≤
        ∫⁻ ω, ∑' p, ‖Fph L β U u v k p ω‖ₑ ∂percolationMeasure L β :=
      lintegral_mono fun ω => by
        rw [← Fph_tsum hβ U u v k ω]
        exact eNorm_tsum_le_tsum_eNorm
    refine lt_of_le_of_lt h1 ?_
    rw [lintegral_tsum fun p => (hFint p).aestronglyMeasurable.eNorm]
    exact lt_top_iff_ne_top.mpr hf'
  · calc _ = ∑' p : Site × Site, ∫ ω, Fph L β U u v k p ω ∂percolationMeasure L β :=
          tsum_congr fun p => (hint p).symm
      _ = ∫ ω, ∑' p, Fph L β U u v k p ω ∂percolationMeasure L β := hEq.symm
      _ = _ := by rw [hsum]

/-- The exposed cluster uses the original exterior domain, with the empty cluster at a deleted root.
The two Fourier labels are summed absolutely. -/
theorem exterior_deficit_by_root_exposure_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (m : ℕ+)
    (k : EuclideanSpace ℝ (Fin 6)) :
    let μ := percolationMeasure L β
    let orderTest := fun ω => finLift
      (fun C => (C.card : ℝ) * momentDeletionIncrement L β U C m v) (clusterOff U ω u)
    let phaseTest := fun ω => finLift
      (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k) (clusterOff U ω u)
    let series := fun (z y : Fin 6 → ℤ) =>
      F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
    offMoment L β U m v < ⊤ ∧ Integrable orderTest μ ∧ Integrable phaseTest μ ∧
    Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => series p.1 p.2) ∧
    offDeficit L β U 1 m u v = (∫ ω, orderTest ω ∂μ) ∧
    (∑' z, ∑' y, series z y) = ∫ ω, phaseTest ω ∂μ := by
  have hc : Cond L β u := fun C E hE => h_cluster_conditioning_indep L β C u E hE
  dsimp only
  refine ⟨Auxiliary47.offMoment_lt_top hβ U m v, ?_⟩
  by_cases hu : u ∈ U
  · have hK : ∀ ω : Config, clusterOff U ω u = ∅ := clusterOff_of_mem hu
    have h0 : ∀ {R : Type} [Zero R] (F : Finset Site → R), finLift F (∅ : Set Site) = F ∅ := by
      intro R _ F
      simpa using finLift_coe F ∅
    have hord : (fun ω => finLift
        (fun C : Finset Site => (C.card : ℝ) * momentDeletionIncrement L β U C m v)
        (clusterOff U ω u)) = fun _ => 0 := by
      funext ω
      simp [hK, h0]
    have hph : (fun ω => finLift
        (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k)
        (clusterOff U ω u)) = fun _ => 0 := by
      funext ω
      simp [hK, h0, fourierVolume]
    have hser : ∀ z y : Site, vertexDeficit L β U u z v y = 0 := by
      intro z y
      simp [vertexDeficit, twoPointOff, hK]
    rw [hord, hph]
    simp only [hser, Complex.ofReal_zero, mul_zero, tsum_zero, integral_zero]
    refine ⟨integrable_zero _ _ _, integrable_zero _ _ _, summable_zero, ?_, trivial⟩
    simp [offDeficit, hK, offMoment_of_mem L β hu one_ne_zero]
  · have hord := order_eq hβ U u v m
    have hcore := order_core hβ U u v (m : ℕ) hu hc m.ne_zero
    have hint := integral_finLift_off (L := L) (β := β) U u _ hcore.1
    obtain ⟨hS, hIph, hEq⟩ := phase_core hβ U u v k hu hc
    rw [hord]
    exact ⟨hint.1, hIph, hS, hcore.2.trans hint.2.symm, (hS.tsum_prod).symm.trans hEq⟩

end Z6

end
