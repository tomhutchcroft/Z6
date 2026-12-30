module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.External.BK
import PercLib.Percolation.Bond.TreeGraph.Moments
/-! The lemmas below reduce the signs of the contracted and averaged deficits to the two-root exterior
deficit. -/
public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary47
theorem connection_witness {U : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    {x y : Fin 6 → ℤ} (h : y ∈ cluster (closeAt U ω) x) :
    ∃ F : Finset Bond,
      (∀ e ∈ F, ω e = true) ∧
      (∀ η : Bond → Bool, (∀ e ∈ F, η e = true) → y ∈ cluster (closeAt U η) x) ∧
      (∀ e ∈ F, ∀ v ∈ e.1, v ∈ cluster (closeAt U ω) x) := by
  induction h with
  | refl =>
    refine ⟨∅, ?_, ?_, ?_⟩
    · simp
    · intro η _
      exact Relation.ReflTransGen.refl
    · simp
  | @tail a b _ hab ih =>
    obtain ⟨F, hFω, hFforce, hFcluster⟩ := ih
    obtain ⟨hne, hbond⟩ := hab
    let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    have htouch : ¬ ∃ v ∈ U, v ∈ s(a, b) := by
      intro ht
      have hb : (∀ v ∈ U, v ≠ a ∧ v ≠ b) := by
        have h := hbond
        simp [closeAt] at h
        exact h.1
      obtain ⟨v, hvU, hvab⟩ := ht
      rcases Sym2.mem_iff.1 hvab with rfl | rfl
      · exact (hb v hvU).1 rfl
      · exact (hb v hvU).2 rfl
    have htouch_e : ¬ ∃ v ∈ U, v ∈ e.1 := by
      simpa only [e] using htouch
    have heω : ω e = true := by
      simpa only [closeAt, htouch, ite_false] using hbond
    refine ⟨insert e F, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact heω
      · exact hFω d hd
    · intro η hη
      have heη : (closeAt U η) e = true := by
        simpa only [closeAt, htouch_e, ite_false] using hη e (Finset.mem_insert_self _ _)
      exact (hFforce η (fun d hd => hη d (Finset.mem_insert_of_mem hd))).tail
        ⟨hne, heη⟩
    · intro d hd v hv
      rcases Finset.mem_insert.1 hd with rfl | hd
      · change v ∈ s(a, b) at hv
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact (hFforce ω hFω)
        · exact (hFforce ω hFω).tail ⟨hne, hbond⟩
      · exact hFcluster d hd v hv
theorem off_connection_upper (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    IsUpperSet {ω : Bond → Bool | y ∈ clusterOff U ω x} := by
  intro ω η hωη hω
  rcases hω with ⟨hx, hconn⟩
  exact ⟨hx, cluster_mono (monotone_closeAt U hωη) x hconn⟩
theorem distinct_off_connections_subset (U : Finset (Fin 6 → ℤ))
    (x x' y y' : Fin 6 → ℤ) :
    {ω : Bond → Bool | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧
      y ∉ clusterOff U ω x} ⊆
      DisjointOccurrence {η : Bond → Bool | x' ∈ clusterOff U η x}
        {η : Bond → Bool | y' ∈ clusterOff U η y} := by
  intro ω hω
  obtain ⟨⟨hxU, hxx'⟩, ⟨hyU, hyy'⟩, hxy⟩ := hω
  obtain ⟨F, hFω, hFforce, hFcluster⟩ := connection_witness hxx'
  obtain ⟨H, hHω, hHforce, hHcluster⟩ := connection_witness hyy'
  refine ⟨F, H, ?_, hFω, hHω, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e heF heH
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      let d : Bond := ⟨s(a, b), he⟩
      have hax : a ∈ cluster (closeAt U ω) x :=
        hFcluster d heF a (Sym2.mem_mk_left a b)
      have hay : a ∈ cluster (closeAt U ω) y :=
        hHcluster d heH a (Sym2.mem_mk_left a b)
      have hcl : cluster (closeAt U ω) x = cluster (closeAt U ω) y :=
        (cluster_eq_of_mem hax).symm.trans (cluster_eq_of_mem hay)
      have hyx : y ∈ cluster (closeAt U ω) x := by
        rw [hcl]
        exact mem_cluster_self _ _
      exact hxy ⟨hxU, hyx⟩
  · intro η hη
    exact ⟨hxU, hFforce η hη⟩
  · intro η hη
    exact ⟨hyU, hHforce η hη⟩
theorem marked_pair_le_product (L : ℕ) (β : ℝ≥0)
    (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ) :
    percolationMeasure L β
        {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x} ≤
      twoPointOff L β U x x' * twoPointOff L β U y y' := by
  unfold twoPointOff
  exact (measure_mono (distinct_off_connections_subset U x x' y y')).trans
    (percolationMeasure_bk L β (off_connection_upper U x x')
      (off_connection_upper U y y'))
theorem vertexDeficit_nonneg (L : ℕ) (β : ℝ≥0)
    (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ) :
    0 ≤ vertexDeficit L β U x x' y y' := by
  unfold vertexDeficit
  rw [sub_nonneg, ENNReal.toReal_mul]
  have hBK := marked_pair_le_product L β U x x' y y'
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hBK
  rw [ENNReal.toReal_mul] at hr
  simpa only [twoPointOff] using hr
theorem clusterOff_subset_cluster (U : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) (x : Fin 6 → ℤ) :
    clusterOff U ω x ⊆ cluster ω x := by
  intro y hy
  exact cluster_mono (by
    classical
    intro e
    simp only [closeAt]
    split_ifs <;> simp) x hy.2
theorem fullMoment_at_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (x : Fin 6 → ℤ) :
    ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β < ⊤ := by
  have h := lintegral_cluster_add L β 0 x (fun K => ((K.encard : ℝ≥0∞) ^ k))
  simp only [zero_add, (add_left_injective x).encard_image] at h
  rw [h]
  exact lintegral_encard_pow_lt_top hβ k
theorem offMoment_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (k : ℕ) (x : Fin 6 → ℤ) :
    offMoment L β U k x < ⊤ := by
  unfold offMoment
  apply lt_of_le_of_lt (lintegral_mono fun ω => ?_) (fullMoment_at_lt_top hβ k x)
  gcongr
  exact clusterOff_subset_cluster U ω x
theorem measurable_clusterOff' (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => clusterOff U ω x := by
  by_cases hx : x ∈ U
  · have heq : (fun ω : Bond → Bool => clusterOff U ω x) = fun _ => ∅ := by
      funext ω
      exact clusterOff_of_mem hx ω
    rw [heq]
    exact measurable_const
  · have heq : (fun ω : Bond → Bool => clusterOff U ω x) =
        fun ω => cluster (closeAt U ω) x := by
      funext ω
      exact clusterOff_of_notMem hx ω
    rw [heq]
    exact measurable_clusterOff U x
theorem offMoment_one_eq_tsum_twoPointOff {L : ℕ} {β : ℝ≥0}
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    offMoment L β U 1 x = ∑' y, twoPointOff L β U x y := by
  unfold offMoment twoPointOff
  simp only [pow_one]
  conv_lhs => arg 2; ext ω; rw [PercLib.Probability.encard_eq_tsum_indicator]
  have hm (y : Fin 6 → ℤ) : AEMeasurable
      (fun ω : Bond → Bool => (clusterOff U ω x).indicator (fun _ => (1 : ℝ≥0∞)) y)
      (percolationMeasure L β) := by
    have hE : MeasurableSet {ω : Bond → Bool | y ∈ clusterOff U ω x} :=
      (measurable_clusterOff' U x) (measurableSet_mem y)
    have heq : (fun ω : Bond → Bool =>
        (clusterOff U ω x).indicator (fun _ => (1 : ℝ≥0∞)) y) =
        {ω : Bond → Bool | y ∈ clusterOff U ω x}.indicator (fun _ => 1) := by
      funext ω
      by_cases hy : y ∈ clusterOff U ω x <;> simp [hy]
    rw [heq]
    exact (measurable_const.indicator hE).aemeasurable
  rw [lintegral_tsum hm]
  apply tsum_congr
  intro y
  change ∫⁻ ω, {ω : Bond → Bool | y ∈ clusterOff U ω x}.indicator
    (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L β = _
  have hE : MeasurableSet {ω : Bond → Bool | y ∈ clusterOff U ω x} :=
    (measurable_clusterOff' U x) (measurableSet_mem y)
  simpa using (lintegral_indicator_const hE (1 : ℝ≥0∞))
theorem clusterOff_ne_iff_not_mem_of_marks (U : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) (x y u v : Fin 6 → ℤ)
    (hu : u ∈ clusterOff U ω x) (hv : v ∈ clusterOff U ω y) :
    clusterOff U ω x ≠ clusterOff U ω y ↔ y ∉ clusterOff U ω x := by
  obtain ⟨hxU, -⟩ := hu
  obtain ⟨hyU, -⟩ := hv
  constructor
  · intro hne hyx
    apply hne
    rw [clusterOff_of_notMem hxU, clusterOff_of_notMem hyU]
    exact (cluster_eq_of_mem (by simpa only [clusterOff_of_notMem hxU] using hyx)).symm
  · intro hnot heq
    apply hnot
    rw [heq]
    exact ⟨hyU, mem_cluster_self _ y⟩
theorem marked_pair_pointwise (U : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) (x y : Fin 6 → ℤ) :
    ({η : Bond → Bool | clusterOff U η x ≠ clusterOff U η y}.indicator
      (fun η => ((clusterOff U η x).encard : ℝ≥0∞) *
        ((clusterOff U η y).encard : ℝ≥0∞)) ω) =
      ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
        ({η : Bond → Bool | p.1 ∈ clusterOff U η x ∧ p.2 ∈ clusterOff U η y ∧
          y ∉ clusterOff U η x}.indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
  let Kx := clusterOff U ω x
  let Ky := clusterOff U ω y
  have hevent (u v : Fin 6 → ℤ) :
      (u ∈ Kx ∧ v ∈ Ky ∧ Kx ≠ Ky) ↔
        (u ∈ Kx ∧ v ∈ Ky ∧ y ∉ Kx) := by
    constructor
    · rintro ⟨hu, hv, hne⟩
      exact ⟨hu, hv, (clusterOff_ne_iff_not_mem_of_marks U ω x y u v hu hv).1 hne⟩
    · rintro ⟨hu, hv, hnot⟩
      exact ⟨hu, hv, (clusterOff_ne_iff_not_mem_of_marks U ω x y u v hu hv).2 hnot⟩
  have hsum : (∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
        ({η : Bond → Bool | p.1 ∈ clusterOff U η x ∧ p.2 ∈ clusterOff U η y ∧
          y ∉ clusterOff U η x}.indicator (fun _ => (1 : ℝ≥0∞)) ω)) =
      if Kx ≠ Ky then ((Kx.encard : ℝ≥0∞) * (Ky.encard : ℝ≥0∞)) else 0 := by
    rw [tsum_prod (f := fun u v : Fin 6 → ℤ =>
      ({η : Bond → Bool | u ∈ clusterOff U η x ∧ v ∈ clusterOff U η y ∧
        y ∉ clusterOff U η x}.indicator (fun _ => (1 : ℝ≥0∞)) ω))]
    by_cases hne : Kx ≠ Ky
    · rw [ite_eq_left hne]
      calc
        (∑' u, ∑' v, ({η : Bond → Bool | u ∈ clusterOff U η x ∧
          v ∈ clusterOff U η y ∧ y ∉ clusterOff U η x}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω)) =
          ∑' u, ∑' v, (Kx.indicator (fun _ => (1 : ℝ≥0∞)) u) *
            (Ky.indicator (fun _ => (1 : ℝ≥0∞)) v) := by
              apply tsum_congr
              intro u
              apply tsum_congr
              intro v
              by_cases hu : u ∈ Kx
              · by_cases hv : v ∈ Ky
                · have hnot : y ∉ Kx := ((hevent u v).1 ⟨hu, hv, hne⟩).2.2
                  simp [Kx, Ky, hu, hv, hnot]
                · simp [Kx, Ky, hv]
              · simp [Kx, Ky, hu]
        _ = _ := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          simp only [← PercLib.Probability.encard_eq_tsum_indicator]
    · rw [ite_eq_right hne]
      have hzero (u v : Fin 6 → ℤ) :
          ({η : Bond → Bool | u ∈ clusterOff U η x ∧ v ∈ clusterOff U η y ∧
            y ∉ clusterOff U η x}.indicator (fun _ => (1 : ℝ≥0∞)) ω) = 0 := by
        have hfalse : ¬ (u ∈ Kx ∧ v ∈ Ky ∧ y ∉ Kx) := by
          intro h
          exact hne ((hevent u v).2 h).2.2
        exact Set.indicator_of_notMem (by change ¬ (u ∈ Kx ∧ v ∈ Ky ∧ y ∉ Kx); exact hfalse) _
      simp only [hzero, tsum_zero]
  simpa only [Kx, Ky, Set.indicator_apply, Set.mem_ofPred_eq] using hsum.symm
theorem measurable_off_distinct (U : Finset (Fin 6 → ℤ))
    (x y : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | clusterOff U ω x ≠ clusterOff U ω y} := by
  have hcoord (v : Fin 6 → ℤ) : MeasurableSet
      {ω : Bond → Bool | v ∈ clusterOff U ω x ↔ v ∈ clusterOff U ω y} := by
    have hx : MeasurableSet {ω : Bond → Bool | v ∈ clusterOff U ω x} :=
      (measurable_clusterOff' U x) (measurableSet_mem v)
    have hy : MeasurableSet {ω : Bond → Bool | v ∈ clusterOff U ω y} :=
      (measurable_clusterOff' U y) (measurableSet_mem v)
    convert (hx.inter hy).union (hx.compl.inter hy.compl) using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have heq : {ω : Bond → Bool | clusterOff U ω x = clusterOff U ω y} =
      ⋂ v : Fin 6 → ℤ, {ω | v ∈ clusterOff U ω x ↔ v ∈ clusterOff U ω y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact Set.ext_iff
  have hm : MeasurableSet {ω : Bond → Bool | clusterOff U ω x = clusterOff U ω y} := by
    rw [heq]
    exact MeasurableSet.iInter hcoord
  exact hm.compl
theorem measurable_off_pair (U : Finset (Fin 6 → ℤ))
    (x y u v : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | u ∈ clusterOff U ω x ∧
      v ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x} := by
  have hx : MeasurableSet {ω : Bond → Bool | u ∈ clusterOff U ω x} :=
    (measurable_clusterOff' U x) (measurableSet_mem u)
  have hy : MeasurableSet {ω : Bond → Bool | v ∈ clusterOff U ω y} :=
    (measurable_clusterOff' U y) (measurableSet_mem v)
  have hne : MeasurableSet {ω : Bond → Bool | y ∉ clusterOff U ω x} :=
    ((measurable_clusterOff' U x) (measurableSet_mem y)).compl
  convert (hx.inter hy).inter hne using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto
theorem offJoint_one_eq_tsum_pair (L : ℕ) (β : ℝ≥0)
    (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
      ((clusterOff U ω x).encard : ℝ≥0∞) ^ 1 *
        ((clusterOff U ω y).encard : ℝ≥0∞) ^ 1 ∂percolationMeasure L β) =
      ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
        percolationMeasure L β
          {ω | p.1 ∈ clusterOff U ω x ∧ p.2 ∈ clusterOff U ω y ∧
            y ∉ clusterOff U ω x} := by
  simp only [pow_one]
  rw [← lintegral_indicator (measurable_off_distinct U x y)]
  calc
    ∫⁻ ω, {η : Bond → Bool | clusterOff U η x ≠ clusterOff U η y}.indicator
        (fun η => ((clusterOff U η x).encard : ℝ≥0∞) *
          ((clusterOff U η y).encard : ℝ≥0∞)) ω ∂percolationMeasure L β =
      ∫⁻ ω, ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
        ({η : Bond → Bool | p.1 ∈ clusterOff U η x ∧ p.2 ∈ clusterOff U η y ∧
          y ∉ clusterOff U η x}.indicator (fun _ => (1 : ℝ≥0∞)) ω)
          ∂percolationMeasure L β := by
            apply lintegral_congr
            intro ω
            exact marked_pair_pointwise U ω x y
    _ = _ := by
      rw [lintegral_tsum (f := fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        fun ω : Bond → Bool =>
          ({η : Bond → Bool | p.1 ∈ clusterOff U η x ∧ p.2 ∈ clusterOff U η y ∧
            y ∉ clusterOff U η x}.indicator (fun _ => (1 : ℝ≥0∞)) ω))
        fun p => (measurable_const.indicator
          (measurable_off_pair U x y p.1 p.2)).aemeasurable]
      apply tsum_congr
      intro p
      simpa using (lintegral_indicator_const (measurable_off_pair U x y p.1 p.2)
        (1 : ℝ≥0∞))
theorem tsum_pair_mul {ι κ : Type*} (α : ι → ℝ≥0∞) (β' : κ → ℝ≥0∞) :
    ∑' p : ι × κ, α p.1 * β' p.2 = (∑' u, α u) * (∑' v, β' v) := by
  rw [tsum_prod (f := fun u v => α u * β' v)]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
theorem pairEvent_sum_ne_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
      percolationMeasure L β
        {ω | p.1 ∈ clusterOff U ω x ∧ p.2 ∈ clusterOff U ω y ∧
          y ∉ clusterOff U ω x} ≠ ⊤ := by
  have hfin : offMoment L β U 1 x * offMoment L β U 1 y ≠ ⊤ :=
    ENNReal.mul_ne_top (offMoment_lt_top hβ U 1 x).ne (offMoment_lt_top hβ U 1 y).ne
  apply ne_top_of_le_ne_top hfin
  calc
    (∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
      percolationMeasure L β
        {ω | p.1 ∈ clusterOff U ω x ∧ p.2 ∈ clusterOff U ω y ∧
          y ∉ clusterOff U ω x}) ≤
      ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
        twoPointOff L β U x p.1 * twoPointOff L β U y p.2 := by
          apply tsum_le_tsum
          intro p
          exact marked_pair_le_product L β U x p.1 y p.2
    _ = offMoment L β U 1 x * offMoment L β U 1 y := by
      rw [tsum_pair_mul, offMoment_one_eq_tsum_twoPointOff,
        offMoment_one_eq_tsum_twoPointOff]
theorem tsum_pair_real_deficit {ι κ : Type*} (α : ι → ℝ≥0∞)
    (β' : κ → ℝ≥0∞) (γ : ι × κ → ℝ≥0∞)
    (hα : ∑' u, α u ≠ ⊤) (hβ : ∑' v, β' v ≠ ⊤)
    (hγ : ∑' p : ι × κ, γ p ≠ ⊤) :
    (∑' p : ι × κ, ((α p.1).toReal * (β' p.2).toReal - (γ p).toReal)) =
      (∑' u, α u).toReal * (∑' v, β' v).toReal - (∑' p, γ p).toReal := by
  have hp : ∑' p : ι × κ, α p.1 * β' p.2 ≠ ⊤ := by
    rw [tsum_pair_mul]
    exact ENNReal.mul_ne_top hα hβ
  have hpoint (p : ι × κ) : α p.1 * β' p.2 ≠ ⊤ :=
    ne_top_of_le_ne_top hp (le_tsum (fun q : ι × κ => α q.1 * β' q.2) p)
  have hγpoint (p : ι × κ) : γ p ≠ ⊤ :=
    ne_top_of_le_ne_top hγ (le_tsum γ p)
  have hsprod : Summable (fun p : ι × κ => (α p.1).toReal * (β' p.2).toReal) := by
    simpa only [ENNReal.toReal_mul] using
      (ENNReal.summable_toReal hp : Summable fun p : ι × κ => (α p.1 * β' p.2).toReal)
  have hsγ : Summable (fun p : ι × κ => (γ p).toReal) := ENNReal.summable_toReal hγ
  rw [Summable.tsum_sub hsprod hsγ]
  have hprod : (∑' p : ι × κ, (α p.1).toReal * (β' p.2).toReal) =
      (∑' u, α u).toReal * (∑' v, β' v).toReal := by
    simp_rw [← ENNReal.toReal_mul]
    rw [← ENNReal.tsum_toReal_eq hpoint, tsum_pair_mul, ENNReal.toReal_mul]
  rw [hprod, ENNReal.tsum_toReal_eq hγpoint]
theorem offDeficit_one_eq_tsum_vertex {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      vertexDeficit L β U x p.1 y p.2) ∧
    offDeficit L β U 1 1 x y =
      ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), vertexDeficit L β U x p.1 y p.2 := by
  let α := fun u => twoPointOff L β U x u
  let δ := fun v => twoPointOff L β U y v
  let γ := fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
    percolationMeasure L β
      {ω | p.1 ∈ clusterOff U ω x ∧ p.2 ∈ clusterOff U ω y ∧
        y ∉ clusterOff U ω x}
  have hα : ∑' u, α u ≠ ⊤ := by
    rw [← offMoment_one_eq_tsum_twoPointOff]
    exact (offMoment_lt_top hβ U 1 x).ne
  have hδ : ∑' v, δ v ≠ ⊤ := by
    rw [← offMoment_one_eq_tsum_twoPointOff]
    exact (offMoment_lt_top hβ U 1 y).ne
  have hγ : ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), γ p ≠ ⊤ :=
    pairEvent_sum_ne_top hβ U x y
  have hprod : ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), α p.1 * δ p.2 ≠ ⊤ := by
    rw [tsum_pair_mul]
    exact ENNReal.mul_ne_top hα hδ
  have hsprod : Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      (α p.1).toReal * (δ p.2).toReal) := by
    simpa only [ENNReal.toReal_mul] using
      (ENNReal.summable_toReal hprod : Summable fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        (α p.1 * δ p.2).toReal)
  have hsum : Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      vertexDeficit L β U x p.1 y p.2) := by
    apply Summable.of_nonneg_of_le
    · intro p
      exact vertexDeficit_nonneg L β U x p.1 y p.2
    · intro p
      change (α p.1 * δ p.2).toReal - (γ p).toReal ≤
        (α p.1).toReal * (δ p.2).toReal
      rw [ENNReal.toReal_mul]
      exact sub_le_self _ ENNReal.toReal_nonneg
    · exact hsprod
  refine ⟨hsum, ?_⟩
  have hreal := tsum_pair_real_deficit α δ γ hα hδ hγ
  have hαsum : (∑' u, α u).toReal = (offMoment L β U 1 x).toReal := by
    rw [offMoment_one_eq_tsum_twoPointOff]
  have hδsum : (∑' v, δ v).toReal = (offMoment L β U 1 y).toReal := by
    rw [offMoment_one_eq_tsum_twoPointOff]
  have hγsum : (∑' p, γ p).toReal =
      (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) ^ 1 *
          ((clusterOff U ω y).encard : ℝ≥0∞) ^ 1 ∂percolationMeasure L β).toReal := by
    rw [offJoint_one_eq_tsum_pair]
  rw [hαsum, hδsum, hγsum] at hreal
  simpa only [offDeficit, vertexDeficit, ENNReal.toReal_mul, α, δ, γ] using hreal.symm
theorem displacement_term_nonneg (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (x y u z : Fin 6 → ℤ) :
    0 ≤ (twoPointOff L β A x u * twoPointOff L β A y (u + z)).toReal -
      (percolationMeasure L β
        {ω | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
          clusterOff A ω x ≠ clusterOff A ω y}).toReal := by
  have hevent :
      {ω : Bond → Bool | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
        clusterOff A ω x ≠ clusterOff A ω y} =
      {ω : Bond → Bool | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
        y ∉ clusterOff A ω x} := by
    ext ω
    constructor
    · rintro ⟨hu, hv, hne⟩
      exact ⟨hu, hv, (clusterOff_ne_iff_not_mem_of_marks A ω x y u (u + z) hu hv).1 hne⟩
    · rintro ⟨hu, hv, hnot⟩
      exact ⟨hu, hv, (clusterOff_ne_iff_not_mem_of_marks A ω x y u (u + z) hu hv).2 hnot⟩
  rw [hevent, sub_nonneg]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (marked_pair_le_product L β A x u y (u + z))
theorem lossQDisp_nonneg (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) :
    0 ≤ lossQDisp L β z := by
  unfold lossQDisp clusterAverageReal
  apply integral_nonneg
  intro ω
  apply div_nonneg
  · unfold finLift
    split_ifs with hA
    · apply tsum_nonneg
      intro x
      apply tsum_nonneg
      intro y
      apply mul_nonneg
      · exact mul_nonneg (attachWeight_nonneg L hA.toFinset x)
          (attachWeight_nonneg L hA.toFinset y)
      · apply tsum_nonneg
        intro u
        exact displacement_term_nonneg L β hA.toFinset x y u z
    · exact le_refl 0
  · exact ENNReal.toReal_nonneg
theorem connections_witness {U : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    {x : Fin 6 → ℤ} (S : Finset (Fin 6 → ℤ))
    (hS : ∀ u ∈ S, u ∈ cluster (closeAt U ω) x) :
    ∃ F : Finset Bond,
      (∀ e ∈ F, ω e = true) ∧
      (∀ η : Bond → Bool, (∀ e ∈ F, η e = true) →
        ∀ u ∈ S, u ∈ cluster (closeAt U η) x) ∧
      (∀ e ∈ F, ∀ v ∈ e.1, v ∈ cluster (closeAt U ω) x) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨∅, ?_, ?_, ?_⟩ <;> simp
  | @insert u S hu ih =>
    obtain ⟨F, hFω, hFforce, hFcluster⟩ :=
      connection_witness (hS u (Finset.mem_insert_self _ _))
    obtain ⟨H, hHω, hHforce, hHcluster⟩ := ih
      (fun v hv => hS v (Finset.mem_insert_of_mem hv))
    refine ⟨F ∪ H, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact hFω e he
      · exact hHω e he
    · intro η hη v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hFforce η (fun e he => hη e (Finset.mem_union_left H he))
      · exact hHforce η (fun e he => hη e (Finset.mem_union_right F he)) v hv
    · intro e he v hv
      rcases Finset.mem_union.1 he with he | he
      · exact hFcluster e he v hv
      · exact hHcluster e he v hv
theorem tuple_off_upper (U : Finset (Fin 6 → ℤ))
    {k : ℕ} (x : Fin 6 → ℤ) (a : Fin k → Fin 6 → ℤ) :
    IsUpperSet {ω : Bond → Bool | ∀ i, a i ∈ clusterOff U ω x} := by
  intro ω η hωη hω i
  obtain ⟨hxU, hi⟩ := hω i
  exact ⟨hxU, cluster_mono (monotone_closeAt U hωη) x hi⟩
theorem distinct_tuple_connections_subset (U : Finset (Fin 6 → ℤ))
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (x y : Fin 6 → ℤ) (a : Fin k → Fin 6 → ℤ) (b : Fin l → Fin 6 → ℤ) :
    {ω : Bond → Bool | (∀ i, a i ∈ clusterOff U ω x) ∧
      (∀ j, b j ∈ clusterOff U ω y) ∧
      clusterOff U ω x ≠ clusterOff U ω y} ⊆
      DisjointOccurrence {η : Bond → Bool | ∀ i, a i ∈ clusterOff U η x}
        {η : Bond → Bool | ∀ j, b j ∈ clusterOff U η y} := by
  intro ω hω
  obtain ⟨ha, hb, hne⟩ := hω
  let i0 : Fin k := ⟨0, hk⟩
  let j0 : Fin l := ⟨0, hl⟩
  have hxU : x ∉ U := (ha i0).1
  have hyU : y ∉ U := (hb j0).1
  obtain ⟨F, hFω, hFforce, hFcluster⟩ :=
    connections_witness (Finset.univ.image a) (fun v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact (ha i).2)
  obtain ⟨H, hHω, hHforce, hHcluster⟩ :=
    connections_witness (Finset.univ.image b) (fun v hv => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      exact (hb j).2)
  refine ⟨F, H, ?_, hFω, hHω, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e heF heH
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      let d : Bond := ⟨s(u, v), he⟩
      have hux := hFcluster d heF u (Sym2.mem_mk_left u v)
      have huy := hHcluster d heH u (Sym2.mem_mk_left u v)
      have hcl : clusterOff U ω x = clusterOff U ω y := by
        rw [clusterOff_of_notMem hxU, clusterOff_of_notMem hyU]
        exact (cluster_eq_of_mem hux).symm.trans (cluster_eq_of_mem huy)
      exact hne hcl
  · intro η hη i
    exact ⟨hxU, hFforce η hη (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  · intro η hη j
    exact ⟨hyU, hHforce η hη (b j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
theorem marked_tuples_le_product (L : ℕ) (β : ℝ≥0)
    (U : Finset (Fin 6 → ℤ)) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (x y : Fin 6 → ℤ) (a : Fin k → Fin 6 → ℤ) (b : Fin l → Fin 6 → ℤ) :
    percolationMeasure L β
        {ω | (∀ i, a i ∈ clusterOff U ω x) ∧
          (∀ j, b j ∈ clusterOff U ω y) ∧
          clusterOff U ω x ≠ clusterOff U ω y} ≤
      percolationMeasure L β {ω | ∀ i, a i ∈ clusterOff U ω x} *
        percolationMeasure L β {ω | ∀ j, b j ∈ clusterOff U ω y} :=
  (measure_mono (distinct_tuple_connections_subset U hk hl x y a b)).trans
    (percolationMeasure_bk L β (tuple_off_upper U x a) (tuple_off_upper U y b))
open Classical in
theorem encard_pow_eq_tsum_tuples (K : Set (Fin 6 → ℤ)) (k : ℕ) :
    (K.encard : ℝ≥0∞) ^ k =
      ∑' a : Fin k → Fin 6 → ℤ,
        if ∀ i, a i ∈ K then (1 : ℝ≥0∞) else 0 := by
  rw [PercLib.Probability.encard_eq_tsum_indicator, ← Fin.prod_const,
    ← PercLib.Percolation.Bond.tsum_fin_prod k
      (fun (_ : Fin k) (v : Fin 6 → ℤ) => K.indicator (fun _ => (1 : ℝ≥0∞)) v)]
  apply tsum_congr
  intro a
  by_cases ha : ∀ i, a i ∈ K
  · rw [ite_eq_left ha]
    calc
      (∏ i, K.indicator (fun _ => (1 : ℝ≥0∞)) (a i)) =
          ∏ _i : Fin k, (1 : ℝ≥0∞) :=
        Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (ha i) _
      _ = 1 := by simp
  · rw [ite_eq_right ha]
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
theorem measurable_off_tuple (U : Finset (Fin 6 → ℤ))
    {k : ℕ} (x : Fin 6 → ℤ) (a : Fin k → Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | ∀ i, a i ∈ clusterOff U ω x} := by
  have h : {ω : Bond → Bool | ∀ i, a i ∈ clusterOff U ω x} =
      ⋂ i : Fin k, {ω | a i ∈ clusterOff U ω x} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurable_clusterOff' U x) (measurableSet_mem (a i))
theorem offMoment_eq_tsum_tuples (L : ℕ) (β : ℝ≥0)
    (U : Finset (Fin 6 → ℤ)) (k : ℕ) (x : Fin 6 → ℤ) :
    offMoment L β U k x =
      ∑' a : Fin k → Fin 6 → ℤ,
        percolationMeasure L β {ω | ∀ i, a i ∈ clusterOff U ω x} := by
  classical
  unfold offMoment
  conv_lhs => arg 2; ext ω; rw [encard_pow_eq_tsum_tuples]
  have hfun (a : Fin k → Fin 6 → ℤ) :
      (fun ω : Bond → Bool => if ∀ i, a i ∈ clusterOff U ω x then (1 : ℝ≥0∞) else 0) =
      {ω : Bond → Bool | ∀ i, a i ∈ clusterOff U ω x}.indicator (fun _ => 1) := by
    funext ω
    by_cases ha : ∀ i, a i ∈ clusterOff U ω x <;> simp [ha, Set.indicator]
  have hm (a : Fin k → Fin 6 → ℤ) : AEMeasurable
      (fun ω : Bond → Bool => if ∀ i, a i ∈ clusterOff U ω x then (1 : ℝ≥0∞) else 0)
      (percolationMeasure L β) := by
    rw [hfun a]
    exact (measurable_const.indicator (measurable_off_tuple U x a)).aemeasurable
  rw [lintegral_tsum hm]
  apply tsum_congr
  intro a
  rw [hfun a]
  simpa using (lintegral_indicator_const (measurable_off_tuple U x a) (1 : ℝ≥0∞))
open Classical in
theorem joint_tuples_pointwise (U : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) (k l : ℕ) (x y : Fin 6 → ℤ) :
    ({η : Bond → Bool | clusterOff U η x ≠ clusterOff U η y}.indicator
      (fun η => ((clusterOff U η x).encard : ℝ≥0∞) ^ k *
        ((clusterOff U η y).encard : ℝ≥0∞) ^ l) ω) =
      ∑' p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ),
        ({η : Bond → Bool | (∀ i, p.1 i ∈ clusterOff U η x) ∧
          (∀ j, p.2 j ∈ clusterOff U η y) ∧
          clusterOff U η x ≠ clusterOff U η y}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω) := by
  let Kx := clusterOff U ω x
  let Ky := clusterOff U ω y
  by_cases hne : Kx ≠ Ky
  · have hmem : ω ∈ {η : Bond → Bool | clusterOff U η x ≠ clusterOff U η y} := hne
    rw [Set.indicator_of_mem hmem, encard_pow_eq_tsum_tuples,
      encard_pow_eq_tsum_tuples, ← tsum_pair_mul]
    apply tsum_congr
    intro p
    by_cases ha : ∀ i, p.1 i ∈ Kx <;> by_cases hb : ∀ j, p.2 j ∈ Ky <;>
      simp [Kx, Ky, ha, hb, hne, Set.indicator]
  · have hnot : ω ∉ {η : Bond → Bool | clusterOff U η x ≠ clusterOff U η y} := hne
    rw [Set.indicator_of_notMem hnot]
    have hzero (p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ)) :
        ({η : Bond → Bool | (∀ i, p.1 i ∈ clusterOff U η x) ∧
          (∀ j, p.2 j ∈ clusterOff U η y) ∧
          clusterOff U η x ≠ clusterOff U η y}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω) = 0 := by
      apply Set.indicator_of_notMem
      exact fun hp => hne hp.2.2
    simp only [hzero, tsum_zero]
theorem measurable_joint_tuples (U : Finset (Fin 6 → ℤ))
    {k l : ℕ} (x y : Fin 6 → ℤ)
    (a : Fin k → Fin 6 → ℤ) (b : Fin l → Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | (∀ i, a i ∈ clusterOff U ω x) ∧
      (∀ j, b j ∈ clusterOff U ω y) ∧
      clusterOff U ω x ≠ clusterOff U ω y} := by
  convert ((measurable_off_tuple U x a).inter (measurable_off_tuple U y b)).inter
    (measurable_off_distinct U x y) using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto
theorem boundaryDeficit_nonneg_of_off
    (L : ℕ) (β : ℝ≥0)
    (h : ∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l →
      ∀ x y : Fin 6 → ℤ, 0 ≤ offDeficit L β U k l x y)
    (A : Finset (Fin 6 → ℤ)) (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    0 ≤ boundaryDeficit L β A k l := by
  unfold boundaryDeficit
  apply tsum_nonneg
  intro x
  apply tsum_nonneg
  intro y
  exact mul_nonneg (mul_nonneg (attachWeight_nonneg L A x)
    (attachWeight_nonneg L A y)) (h A k l hk hl x y)
theorem lossQ_nonneg_of_boundary (L : ℕ) (β : ℝ≥0)
    (h : ∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l →
      0 ≤ boundaryDeficit L β A k l) :
    0 ≤ lossQ L β := by
  unfold lossQ clusterAverageReal
  apply integral_nonneg
  intro ω
  apply div_nonneg
  · unfold finLift
    split_ifs with hfin
    · exact h hfin.toFinset 1 1 (by omega) (by omega)
    · exact le_refl 0
  · exact ENNReal.toReal_nonneg
theorem offJoint_eq_tsum_tuples (L : ℕ) (β : ℝ≥0)
    (U : Finset (Fin 6 → ℤ)) (k l : ℕ) (x y : Fin 6 → ℤ) :
    (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
      ((clusterOff U ω x).encard : ℝ≥0∞) ^ k *
        ((clusterOff U ω y).encard : ℝ≥0∞) ^ l ∂percolationMeasure L β) =
      ∑' p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ),
        percolationMeasure L β
          {ω | (∀ i, p.1 i ∈ clusterOff U ω x) ∧
            (∀ j, p.2 j ∈ clusterOff U ω y) ∧
            clusterOff U ω x ≠ clusterOff U ω y} := by
  rw [← lintegral_indicator (measurable_off_distinct U x y)]
  calc
    ∫⁻ ω, {η : Bond → Bool | clusterOff U η x ≠ clusterOff U η y}.indicator
        (fun η => ((clusterOff U η x).encard : ℝ≥0∞) ^ k *
          ((clusterOff U η y).encard : ℝ≥0∞) ^ l) ω ∂percolationMeasure L β =
      ∫⁻ ω, ∑' p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ),
        ({η : Bond → Bool | (∀ i, p.1 i ∈ clusterOff U η x) ∧
          (∀ j, p.2 j ∈ clusterOff U η y) ∧
          clusterOff U η x ≠ clusterOff U η y}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω) ∂percolationMeasure L β := by
            apply lintegral_congr
            intro ω
            exact joint_tuples_pointwise U ω k l x y
    _ = _ := by
      rw [lintegral_tsum (f := fun p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ) =>
        fun ω : Bond → Bool =>
          ({η : Bond → Bool | (∀ i, p.1 i ∈ clusterOff U η x) ∧
            (∀ j, p.2 j ∈ clusterOff U η y) ∧
            clusterOff U η x ≠ clusterOff U η y}.indicator
            (fun _ => (1 : ℝ≥0∞)) ω))
        fun p => (measurable_const.indicator
          (measurable_joint_tuples U x y p.1 p.2)).aemeasurable]
      apply tsum_congr
      intro p
      simpa using (lintegral_indicator_const
        (measurable_joint_tuples U x y p.1 p.2) (1 : ℝ≥0∞))
theorem offDeficit_nonneg {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (x y : Fin 6 → ℤ) : 0 ≤ offDeficit L β U k l x y := by
  let α := fun a : Fin k → Fin 6 → ℤ =>
    percolationMeasure L β {ω | ∀ i, a i ∈ clusterOff U ω x}
  let δ := fun b : Fin l → Fin 6 → ℤ =>
    percolationMeasure L β {ω | ∀ j, b j ∈ clusterOff U ω y}
  let γ := fun p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ) =>
    percolationMeasure L β
      {ω | (∀ i, p.1 i ∈ clusterOff U ω x) ∧
        (∀ j, p.2 j ∈ clusterOff U ω y) ∧
        clusterOff U ω x ≠ clusterOff U ω y}
  have hineq : (∑' p, γ p) ≤ (∑' a, α a) * (∑' b, δ b) := by
    calc
      (∑' p, γ p) ≤
          ∑' p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ), α p.1 * δ p.2 := by
        apply tsum_le_tsum
        intro p
        exact marked_tuples_le_product L β U hk hl x y p.1 p.2
      _ = _ := tsum_pair_mul α δ
  have hα : (∑' a, α a) = offMoment L β U k x :=
    (offMoment_eq_tsum_tuples L β U k x).symm
  have hδ : (∑' b, δ b) = offMoment L β U l y :=
    (offMoment_eq_tsum_tuples L β U l y).symm
  have hγ : (∑' p, γ p) =
      ∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) ^ k *
          ((clusterOff U ω y).encard : ℝ≥0∞) ^ l ∂percolationMeasure L β :=
    (offJoint_eq_tsum_tuples L β U k l x y).symm
  rw [hα, hδ, hγ] at hineq
  have hfin : offMoment L β U k x * offMoment L β U l y ≠ ⊤ :=
    ENNReal.mul_ne_top (offMoment_lt_top hβ U k x).ne (offMoment_lt_top hβ U l y).ne
  have hr := ENNReal.toReal_mono hfin hineq
  rw [ENNReal.toReal_mul] at hr
  exact sub_nonneg.2 hr
theorem displacement_count_mass (A B : Set (Fin 6 → ℤ)) :
    (∑' z : Fin 6 → ℤ, ∑' u : A, ∑' v : B,
      if (v : Fin 6 → ℤ) - (u : Fin 6 → ℤ) = z then (1 : ℝ≥0∞) else 0) =
      (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) := by
  calc
    (∑' z : Fin 6 → ℤ, ∑' u : A, ∑' v : B,
      if (v : Fin 6 → ℤ) - (u : Fin 6 → ℤ) = z then (1 : ℝ≥0∞) else 0) =
        ∑' u : A, ∑' z : Fin 6 → ℤ, ∑' v : B,
          if (v : Fin 6 → ℤ) - (u : Fin 6 → ℤ) = z then (1 : ℝ≥0∞) else 0 :=
      tsum_comm
    _ = ∑' u : A, ∑' v : B, ∑' z : Fin 6 → ℤ,
          if (v : Fin 6 → ℤ) - (u : Fin 6 → ℤ) = z then (1 : ℝ≥0∞) else 0 := by
      apply tsum_congr
      intro u
      exact tsum_comm
    _ = ∑' u : A, ∑' v : B, (1 : ℝ≥0∞) := by
      apply tsum_congr
      intro u
      apply tsum_congr
      intro v
      simp
    _ = (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) := by
      rw [← ENNReal.tsum_set_one, ← ENNReal.tsum_set_one]
      rw [← ENNReal.tsum_mul_right]
      simp only [one_mul]
end Auxiliary47
end Z6
end
