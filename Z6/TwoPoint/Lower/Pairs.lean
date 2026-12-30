module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Library
public import Z6.Evolution.DeficitPositivityAux
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Bridge.Law

/-!
# The joint law of two distinct clusters at prescribed roots
Source: `tp:loss`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Lower

theorem measurable_encard_cluster (x : Pt) :
    Measurable fun ω : Config => ((cluster ω x).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)

theorem cluster_ne_iff (ω : Config) (x y : Pt) :
    cluster ω x ≠ cluster ω y ↔ y ∉ cluster ω x := by
  rw [not_iff_not]
  exact ⟨fun h => h ▸ mem_cluster_self ω y, fun h => (cluster_eq_of_mem h).symm⟩

theorem measurableSet_cluster_ne (x y : Pt) :
    MeasurableSet {ω : Config | cluster ω x ≠ cluster ω y} := by
  simp only [cluster_ne_iff]
  exact (measurableSet_connected x y).compl

/-- The law of a cluster is carried along translations. -/
theorem lintegral_cluster_at (L : ℕ) (β : ℝ≥0) (x : Pt) (Φ : Shape → ℝ≥0∞) :
    ∫⁻ ω, Φ (cluster ω x) ∂percolationMeasure L β =
      ∫⁻ ω, Φ ((· + x) '' cluster ω 0) ∂percolationMeasure L β := by
  simpa using lintegral_cluster_add L β 0 x Φ

theorem prob_mem_cluster (L : ℕ) (β : ℝ≥0) (x v : Pt) :
    percolationMeasure L β {ω | v ∈ cluster ω x} = twoPoint L β (x - v) := by
  classical
  have h := lintegral_cluster_at L β x ({A : Shape | v ∈ A}.indicator 1)
  have e1 : ∫⁻ ω, ({A : Shape | v ∈ A}.indicator 1 : Shape → ℝ≥0∞) (cluster ω x)
      ∂percolationMeasure L β = percolationMeasure L β {ω | v ∈ cluster ω x} := by
    rw [← lintegral_indicator_one (measurableSet_connected x v)]
    rfl
  have e2 : ∫⁻ ω, ({A : Shape | v ∈ A}.indicator 1 : Shape → ℝ≥0∞) ((· + x) '' cluster ω 0)
      ∂percolationMeasure L β = twoPoint L β (v - x) := by
    rw [twoPoint, ← lintegral_indicator_one (Z6.measurableSet_mem_cluster (v - x))]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.image_add_right,
      Set.mem_preimage, Pi.one_apply, sub_eq_add_neg]
  rw [← e1, h, e2, ← twoPoint_neg, neg_sub]

/-- The event of two marked distinct clusters. -/
def pairEvent (x u v : Pt) : Set Config :=
  {ω | u ∈ cluster ω 0 ∧ v ∈ cluster ω x ∧ cluster ω 0 ≠ cluster ω x}

theorem measurableSet_pairEvent (x u v : Pt) : MeasurableSet (pairEvent x u v) :=
  (measurableSet_connected 0 u).inter
    ((measurableSet_connected x v).inter (measurableSet_cluster_ne 0 x))

/-- Two marked distinct clusters cost at most the product. Source: `tp:root`, `tp:loss`. -/
theorem pairEvent_le (L : ℕ) (β : ℝ≥0) (x u v : Pt) :
    percolationMeasure L β (pairEvent x u v) ≤ twoPoint L β u * twoPoint L β (x - v) := by
  have h := Auxiliary47.marked_pair_le_product L β ∅ 0 u x v
  simp only [twoPointOff, clusterOff_empty] at h
  rw [prob_mem_cluster L β x v] at h
  refine le_trans (le_of_eq ?_) h
  simp only [pairEvent, cluster_ne_iff]

/-- Tonelli for a sum over the sites of the two clusters. -/
theorem lintegral_pair_sum (L : ℕ) (β : ℝ≥0) (x : Pt) (w : Pt → Pt → ℝ≥0∞)
    {P : Set Config} (hP : MeasurableSet P) :
    ∫⁻ ω, P.indicator (fun ω => ∑' u : cluster ω 0, ∑' v : cluster ω x, w u v) ω
        ∂percolationMeasure L β =
      ∑' u, ∑' v, w u v * percolationMeasure L β
        (P ∩ {ω | u ∈ cluster ω 0 ∧ v ∈ cluster ω x}) := by
  classical
  have hm : ∀ u v, MeasurableSet (P ∩ {ω : Config | u ∈ cluster ω 0 ∧ v ∈ cluster ω x}) :=
    fun u v => hP.inter ((measurableSet_connected 0 u).inter (measurableSet_connected x v))
  have e : ∀ ω, P.indicator (fun ω => ∑' u : cluster ω 0, ∑' v : cluster ω x, w u v) ω =
      ∑' u, ∑' v, (P ∩ {ω | u ∈ cluster ω 0 ∧ v ∈ cluster ω x}).indicator
        (fun _ => w u v) ω := by
    intro ω
    by_cases hω : ω ∈ P
    · rw [Set.indicator_of_mem hω,
        tsum_subtype (cluster ω 0) fun u : Pt => ∑' v : cluster ω x, w u v]
      refine tsum_congr fun u => ?_
      by_cases hu : u ∈ cluster ω 0
      · rw [Set.indicator_of_mem hu, tsum_subtype (cluster ω x) fun v : Pt => w u v]
        refine tsum_congr fun v => ?_
        simp [Set.indicator_apply, hω, hu]
      · simp [hu]
    · simp [hω]
  simp_rw [e]
  rw [lintegral_tsum fun u => (Measurable.tsum fun v =>
    measurable_const.indicator (hm u v)).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_tsum fun v => (measurable_const.indicator (hm u v)).aemeasurable]
  refine tsum_congr fun v => ?_
  rw [lintegral_indicator_const (hm u v)]

theorem measurable_pair_sum (x : Pt) (w : Pt → Pt → ℝ≥0∞) :
    Measurable fun ω : Config => ∑' u : cluster ω 0, ∑' v : cluster ω x, w u v := by
  classical
  have e : (fun ω : Config => ∑' u : cluster ω 0, ∑' v : cluster ω x, w u v) = fun ω =>
      ∑' u, ∑' v, {ω : Config | u ∈ cluster ω 0 ∧ v ∈ cluster ω x}.indicator
        (fun _ => w u v) ω := by
    funext ω
    rw [tsum_subtype (cluster ω 0) fun u : Pt => ∑' v : cluster ω x, w u v]
    refine tsum_congr fun u => ?_
    by_cases hu : u ∈ cluster ω 0
    · rw [Set.indicator_of_mem hu, tsum_subtype (cluster ω x) fun v : Pt => w u v]
      refine tsum_congr fun v => ?_
      simp [Set.indicator_apply, hu]
    · simp [hu]
  rw [e]
  exact Measurable.tsum fun u => Measurable.tsum fun v =>
    measurable_const.indicator
      ((measurableSet_connected 0 u).inter (measurableSet_connected x v))

theorem tsum_one_pair (A B : Shape) :
    (∑' _ : A, ∑' _ : B, (1 : ℝ≥0∞)) = (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) := by
  rw [ENNReal.tsum_set_one, ENNReal.tsum_const, mul_comm, mul_comm (A.encard : ℝ≥0∞)]
  congr 1

/-- The total mass of the two marked distinct clusters. -/
theorem tsum_pairEvent (L : ℕ) (β : ℝ≥0) (x : Pt) :
    ∑' z : Pt × Pt, percolationMeasure L β (pairEvent x z.1 z.2) =
      ∫⁻ ω, {ω | cluster ω 0 ≠ cluster ω x}.indicator
        (fun ω => ((cluster ω 0).encard : ℝ≥0∞) * ((cluster ω x).encard : ℝ≥0∞)) ω
        ∂percolationMeasure L β := by
  have h := lintegral_pair_sum L β x (fun _ _ => 1) (measurableSet_cluster_ne 0 x)
  simp only [tsum_one_pair, one_mul] at h
  rw [h, ← tsum_prod (f := fun u v : Pt => percolationMeasure L β
    ({ω | cluster ω 0 ≠ cluster ω x} ∩ {ω | u ∈ cluster ω 0 ∧ v ∈ cluster ω x}))]
  refine tsum_congr fun z => ?_
  congr 1
  ext ω
  simp only [pairEvent, Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

end Z6.TwoPoint.Lower
end
