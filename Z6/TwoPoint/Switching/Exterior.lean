module

public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Switching.Join
public import Z6.TwoPoint.Library
public import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Exposing the first cluster, the pivotal tail, and the count of small cuts
Source: `tp:small`, steps 1 to 3.
-/

public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Switching

/-- The event in `rarePiece`. -/
@[expose] def mid (u : Pt) (k : ℕ) (R : ℝ) : Set Config :=
  {ω | u ∈ cluster ω 0 ∧ ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧
    k ≤ 2 * pivotalDist ω 0 u}

theorem mem_mid {u : Pt} {k : ℕ} {R : ℝ} {ω : Config} : ω ∈ mid u k R ↔
    u ∈ cluster ω 0 ∧ ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧
      k ≤ 2 * pivotalDist ω 0 u := Iff.rfl

/-- The event `mid` is the library's middle test with nothing deleted. -/
theorem middleTest_iff {u : Pt} {k : ℕ} {R : ℝ} {ω : Config} :
    Auxiliary108.middleTest ∅ 0 u k R ω ↔ ω ∈ mid u k R := by
  rw [Auxiliary108.middleTest, clusterOff_empty, closeAt_empty, mem_mid]

theorem measurableSet_mid (u : Pt) (k : ℕ) (R : ℝ) : MeasurableSet (mid u k R) := by
  simpa only [middleTest_iff, Set.ofPred_mem_eq] using Auxiliary108.measurable_middleTest ∅ 0 u k R

theorem finite_of_le {A : Set Pt} {R : ℝ} (h : (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R) :
    A.Finite := by
  rw [← Set.encard_ne_top_iff]
  intro ht
  rw [ht] at h
  exact absurd (le_antisymm le_top h) (by simp)

theorem measure_connect (L : ℕ) (β : ℝ≥0) (x v : Pt) :
    percolationMeasure L β {ω | v ∈ cluster ω x} = twoPoint L β (x - v) := by
  have h := lintegral_cluster_add L β 0 x ({A : Set Pt | v ∈ A}.indicator 1)
  rw [zero_add] at h
  have e1 : ∫⁻ ω, {A : Set Pt | v ∈ A}.indicator 1 (cluster ω x) ∂percolationMeasure L β =
      percolationMeasure L β {ω | v ∈ cluster ω x} := by
    rw [← lintegral_indicator_one (measurableSet_connected x v)]
    exact lintegral_congr fun ω => by simp [Set.indicator_apply]
  have e2 : ∫⁻ ω, {A : Set Pt | v ∈ A}.indicator 1 ((· + x) '' cluster ω 0)
      ∂percolationMeasure L β = twoPoint L β (v - x) := by
    rw [twoPoint, ← lintegral_indicator_one (measurableSet_connected 0 (v - x))]
    refine lintegral_congr fun ω => ?_
    simp [Set.indicator_apply, sub_eq_add_neg]
  rw [← e1, h, e2, ← twoPoint_neg, neg_sub]

/-- Expose the first cluster with its internal bits, then restore it in the other
connection. Source: `tp:small`, step 3. -/
theorem exterior_le (L : ℕ) (β : ℝ≥0) (u x v : Pt) (k : ℕ) (R : ℝ) :
    percolationMeasure L β {ω | ω ∈ mid u k R ∧ x ∉ cluster ω 0 ∧ v ∈ cluster ω x} ≤
      percolationMeasure L β (mid u k R) * twoPoint L β (x - v) := by
  set P : Finset Pt → Set Config := fun B => Auxiliary108.middleExit ∅ 0 B u k R with hP
  have hPm : ∀ B, MeasurableSet (P B) := fun B => Auxiliary108.measurable_middleExit ∅ 0 B u k R
  have hPs : ∀ B, P B ⊆ mid u k R := fun B ω h => middleTest_iff.1 h.2
  have hPc : ∀ B, ∀ ω ∈ P B, cluster ω 0 = (B : Set Pt) := fun B ω h => by
    rw [← clusterOff_empty]; exact h.1.1
  have hcov : {ω | ω ∈ mid u k R ∧ x ∉ cluster ω 0 ∧ v ∈ cluster ω x} ⊆
      ⋃ B : Finset Pt, (P B ∩ {ω | v ∈ cluster (closeAt (∅ ∪ B) ω) x}) := by
    rintro ω ⟨h1, h2, h3⟩
    have h1' := mem_mid.1 h1
    have hf := finite_of_le h1'.2.1
    have hB : cluster ω 0 = (hf.toFinset : Set Pt) := hf.coe_toFinset.symm
    refine Set.mem_iUnion.2 ⟨hf.toFinset, ⟨⟨by rw [clusterOff_empty]; exact hB,
      hf.mem_toFinset.2 h1'.1⟩, middleTest_iff.2 h1⟩, ?_⟩
    change v ∈ cluster (closeAt (∅ ∪ hf.toFinset) ω) x
    rw [Finset.empty_union, Auxiliary45.cluster_closeAt_eq_of_root_cluster_eq ω _ hB
      (fun hx => h2 (hf.mem_toFinset.1 hx))]
    exact h3
  have hone : ∀ B, percolationMeasure L β (P B ∩ {ω | v ∈ cluster (closeAt (∅ ∪ B) ω) x}) ≤
      percolationMeasure L β (P B) * twoPoint L β (x - v) := by
    intro B
    have hEm : MeasurableSet {ω : Config | v ∈ cluster (closeAt (∅ ∪ B) ω) x} :=
      (measurableSet_connected x v).preimage (measurable_closeAt _)
    have hc := condition_exterior L β ∅ B (hPm B)
      (fun ω ω' h => Auxiliary108.middleExit_determined ∅ 0 B u k R h)
      ({ω : Config | v ∈ cluster ω x}.indicator 1)
      (measurable_one.indicator (measurableSet_connected x v))
    have e1 : ∀ ω, {ω : Config | v ∈ cluster ω x}.indicator (1 : Config → ℝ≥0∞)
        (closeAt (∅ ∪ B) ω) =
        {ω : Config | v ∈ cluster (closeAt (∅ ∪ B) ω) x}.indicator 1 ω := fun ω => by
      simp [Set.indicator_apply]
    simp only [e1] at hc
    rw [lintegral_indicator_one hEm, lintegral_indicator_one hEm, Measure.restrict_apply hEm,
      Set.inter_comm] at hc
    rw [hc, ← measure_connect]
    gcongr
    exact cluster_mono (Auxiliary13.closeAt_le _ _) x
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    intro B B' hne
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    exact Finset.coe_injective ((hPc B ω h).symm.trans (hPc B' ω h'))
  calc _ ≤ ∑' B, percolationMeasure L β (P B ∩ {ω | v ∈ cluster (closeAt (∅ ∪ B) ω) x}) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' B, percolationMeasure L β (P B) * twoPoint L β (x - v) := tsum_le_tsum hone
    _ = percolationMeasure L β (⋃ B, P B) * twoPoint L β (x - v) := by
        rw [ENNReal.tsum_mul_right, measure_iUnion hdisj hPm]
    _ ≤ _ := by
        gcongr
        exact Set.iUnion_subset hPs

/-- Source: `tp:small`, step 1. -/
theorem mid_sum {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (k : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    ENNReal.ofReal (Real.exp ((β : ℝ) * aBond L β * k / (8 * Real.sqrt R))) *
      ∑' u : Pt, percolationMeasure L β (mid u k R) ≤
      ENNReal.ofReal (2 * Real.exp 1) * susceptibility L β := by
  have h := uniform_pivotal_tail_bounds.1 L hL β hb ∅ 0 R hR
  have hoff : offMoment L β ∅ 1 0 = susceptibility L β := by
    simp only [offMoment, clusterOff_empty, pow_one, susceptibility]
  simp only [hoff, clusterOff_empty, closeAt_empty] at h
  refine le_trans ?_ h
  have hD : MeasurableSet {ω : Config | ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R} :=
    measurableSet_le measurable_encard_cluster measurable_const
  have ha := (aBond_pos hL hb).le
  rw [← lintegral_indicator hD]
  have e1 : ∀ u, percolationMeasure L β (mid u k R) =
      ∫⁻ ω, (mid u k R).indicator 1 ω ∂percolationMeasure L β :=
    fun u => (lintegral_indicator_one (measurableSet_mid u k R)).symm
  simp_rw [e1]
  rw [← lintegral_tsum fun u => (measurable_one.indicator (measurableSet_mid u k R)).aemeasurable,
    ← lintegral_const_mul _ (Measurable.tsum fun u =>
      measurable_one.indicator (measurableSet_mid u k R))]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R
  · rw [Set.indicator_of_mem (by exact hω), ← ENNReal.tsum_mul_left, tsum_subtype (clusterOff ∅ ω 0)
      (fun v : Pt => ENNReal.ofReal (Real.exp ((β : ℝ) * (entryJ L /
        (Real.exp ((β : ℝ) * entryJ L) - 1)) * pivotalDist ω 0 v / (4 * Real.sqrt R)))),
          clusterOff_empty]
    refine tsum_le_tsum fun u => ?_
    by_cases hu : ω ∈ mid u k R
    · have hu' := mem_mid.1 hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu'.1, Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hk : (k : ℝ) ≤ 2 * pivotalDist ω 0 u := by exact_mod_cast hu'.2.2
      have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 (by linarith)
      change (β : ℝ) * aBond L β * k / (8 * Real.sqrt R) ≤
        (β : ℝ) * aBond L β * pivotalDist ω 0 u / (4 * Real.sqrt R)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ (β : ℝ) * aBond L β * Real.sqrt R :=
        mul_nonneg (mul_nonneg β.2 ha) hs.le
      nlinarith [mul_le_mul_of_nonneg_left hk h0]
    · rw [Set.indicator_of_notMem hu, mul_zero]; exact zero_le
  · have hz : ∀ u, (mid u k R).indicator (1 : Config → ℝ≥0∞) ω = 0 := fun u =>
      Set.indicator_of_notMem (fun hu => hω (mem_mid.1 hu).2.1) _
    simp [hz]

/-- The selected cuts with few earlier separators. -/
@[expose] noncomputable def fewTest (k : ℕ) (R : ℝ) (σ : Config) (u _v : Pt) : ℝ≥0∞ :=
  if ((cluster σ 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧ σ ∉ mid u k R then 1 else 0

/-- Source: `tp:small`, step 2. -/
theorem few_count (x : Pt) {k : ℝ} (hk : 2 ≤ k) (R : ℝ) {ω : Config}
    (hfin : (cluster ω 0).Finite) :
    openTest x (fewTest ⌈k⌉₊ R) ω ≤
      {ω : Config | x ∈ cluster ω 0}.indicator (fun _ => ENNReal.ofReal k) ω := by
  have h := openTest_indicator x (fun σ u _ =>
    ((cluster σ 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧ σ ∉ mid u ⌈k⌉₊ R) ω
  have h' : openTest x (fewTest ⌈k⌉₊ R) ω = openTest x (fun σ u _ => @ite _
      (((cluster σ 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧ σ ∉ mid u ⌈k⌉₊ R)
      (Classical.propDecidable _) 1 0) ω := by
    congr 1
    funext σ u v
    unfold fewTest
    congr
  rw [h', h]
  set E : Set Bond := {e : Bond | e ∈ pivotalBonds ω 0 x ∧ ∃ u v : Pt, e.1 = s(u, v) ∧
    u ∈ cluster (Function.update ω e false) 0 ∧
    ((cluster (Function.update ω e false) 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧
      Function.update ω e false ∉ mid u ⌈k⌉₊ R} with hE
  rcases E.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
  · rw [h0]; simp
  · have hx : x ∈ cluster ω 0 := he0.1.2.1
    have hEf : E.Finite := (pivotalBonds_finite hx).subset fun e he => he.1
    obtain ⟨e, he, hmax⟩ := hEf.toFinset.exists_max_image (fun f => (originSide ω f).ncard)
      ⟨e0, hEf.mem_toFinset.2 he0⟩
    obtain ⟨u', hu1, hu2, -, hcard⟩ := maximalPrefix_proof ω hfin x hEf.toFinset
      (fun f hf => (hEf.mem_toFinset.1 hf).1) e he hmax
    obtain ⟨hp, u, v, huv, hu, hsm, hnot⟩ := hEf.mem_toFinset.1 he
    have huu : u' = u := by
      rw [huv] at hu1
      rcases Sym2.mem_iff.1 hu1 with rfl | rfl
      · rfl
      · exact absurd hu2 (pivotal_far hp huv hu).1
    subst huu
    have hlt : 2 * pivotalDist (Function.update ω e false) 0 u' < ⌈k⌉₊ := by
      by_contra hcon
      exact hnot (mem_mid.2 ⟨hu, hsm, not_lt.1 hcon⟩)
    have hlt' : ((2 * pivotalDist (Function.update ω e false) 0 u' : ℕ) : ℝ) < k :=
      Nat.lt_ceil.1 hlt
    have hc' : (hEf.toFinset.card : ℝ) ≤
        1 + pivotalDist (Function.update ω e false) 0 u' := by exact_mod_cast hcard
    push_cast at hlt'
    have hfinal : (hEf.toFinset.card : ℝ) ≤ k := by linarith
    rw [Set.indicator_of_mem (by exact hx), hEf.encard_eq_coe_toFinset_card]
    have : (((hEf.toFinset.card : ℕ∞) : ℝ≥0∞)) = ENNReal.ofReal (hEf.toFinset.card : ℝ) := by
      rw [ENNReal.ofReal_natCast]; rfl
    rw [this]
    exact ENNReal.ofReal_le_ofReal hfinal

end Z6.TwoPoint.Switching
end
