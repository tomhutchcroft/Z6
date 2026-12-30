module

public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Model
public import Z6.TwoPoint.Contact.Pairs
public import Z6.TwoPoint.Library

/-!
# Two separate groups, pinned sums
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- Extended pinned expectation on distinct clusters. -/
def pinE (L : ℕ) (β : ℝ≥0) (x : Pt) (f : Shape → Shape → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, (if cluster ω 0 = cluster ω x then 0 else f (cluster ω 0) (cluster ω x))
    ∂percolationMeasure L β

/-- `h(u) = 𝔼[|K|; u ∈ K]`. -/
abbrev hm (L : ℕ) (β : ℝ≥0) (u : Pt) : ℝ≥0∞ := volumeMarkedTwoPoint L β u

/-- Any functional of two clusters is almost everywhere measurable below criticality. -/
theorem aemeasurable_two {R : Type*} [MeasurableSpace R] [Zero R] {L : ℕ} {β : ℝ≥0}
    (hb : Subcritical L β) (x : Pt) (f : Shape → Shape → R) :
    AEMeasurable (fun ω : Config => f (cluster ω 0) (cluster ω x)) (percolationMeasure L β) := by
  let P : Config → Option (Finset Pt) × Option (Finset Pt) := fun ω =>
    (Auxiliary45.finiteCluster 0 ω, Auxiliary45.finiteCluster x ω)
  let g : Option (Finset Pt) × Option (Finset Pt) → R := fun q =>
    match q with
    | (some A, some B) => f A B
    | _ => 0
  have hP : Measurable P :=
    (Auxiliary45.measurable_finiteCluster 0).prodMk (Auxiliary45.measurable_finiteCluster x)
  have hd : DiscreteMeasurableSpace (Option (Finset Pt)) := ⟨fun _ => trivial⟩
  have hg : Measurable g := Measurable.of_discrete
  refine ⟨g ∘ P, hg.comp hP, ?_⟩
  filter_upwards [ae_all_clusters_finite hb] with ω hω
  simp [g, P, Auxiliary45.finiteCluster, hω]

/-- Two disjoint groups cost at most the product. Source: `tp:root`. -/
theorem two_groups (L : ℕ) (β : ℝ≥0) (x : Pt) (S T : Finset Pt) :
    percolationMeasure L β {ω | cluster ω 0 ≠ cluster ω x ∧ (S : Shape) ⊆ cluster ω 0 ∧
      (T : Shape) ⊆ cluster ω x} ≤
    percolationMeasure L β {ω | (S : Shape) ⊆ cluster ω 0} *
      percolationMeasure L β {ω | (T : Shape) ⊆ cluster ω x} := by
  have h := separateGroups L β ![0, x] ![S, T]
  rw [Fin.prod_univ_two] at h
  refine le_trans (measure_mono ?_) h
  rintro ω ⟨h1, h2, h3⟩
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact h2
    · exact h3

theorem encard_eq_tsum (A : Shape) :
    ((A.encard : ℝ≥0∞)) = ∑' s : Pt, if s ∈ A then (1 : ℝ≥0∞) else 0 := by
  rw [← ENNReal.tsum_set_one, tsum_subtype A fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun x => ?_
  simp only [Set.indicator_apply]

/-- The marked membership at `x` is the marked membership at zero of the difference. -/
theorem lintegral_mark (L : ℕ) (β : ℝ≥0) (x v : Pt) :
    ∫⁻ ω, (if v ∈ cluster ω x then ((cluster ω x).encard : ℝ≥0∞) else 0)
      ∂percolationMeasure L β = hm L β (v - x) := by
  have h := lintegral_cluster_add L β 0 x
    (fun A : Shape => if v ∈ A then (A.encard : ℝ≥0∞) else 0)
  rw [zero_add] at h
  rw [h, hm, volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_connected 0 (v - x))]
  refine lintegral_congr fun ω => ?_
  have hi : Function.Injective (fun a : Pt => a + x) := add_left_injective x
  have hv : v ∈ (· + x) '' cluster ω 0 ↔ v - x ∈ cluster ω 0 := by
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨v - x, h, by simp⟩
  simp only [hv, Set.indicator_apply, Set.mem_ofPred_eq, hi.encard_image]

theorem sum_mark (L : ℕ) (β : ℝ≥0) (x v : Pt) :
    ∑' s : Pt, percolationMeasure L β {ω | (({v, s} : Finset Pt) : Shape) ⊆ cluster ω x} =
      hm L β (v - x) := by
  have hset : ∀ s : Pt, {ω : Config | (({v, s} : Finset Pt) : Shape) ⊆ cluster ω x} =
      {ω | v ∈ cluster ω x} ∩ {ω | s ∈ cluster ω x} := by
    intro s; ext ω; simp [Set.insert_subset_iff]
  rw [← lintegral_mark]
  have : ∀ ω : Config, (if v ∈ cluster ω x then ((cluster ω x).encard : ℝ≥0∞) else 0) =
      ∑' s : Pt, ({ω | v ∈ cluster ω x} ∩ {ω | s ∈ cluster ω x}).indicator 1 ω := by
    intro ω
    rw [encard_eq_tsum]
    by_cases h : v ∈ cluster ω x
    · simp [h, Set.indicator_apply]
    · simp [h]
  simp_rw [this]
  rw [lintegral_tsum fun s => (measurable_one.indicator
    ((measurableSet_connected x v).inter (measurableSet_connected x s))).aemeasurable]
  refine tsum_congr fun s => ?_
  rw [hset, lintegral_indicator_one
    ((measurableSet_connected x v).inter (measurableSet_connected x s))]

/-- Two marked memberships in distinct clusters. -/
theorem mark_groups (L : ℕ) (β : ℝ≥0) (x u v : Pt) :
    pinE L β x (fun A B => if u ∈ A ∧ v ∈ B then (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) else 0) ≤
      hm L β u * hm L β (v - x) := by
  have hu : hm L β u = hm L β (u - 0) := by rw [sub_zero]
  rw [hu, ← sum_mark L β 0 u, ← sum_mark L β x v, ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  let E : Pt → Pt → Set Config := fun s s' => {ω | cluster ω 0 ≠ cluster ω x ∧
    (({u, s} : Finset Pt) : Shape) ⊆ cluster ω 0 ∧ (({v, s'} : Finset Pt) : Shape) ⊆ cluster ω x}
  have hE : ∀ s s', MeasurableSet (E s s') := by
    intro s s'
    have h0 : MeasurableSet {ω : Config | cluster ω 0 ≠ cluster ω x} := by
      have : {ω : Config | cluster ω 0 ≠ cluster ω x} = {ω : Config | x ∈ cluster ω 0}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_iff_not]
        exact ⟨fun h => h ▸ mem_cluster_self ω x, fun h => (cluster_eq_of_mem h).symm⟩
      rw [this]; exact (measurableSet_connected 0 x).compl
    have : E s s' = {ω : Config | cluster ω 0 ≠ cluster ω x} ∩
        (({ω | u ∈ cluster ω 0} ∩ {ω | s ∈ cluster ω 0}) ∩
          ({ω | v ∈ cluster ω x} ∩ {ω | s' ∈ cluster ω x})) := by
      ext ω; simp [E, Set.insert_subset_iff]
    rw [this]
    exact h0.inter (((measurableSet_connected 0 u).inter (measurableSet_connected 0 s)).inter
      ((measurableSet_connected x v).inter (measurableSet_connected x s')))
  have hpt : ∀ ω : Config, (if cluster ω 0 = cluster ω x then 0 else
      if u ∈ cluster ω 0 ∧ v ∈ cluster ω x then
        ((cluster ω 0).encard : ℝ≥0∞) * ((cluster ω x).encard : ℝ≥0∞) else 0) =
      ∑' s, ∑' s', (E s s').indicator (1 : Config → ℝ≥0∞) ω := by
    intro ω
    by_cases h0 : cluster ω 0 = cluster ω x
    · simp [E, h0]
    by_cases h1 : u ∈ cluster ω 0 ∧ v ∈ cluster ω x
    · rw [ite_eq_right h0, ite_eq_left h1, encard_eq_tsum, encard_eq_tsum, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun s => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun s' => ?_
      by_cases h2 : s ∈ cluster ω 0 <;> by_cases h3 : s' ∈ cluster ω x <;>
        simp [E, h0, h1.1, h1.2, h2, h3, Set.insert_subset_iff]
    · rw [ite_eq_right h0, ite_eq_right h1]
      symm
      rw [tsum_eq_zero_iff]; intro s
      rw [tsum_eq_zero_iff]; intro s'
      apply Set.indicator_of_notMem
      rintro ⟨-, h2, h3⟩
      exact h1 ⟨h2 (by simp), h3 (by simp)⟩
  rw [pinE, lintegral_congr hpt, lintegral_tsum fun s => (Measurable.tsum fun s' =>
    measurable_one.indicator (hE s s')).aemeasurable]
  refine tsum_le_tsum fun s => ?_
  rw [lintegral_tsum fun s' => (measurable_one.indicator (hE s s')).aemeasurable]
  refine tsum_le_tsum fun s' => ?_
  rw [lintegral_indicator_one (hE s s')]
  exact two_groups L β x {u, s} {v, s'}

theorem twoPoint_shift (L : ℕ) (β : ℝ≥0) (x v : Pt) :
    percolationMeasure L β {ω | v ∈ cluster ω x} = twoPoint L β (v - x) := by
  have h := lintegral_cluster_add L β 0 x
    (fun A : Shape => if v ∈ A then (1 : ℝ≥0∞) else 0)
  rw [zero_add] at h
  have hv : ∀ ω, v ∈ (· + x) '' cluster ω 0 ↔ v - x ∈ cluster ω 0 := by
    intro ω
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨v - x, h, by simp⟩
  simp only [hv] at h
  rw [twoPoint, ← lintegral_indicator_one (measurableSet_connected x v),
    ← lintegral_indicator_one (measurableSet_connected 0 (v - x))]
  simpa [Set.indicator_apply] using h

/-- Two memberships in distinct clusters. -/
theorem plain_groups (L : ℕ) (β : ℝ≥0) (x u v : Pt) :
    pinE L β x (fun A B => if u ∈ A ∧ v ∈ B then 1 else 0) ≤
      twoPoint L β u * twoPoint L β (v - x) := by
  have h := two_groups L β x {u} {v}
  simp only [Finset.coe_singleton, Set.singleton_subset_iff] at h
  rw [twoPoint_shift, twoPoint_shift, sub_zero] at h
  refine le_trans (le_of_eq ?_) h
  have hm' : MeasurableSet {ω : Config | cluster ω 0 ≠ cluster ω x ∧ u ∈ cluster ω 0 ∧
      v ∈ cluster ω x} := by
    have : {ω : Config | cluster ω 0 ≠ cluster ω x ∧ u ∈ cluster ω 0 ∧ v ∈ cluster ω x} =
        {ω : Config | x ∈ cluster ω 0}ᶜ ∩ ({ω | u ∈ cluster ω 0} ∩ {ω | v ∈ cluster ω x}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      refine and_congr_left fun _ => not_iff_not.mpr ?_
      exact ⟨fun h => h ▸ mem_cluster_self ω x, fun h => (cluster_eq_of_mem h).symm⟩
    rw [this]
    exact (measurableSet_connected 0 x).compl.inter
      ((measurableSet_connected 0 u).inter (measurableSet_connected x v))
  rw [pinE, ← lintegral_indicator_one hm']
  refine lintegral_congr fun ω => ?_
  by_cases h0 : cluster ω 0 = cluster ω x <;> simp [h0, Set.indicator_apply]

/-- Site sums over the two clusters, bounded label by label. -/
theorem pinnedMean_sum_le {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (x : Pt)
    (W : Shape → Shape → ℝ≥0∞)
    (g : Pt → ℝ≥0∞) (M : Pt → Pt → ℝ≥0∞)
    (hM : ∀ u v, pinE L β x (fun A B => if u ∈ A ∧ v ∈ B then W A B else 0) ≤ M u v) :
    pinE L β x (fun A B => W A B * ∑' u : A, ∑' v : B, g ((v : Pt) - u)) ≤
      ∑' u, ∑' v, g (v - u) * M u v := by
  have hpt : ∀ ω : Config, (if cluster ω 0 = cluster ω x then 0 else W (cluster ω 0) (cluster ω x) *
      ∑' u : cluster ω 0, ∑' v : cluster ω x, g ((v : Pt) - u)) =
      ∑' u : Pt, ∑' v : Pt, g (v - u) * (if cluster ω 0 = cluster ω x then 0 else
        if u ∈ cluster ω 0 ∧ v ∈ cluster ω x then W (cluster ω 0) (cluster ω x) else 0) := by
    intro ω
    by_cases h0 : cluster ω 0 = cluster ω x
    · simp [h0]
    simp only [ite_eq_right h0]
    rw [tsum_subtype (cluster ω 0) (fun u => ∑' v : cluster ω x, g ((v : Pt) - u)),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    by_cases hu : u ∈ cluster ω 0
    · rw [Set.indicator_of_mem hu, tsum_subtype (cluster ω x) (fun v => g (v - u)),
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun v => ?_
      by_cases hv : v ∈ cluster ω x <;> simp [hu, hv, mul_comm]
    · simp [hu]
  have hmeas : ∀ u v : Pt, AEMeasurable (fun ω : Config => g (v - u) *
      (if cluster ω 0 = cluster ω x then 0 else
        if u ∈ cluster ω 0 ∧ v ∈ cluster ω x then W (cluster ω 0) (cluster ω x) else 0))
      (percolationMeasure L β) := fun u v =>
    aemeasurable_two hb x fun A B => g (v - u) * (if A = B then 0 else
      if u ∈ A ∧ v ∈ B then W A B else 0)
  rw [pinE, lintegral_congr hpt, lintegral_tsum fun u => (AEMeasurable.tsum fun v => hmeas u v)]
  refine tsum_le_tsum fun u => ?_
  rw [lintegral_tsum fun v => hmeas u v]
  refine tsum_le_tsum fun v => ?_
  rw [lintegral_const_mul'' _ (aemeasurable_two hb x fun A B => (if A = B then 0 else
      if u ∈ A ∧ v ∈ B then W A B else 0))]
  gcongr
  exact hM u v

/-- `∑_x g(x) I_x(A,B) = ∑_{u ∈ A, v ∈ B} g(v-u)`. -/
theorem sum_shiftCount (g : Pt → ℝ≥0∞) (A B : Shape) :
    ∑' x, g x * shiftCount A B x = ∑' u : A, ∑' v : B, g ((v : Pt) - u) := by
  simp only [shiftCount]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  rw [tsum_subtype B (fun v => g (v - u)), ← (Equiv.subRight (u : Pt)).tsum_eq]
  refine tsum_congr fun v => ?_
  by_cases hv : v ∈ B <;> simp [hv]

/-- `pairCount` in the measure form. -/
theorem pinE_eq {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (x : Pt) (f : Shape → Shape → ℝ≥0∞)
    (hinv : ∀ A B : Shape, ∀ v : Pt, f ((· + v) '' A) ((· + v) '' B) = f A B) :
    pinE L β x f = ∫⁻ p, shiftCount p.1 p.2 x * f p.1 p.2 ∂pairMeasure L β := by
  rw [pinE, pairCount L β hb x f hinv]
  exact pairMass_eq hb fun A B => shiftCount A B x * f A B

end Z6.TwoPoint.Contact
end
