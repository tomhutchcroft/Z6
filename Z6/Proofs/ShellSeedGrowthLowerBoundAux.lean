module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureVolumeExteriorFormulaAux

/-! The later wired cluster is dominated by a finite family of clusters (finite range of the kernel),
its volume moments are finite, the hit exterior clusters bound its powers from below, and the
intensity difference is controlled by a mean value argument for the reciprocal susceptibility. -/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary1007

/-- A cluster of the closed-at-seed configuration of a vertex of the later cluster lies in the
later cluster. -/
theorem cluster_sub_later (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool) {v : Fin 6 → ℤ}
    (hv : v ∉ A) (hvl : v ∈ ⋃ a ∈ A, cluster (seedConfig A ω ω') a) :
    cluster (closeAt A ω) v ⊆ ⋃ a ∈ A, cluster (seedConfig A ω ω') a := by
  intro x hx
  have hxA : x ∉ A := fun h =>
    Set.disjoint_left.mp (Auxiliary57.cluster_closeAt_disjoint_seed A ω hv) hx h
  rw [Auxiliary57.mem_later_iff_seed_or_boundaryHit]
  refine Or.inr ⟨hxA, ?_⟩
  rw [Auxiliary57.mem_later_iff_seed_or_boundaryHit] at hvl
  rcases hvl with h | ⟨_, h⟩
  · exact (hv h).elim
  · rwa [cluster_eq_of_mem hx]

theorem section_measure (L : ℕ) (b c : ℝ≥0) (A : Finset (Fin 6 → ℤ)) {v : Fin 6 → ℤ}
    (hv : v ∉ A) (ω : Bond → Bool) :
    percolationMeasure L (c - b) {ω' | v ∈ ⋃ a ∈ A, cluster (seedConfig A ω ω') a} =
      ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
        (mergeRate L A (cluster (closeAt A ω) v)).toReal))) := by
  have hevent : {ω' : Bond → Bool | v ∈ ⋃ a ∈ A, cluster (seedConfig A ω ω') a} =
      {ω' | Auxiliary57.boundaryHit A ω' (cluster (closeAt A ω) v)} := by
    ext ω'
    simpa only [Set.mem_ofPred_eq, hv, false_or, not_false_eq_true, true_and] using
      Auxiliary57.mem_later_iff_seed_or_boundaryHit A ω ω' v
  rw [hevent, Auxiliary57.measure_boundaryHit L (c - b) A _ (Auxiliary57.cluster_closeAt_disjoint_seed A ω hv)]

theorem lintegral_mem_later_mul (L : ℕ) (b c : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    {v : Fin 6 → ℤ} (hv : v ∉ A) (f : (Bond → Bool) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, (if v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a then f q.1 else 0)
        ∂((percolationMeasure L c).prod (percolationMeasure L (c - b))) =
      ∫⁻ ω, f ω * ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
        (mergeRate L A (cluster (closeAt A ω) v)).toReal))) ∂percolationMeasure L c := by
  let E : Set ((Bond → Bool) × (Bond → Bool)) :=
    {q | v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a}
  have hE : MeasurableSet E := Auxiliary57.measurableSet_mem_later A v
  have hfun : (fun q : (Bond → Bool) × (Bond → Bool) =>
      (if v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a then f q.1 else 0)) =
      E.indicator (fun q => f q.1) := by
    funext q
    simp only [E, Set.indicator, Set.mem_ofPred_eq]
  rw [hfun, lintegral_prod (E.indicator fun q => f q.1) ((hf.comp measurable_fst).indicator hE).aemeasurable]
  apply lintegral_congr
  intro ω
  have hsec : (fun ω' => E.indicator (fun q => f q.1) (ω, ω')) =
      (Prod.mk ω ⁻¹' E).indicator (fun _ => f ω) := by
    funext ω'
    simp only [Set.indicator, Set.mem_preimage]
  rw [hsec, lintegral_indicator_const (measurable_prodMk_left hE)]
  congr 1
  exact section_measure L b c A hv ω

theorem measurable_encard_clusterOff (A : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => ((cluster (closeAt A ω) v).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster v).comp (measurable_closeAt A))

/-- Lower bound for a power of the later volume by the weighted hit exterior clusters. -/
theorem lintegral_hit_le_later_pow (L : ℕ) (b c : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (m : ℕ)
    (hm : 1 ≤ m) :
    ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (m - 1) *
          ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
            (mergeRate L A C).toReal)))) ∂percolationMeasure L c ≤
      ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)) ^ m
        ∂((percolationMeasure L c).prod (percolationMeasure L (c - b))) := by
  let F : (Bond → Bool) × (Bond → Bool) → (Fin 6 → ℤ) → ℝ≥0∞ := fun q v =>
    if v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a then
      ((cluster (closeAt A q.1) v).encard : ℝ≥0∞) ^ (m - 1) else 0
  let g : (Bond → Bool) × (Bond → Bool) → ℝ≥0∞ := fun q =>
    ∑' v : {v : Fin 6 → ℤ // v ∉ A}, F q v.1
  have hpt : ∀ q, g q ≤ (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)) ^ m := by
    intro q
    set S := ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a with hS
    have h1 : ((S.encard : ℝ≥0∞)) ^ m = ∑' v : S, ((S.encard : ℝ≥0∞)) ^ (m - 1) := by
      rw [ENNReal.tsum_set_const, ← pow_succ', Nat.sub_add_cancel hm]
    rw [h1, tsum_subtype S (fun _ => ((S.encard : ℝ≥0∞)) ^ (m - 1))]
    have h2 : g q = ∑' v : Fin 6 → ℤ, ({v : Fin 6 → ℤ | v ∉ A}.indicator (F q)) v :=
      tsum_subtype {v : Fin 6 → ℤ | v ∉ A} (F q)
    rw [h2]
    refine tsum_le_tsum fun v => ?_
    by_cases hvA : v ∈ A
    · rw [Set.indicator_of_notMem (by simpa using hvA)]
      exact zero_le
    rw [Set.indicator_of_mem (by simpa using hvA)]
    by_cases hvS : v ∈ S
    · rw [Set.indicator_of_mem hvS]
      have hvS' : v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a := hvS
      simp only [F, hvS', ↓reduceIte]
      have hsub := cluster_sub_later A q.1 q.2 hvA hvS'
      gcongr
    · rw [Set.indicator_of_notMem hvS]
      have hvS' : v ∉ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a := hvS
      simp only [F, hvS', ↓reduceIte]
      exact zero_le
  have hmeasF : ∀ v : {v : Fin 6 → ℤ // v ∉ A}, Measurable fun q : (Bond → Bool) × (Bond → Bool) => F q v.1 := by
    intro v
    refine Measurable.ite (Auxiliary57.measurableSet_mem_later A v.1) ?_ measurable_const
    exact ((measurable_encard_clusterOff A v.1).pow_const _).comp measurable_fst
  have hlow : ∫⁻ q, g q ∂((percolationMeasure L c).prod (percolationMeasure L (c - b))) ≤ _ :=
    lintegral_mono hpt
  refine le_trans (le_of_eq ?_) hlow
  have hit : ∀ v : {v : Fin 6 → ℤ // v ∉ A}, Measurable fun ω : Bond → Bool =>
      ((cluster (closeAt A ω) v.1).encard : ℝ≥0∞) ^ (m - 1) *
        ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
          (mergeRate L A (cluster (closeAt A ω) v.1)).toReal))) := fun v =>
    ((measurable_encard_clusterOff A v.1).pow_const _).mul (Auxiliary57.measurable_hit_cluster L (c - b) A v.2)
  calc _ = ∫⁻ ω, ∑' v : {v : Fin 6 → ℤ // v ∉ A},
        ((cluster (closeAt A ω) v.1).encard : ℝ≥0∞) ^ (m - 1) *
          ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
            (mergeRate L A (cluster (closeAt A ω) v.1)).toReal))) ∂percolationMeasure L c := by
        apply lintegral_congr
        intro ω
        exact (Auxiliary57.tsum_exterior_cluster_partition A ω (fun C => ((C.encard : ℝ≥0∞)) ^ (m - 1) *
          ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) * (mergeRate L A C).toReal))))).symm
    _ = ∑' v : {v : Fin 6 → ℤ // v ∉ A}, ∫⁻ ω,
        ((cluster (closeAt A ω) v.1).encard : ℝ≥0∞) ^ (m - 1) *
          ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
            (mergeRate L A (cluster (closeAt A ω) v.1)).toReal))) ∂percolationMeasure L c :=
        lintegral_tsum fun v => (hit v).aemeasurable
    _ = ∑' v : {v : Fin 6 → ℤ // v ∉ A}, ∫⁻ q, F q v.1
          ∂((percolationMeasure L c).prod (percolationMeasure L (c - b))) := by
        refine tsum_congr fun v => ?_
        exact (lintegral_mem_later_mul L b c A v.2 _ ((measurable_encard_clusterOff A v.1).pow_const _)).symm
    _ = _ := (lintegral_tsum fun v => (hmeasF v).aemeasurable).symm

theorem closeAt_le (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : closeAt A ω ≤ ω := by
  intro e
  simp only [closeAt]
  split_ifs <;> simp

theorem cluster_closeAt_subset (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) (x : Fin 6 → ℤ) :
    cluster (closeAt A ω) x ⊆ cluster ω x := fun y hy =>
  (isUpperSet_connection x y) (closeAt_le A ω) hy

theorem finite_range_set (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    Set.Finite {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0} := by
  let box : Finset (Fin 6 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L
  have hsub : {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0} ⊆
      ⋃ a ∈ (A : Set (Fin 6 → ℤ)), (fun d => a + d) '' (box : Set (Fin 6 → ℤ)) := by
    rintro b ⟨a, ha, hne⟩
    refine Set.mem_iUnion₂.mpr ⟨a, ha, b - a, ?_, by simp⟩
    have hx : ∀ i, |(b - a) i| ≤ (L : ℤ) := by
      by_contra hcon
      apply hne
      rw [interaction, ite_eq_right_iff]
      exact fun h => (hcon h.2).elim
    simp only [box, Fintype.coe_piFinset, Set.mem_pi,
      Set.mem_univ, Finset.coe_Icc, Set.mem_Icc, forall_true_left]
    intro i
    exact abs_le.mp (hx i)
  exact Set.Finite.subset (Set.Finite.biUnion A.finite_toSet fun a _ =>
    Set.Finite.image _ (Finset.finite_toSet box)) hsub

theorem mergeRate_eq_zero_of_far (L : ℕ) (A : Finset (Fin 6 → ℤ)) (C : Set (Fin 6 → ℤ))
    (hC : ∀ b ∈ C, b ∉ {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0}) :
    mergeRate L A C = 0 := by
  unfold mergeRate
  refine tsum_eq_zero_iff.mpr fun a => tsum_eq_zero_iff.mpr fun b => ?_
  have h : interaction L ((b : Fin 6 → ℤ) - a) = 0 := by
    by_contra hne
    exact hC b b.2 ⟨a, a.2, hne⟩
  rw [h, ENNReal.ofReal_zero]

theorem ae_later_near (L : ℕ) (b c : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    ∀ᵐ q ∂((percolationMeasure L c).prod (percolationMeasure L (c - b))),
      ∀ v : Fin 6 → ℤ, v ∉ A → v ∈ (⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a) →
        ∃ b' ∈ {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0},
          b' ∈ cluster (closeAt A q.1) v := by
  rw [ae_all_iff]
  intro v
  by_cases hv : v ∉ A
  swap
  · exact Filter.Eventually.of_forall fun q h => (hv h).elim
  let Bs : Set (Fin 6 → ℤ) := {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0}
  let Zv : Set (Bond → Bool) := {ω | ∀ b' ∈ Bs, b' ∉ cluster (closeAt A ω) v}
  have hZ : MeasurableSet Zv := by
    have : Zv = ⋂ b' ∈ Bs, {ω | b' ∉ cluster (closeAt A ω) v} := by
      ext ω; simp [Zv]
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable Bs) fun b' _ => ?_
    exact (Measurable.setOf ((measurable_set_mem b').comp (measurable_clusterOff A v))).compl
  have hint := lintegral_mem_later_mul L b c A hv (Zv.indicator fun _ => 1)
    (measurable_const.indicator hZ)
  have hzero : ∫⁻ ω, Zv.indicator (fun _ => (1 : ℝ≥0∞)) ω * ENNReal.ofReal (1 - Real.exp
      (-(((c - b : ℝ≥0) : ℝ) * (mergeRate L A (cluster (closeAt A ω) v)).toReal)))
        ∂percolationMeasure L c = 0 := by
    have h0 : ∀ ω, Zv.indicator (fun _ => (1 : ℝ≥0∞)) ω * ENNReal.ofReal (1 - Real.exp
        (-(((c - b : ℝ≥0) : ℝ) * (mergeRate L A (cluster (closeAt A ω) v)).toReal))) = 0 := by
      intro ω
      by_cases hω : ω ∈ Zv
      · have hr : mergeRate L A (cluster (closeAt A ω) v) = 0 :=
          mergeRate_eq_zero_of_far L A _ fun b' hb' hbs => hω b' hbs hb'
        rw [hr]
        simp
      · rw [Set.indicator_of_notMem hω, zero_mul]
    simp only [h0, lintegral_zero]
  rw [hzero] at hint
  have hmeas : Measurable fun q : (Bond → Bool) × (Bond → Bool) =>
      (if v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a then
        (Zv.indicator fun _ => (1 : ℝ≥0∞)) q.1 else 0) :=
    Measurable.ite (Auxiliary57.measurableSet_mem_later A v)
      ((measurable_const.indicator hZ).comp measurable_fst) measurable_const
  have hae := (lintegral_eq_zero_iff' hmeas.aemeasurable).mp hint
  filter_upwards [hae] with q hq _ hvl
  by_contra hcon
  have hZq : q.1 ∈ Zv := by
    intro b' hb'
    exact fun hb'' => hcon ⟨b', hb', hb''⟩
  simp only [Pi.zero_apply, hvl, ↓reduceIte, Set.indicator_of_mem hZq] at hq
  exact one_ne_zero hq

theorem later_subset_near (L : ℕ) (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool)
    (hq : ∀ v : Fin 6 → ℤ, v ∉ A → v ∈ (⋃ a ∈ A, cluster (seedConfig A ω ω') a) →
        ∃ b' ∈ {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0},
          b' ∈ cluster (closeAt A ω) v) :
    (⋃ a ∈ A, cluster (seedConfig A ω ω') a) ⊆
      (A : Set (Fin 6 → ℤ)) ∪ ⋃ b ∈ {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0},
        cluster ω b := by
  intro x hx
  by_cases hxA : x ∈ A
  · exact Or.inl hxA
  obtain ⟨b', hb's, hb'x⟩ := hq x hxA hx
  refine Or.inr (Set.mem_iUnion₂.mpr ⟨b', hb's, ?_⟩)
  refine cluster_closeAt_subset A ω b' ?_
  rw [cluster_eq_of_mem hb'x]
  exact mem_cluster_self _ x

theorem encard_biUnion_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (K : ι → Set (Fin 6 → ℤ)) :
    (((⋃ i ∈ s, K i).encard : ℝ≥0∞)) ≤ ∑ i ∈ s, ((K i).encard : ℝ≥0∞) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.set_biUnion_insert]
    refine le_trans ?_ (add_le_add_right ih _)
    have := Set.encard_union_le (K j) (⋃ i ∈ s, K i)
    exact_mod_cast ENat.toENNReal_le.mpr this

theorem mul_le_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := by gcongr
      _ = y ^ 2 := (sq y).symm
      _ ≤ _ := le_add_self
  · calc x * y ≤ x * x := by gcongr
      _ = x ^ 2 := (sq x).symm
      _ ≤ _ := le_self_add

theorem sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ 2 * s.card * ∑ i ∈ s, f i ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  calc ∑ i ∈ s, ∑ j ∈ s, f i * f j ≤ ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 + f j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_add_sq _ _
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring

theorem lintegral_cluster_pow_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (b : Fin 6 → ℤ) (k : ℕ) :
    ∫⁻ ω, ((cluster ω b).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β < ⊤ := by
  have h := lintegral_cluster_add L β 0 b (fun S => ((S.encard : ℝ≥0∞)) ^ k)
  simp only [zero_add] at h
  rw [h]
  have himg : ∀ ω : Bond → Bool,
      (((fun x => x + b) '' cluster ω 0).encard : ℝ≥0∞) = ((cluster ω 0).encard : ℝ≥0∞) := by
    intro ω
    rw [(add_left_injective b).encard_image]
  simp only [himg]
  exact lintegral_encard_pow_lt_top hβ k

theorem measurable_encard_cluster_at (b : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => ((cluster ω b).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster b)

theorem lintegral_later_pow_lt_top (L : ℕ) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (b : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)) ^ m
      ∂((percolationMeasure L β).prod (percolationMeasure L (β - b))) < ⊤ := by
  have hfin := finite_range_set L A
  set Bf := hfin.toFinset with hBf
  set K : (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ := fun b ω => ((cluster ω b).encard : ℝ≥0∞) with hK
  let a : ℝ≥0∞ := A.card
  let N : (Bond → Bool) → ℝ≥0∞ := fun ω => a + ∑ b ∈ Bf, K b ω
  have hdom : ∀ᵐ q ∂((percolationMeasure L β).prod (percolationMeasure L (β - b))),
      (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)) ≤ N q.1 := by
    filter_upwards [ae_later_near L b β A] with q hq
    have hsub := later_subset_near L A q.1 q.2 hq
    have h1 := Set.encard_le_encard hsub
    have h2 := Set.encard_union_le (A : Set (Fin 6 → ℤ))
      (⋃ b ∈ {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0}, cluster q.1 b)
    have h3 : (⋃ b ∈ {b : Fin 6 → ℤ | ∃ a ∈ A, interaction L (b - a) ≠ 0}, cluster q.1 b) =
        ⋃ b ∈ Bf, cluster q.1 b := by
      ext x
      simp [hBf]
    rw [h3] at h2
    have h4 := encard_biUnion_le_sum Bf (fun b => cluster q.1 b)
    have h5 : (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) = a := by
      simp only [a, Set.encard_coe_eq_coe_finsetCard]
      simp
    calc _ ≤ (((A : Set (Fin 6 → ℤ)) ∪ ⋃ b ∈ Bf, cluster q.1 b).encard : ℝ≥0∞) := by
          rw [← h3] at *
          exact ENat.toENNReal_le.mpr h1
      _ ≤ (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) + (((⋃ b ∈ Bf, cluster q.1 b).encard : ℝ≥0∞)) := by
          exact_mod_cast ENat.toENNReal_le.mpr h2
      _ ≤ N q.1 := by
          rw [h5]
          exact add_le_add_right h4 _
  have hpow : ∀ x : ℝ≥0∞, x ^ m ≤ x + x ^ 2 := by
    intro x
    rcases hm with rfl | rfl
    · simp
    · exact le_add_self
  let c1 : ℝ≥0∞ := 6 * Bf.card
  let G : (Bond → Bool) → ℝ≥0∞ := fun ω => (a + 3 * a ^ 2) + ∑ b ∈ Bf, (K b ω + c1 * K b ω ^ 2)
  have hNG : ∀ ω, N ω ^ m ≤ G ω := by
    intro ω
    set S := ∑ b ∈ Bf, K b ω with hS
    have h1 : N ω ^ 2 ≤ 3 * a ^ 2 + c1 * ∑ b ∈ Bf, K b ω ^ 2 := by
      have e : N ω ^ 2 = a ^ 2 + 2 * (a * S) + S ^ 2 := by
        simp only [N]; ring
      have h2 := mul_le_add_sq a S
      have h3 := sum_sq_le Bf (fun b => K b ω)
      calc N ω ^ 2 = a ^ 2 + 2 * (a * S) + S ^ 2 := e
        _ ≤ a ^ 2 + 2 * (a ^ 2 + S ^ 2) + S ^ 2 := by gcongr
        _ = 3 * a ^ 2 + 3 * S ^ 2 := by ring
        _ ≤ 3 * a ^ 2 + 3 * (2 * Bf.card * ∑ b ∈ Bf, K b ω ^ 2) := by gcongr
        _ = _ := by simp only [c1]; ring
    calc N ω ^ m ≤ N ω + N ω ^ 2 := hpow _
      _ ≤ (a + S) + (3 * a ^ 2 + c1 * ∑ b ∈ Bf, K b ω ^ 2) := add_le_add le_rfl h1
      _ = G ω := by
        simp only [G, Finset.sum_add_distrib, ← Finset.mul_sum, hS]
        ring
  have hKm : ∀ b, Measurable (K b) := fun b => measurable_encard_cluster_at b
  have hGlt : ∫⁻ ω, G ω ∂percolationMeasure L β < ⊤ := by
    have hGm : ∀ b ∈ Bf, Measurable fun ω => K b ω + c1 * K b ω ^ 2 := fun b _ =>
      (hKm b).add (((hKm b).pow_const 2).const_mul _)
    simp only [G]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum Bf hGm]
    refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.sum_lt_top.mpr fun b _ => ?_⟩
    · have : a < ⊤ := ENNReal.natCast_lt_top _
      exact ENNReal.add_lt_top.mpr ⟨this, ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top this)⟩
    · rw [lintegral_add_left (hKm b), lintegral_const_mul _ ((hKm b).pow_const 2)]
      refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top ?_ ?_⟩
      · simpa using lintegral_cluster_pow_lt_top hβ b 1
      · simp only [c1]
        exact ENNReal.mul_lt_top (by simp) (ENNReal.natCast_lt_top _)
      · exact lintegral_cluster_pow_lt_top hβ b 2
  have hNm : Measurable N := measurable_const.add (Finset.measurable_sum _ fun b _ => hKm b)
  calc _ ≤ ∫⁻ q, N q.1 ^ m ∂((percolationMeasure L β).prod (percolationMeasure L (β - b))) :=
        lintegral_mono_ae (by
          filter_upwards [hdom] with q hq
          exact pow_le_pow_left' hq m)
    _ = ∫⁻ ω, N ω ^ m ∂percolationMeasure L β := by
        rw [lintegral_prod (fun q : (Bond → Bool) × (Bond → Bool) => N q.1 ^ m)
          ((hNm.pow_const m).comp measurable_fst).aemeasurable]
        simp
    _ ≤ ∫⁻ ω, G ω ∂percolationMeasure L β := lintegral_mono hNG
    _ < ⊤ := hGlt

theorem reciprocal_chi_deriv {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (hG : 0 < flowG L x) :
    HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L x) x := by
  have hχ := chiReal_pos hc
  have he : deriv (chiReal L) x = flowG L x * chiReal L x ^ 2 := by
    rw [flowG_eq_deriv _ hx, div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]
  have hh : HasDerivAt (chiReal L) (flowG L x * chiReal L x ^ 2) x :=
    he ▸ (differentiableAt_of_deriv_ne_zero
      (he.trans_ne (mul_pos hG (pow_pos hχ _)).ne')).hasDerivAt
  convert hh.fun_inv hχ.ne' using 1
  field_simp

/-- The intensity difference over a window where `G` stays within a factor of `1/2` and `3/2`. -/
theorem delta_bounds {L : ℕ} {β βy : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hy0 : 0 < (βy : ℝ)) (hlt : (βy : ℝ) < β) (hGβ : 0 < flowG L β) (ε' : ℝ)
    (hε' : ε' ≤ 1 / 2)
    (hcomp : ∀ x ∈ Set.Icc (βy : ℝ) β, |flowG L x / flowG L β - 1| ≤ ε')
    (h : ℝ) (hh0 : 0 < h) (hh : chiReal L βy = chiReal L β / (1 + h)) :
    h / (2 * flowG L β * chiReal L β) ≤ (β : ℝ) - βy ∧
      (β : ℝ) - βy ≤ 2 * h / (flowG L β * chiReal L β) := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  have hsub (x : ℝ) (hx : x ∈ Set.Icc (βy : ℝ) β) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hGlo (x : ℝ) (hx : x ∈ Set.Icc (βy : ℝ) β) :
      flowG L β / 2 ≤ flowG L x ∧ flowG L x ≤ 3 / 2 * flowG L β := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hcomp x hx)
    have e : flowG L x = flowG L x / flowG L β * flowG L β := by field_simp
    constructor
    · rw [e]
      nlinarith only [h1, hε', hGβ]
    · rw [e]
      nlinarith only [h2, hε', hGβ]
  have hGx (x : ℝ) (hx : x ∈ Set.Icc (βy : ℝ) β) : 0 < flowG L x :=
    lt_of_lt_of_le (by linarith only [hGβ]) (hGlo x hx).1
  have hder (x : ℝ) (hx : x ∈ Set.Icc (βy : ℝ) β) :
      HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L x) x :=
    reciprocal_chi_deriv (hy0.trans_le hx.1) (hsub x hx) (hGx x hx)
  obtain ⟨u, hu, hmean⟩ := exists_hasDerivAt_eq_slope (fun x => (chiReal L x)⁻¹)
    (fun x => -flowG L x) hlt (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Set.Ioo_subset_Icc_self hx))
  have hΔ := sub_pos.mpr hlt
  have hm := (eq_div_iff hΔ.ne').mp hmean
  have hmain : flowG L u * ((β : ℝ) - βy) = h / chiReal L β := by
    rw [hh] at hm
    have : ((chiReal L β / (1 + h))⁻¹ - (chiReal L β)⁻¹) = h / chiReal L β := by
      field_simp
      ring
    linarith only [hm, this]
  obtain ⟨hlo, hhi⟩ := hGlo u (Set.Ioo_subset_Icc_self hu)
  have hmul : flowG L u * ((β : ℝ) - βy) * chiReal L β = h := by
    rw [hmain]; field_simp
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [hmul, hhi, hΔ, hχ, hGβ, mul_pos hΔ hχ, mul_pos (mul_pos hΔ hχ) hGβ, hh0]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith only [hmul, hlo, hΔ, hχ, hGβ, mul_pos hΔ hχ, mul_pos (mul_pos hΔ hχ) hGβ]

theorem one_sub_exp_neg_ge (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : u / 2 ≤ 1 - Real.exp (-u) := by
  have he := Real.add_one_le_exp u
  have hp := Real.exp_pos u
  have hinv : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hle : Real.exp (-u) ≤ 1 - u / 2 := by
    by_contra hcon
    have h2 : 1 - u / 2 < Real.exp (-u) := not_le.mp hcon
    have h3 : (1 - u / 2) * Real.exp u < Real.exp (-u) * Real.exp u :=
      mul_lt_mul_of_pos_right h2 hp
    nlinarith only [h3, hinv, he, h0, h1, mul_nonneg h0 (sub_nonneg.mpr h1)]
  linarith only [hle]

theorem hit_lower (L : ℕ) (A : Finset (Fin 6 → ℤ)) (C : Set (Fin 6 → ℤ))
    (Δ G χ ystar h : ℝ) (hGχ : 0 < G * χ) (hΔ : 0 ≤ Δ) (hh : 0 ≤ h)
    (hlow : h / (2 * G * χ) ≤ Δ) (hys : 0 ≤ ystar) (hsmall : Δ * G * χ * ystar ≤ 1)
    (hY : mergeRate L A C / ENNReal.ofReal (G * χ) ≤ ENNReal.ofReal ystar) :
    ENNReal.ofReal (h / 4) * mergeRate L A C ≤
      ENNReal.ofReal (G * χ) * ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal))) := by
  have hfin := (Auxiliary57.mergeRate_lt_top L A C).ne
  set r := (mergeRate L A C).toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hrate : mergeRate L A C = ENNReal.ofReal r := (ENNReal.ofReal_toReal hfin).symm
  have hY' : r ≤ ystar * (G * χ) := by
    rw [ENNReal.div_le_iff (by simpa using hGχ) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hys] at hY
    rw [hrate] at hY
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hys hGχ.le)).mp hY
  have hu1 : Δ * r ≤ 1 := by
    calc Δ * r ≤ Δ * (ystar * (G * χ)) := by gcongr
      _ = Δ * G * χ * ystar := by ring
      _ ≤ 1 := hsmall
  have hexp := one_sub_exp_neg_ge (Δ * r) (mul_nonneg hΔ hr0) hu1
  have hh' : h ≤ 2 * Δ * (G * χ) := by
    have := (div_le_iff₀ (by linarith only [hGχ] : 0 < 2 * G * χ)).mp hlow
    linarith only [this]
  rw [hrate, ← ENNReal.ofReal_mul (by linarith only [hh]), ← ENNReal.ofReal_mul hGχ.le]
  apply ENNReal.ofReal_le_ofReal
  calc h / 4 * r ≤ (2 * Δ * (G * χ)) / 4 * r := by gcongr
    _ = G * χ * (Δ * r / 2) := by ring
    _ ≤ G * χ * (1 - Real.exp (-(Δ * r))) := by gcongr

theorem F_bounds (L : ℕ) {β βy : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hyβ : βy ≤ β) (m : ℕ) (hm : m = 1 ∨ m = 2) (ζ G χ ystar h Δ : ℝ)
    (hζ : 0 < ζ) (hGχ : 0 < G * χ) (hΔ : Δ = (β : ℝ) - βy) (hh : 0 ≤ h)
    (hlow : h / (2 * G * χ) ≤ Δ) (hys : 0 ≤ ystar) (hsmall : Δ * G * χ * ystar ≤ 1)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    (∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞) /
        ENNReal.ofReal ζ) ^ m
        ∂((percolationMeasure L β).prod (percolationMeasure L (β - βy)))) < ⊤ ∧
    ENNReal.ofReal (h / 4) * (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ) *
      ((∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          mergeRate L A C *
          (if mergeRate L A C / ENNReal.ofReal (G * χ) ≤ ENNReal.ofReal ystar then
            (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ (m - 1) else 0)
          ∂percolationMeasure L β) / ENNReal.ofReal (G * χ * A.card)) ≤
    ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞) /
        ENNReal.ofReal ζ) ^ m
        ∂((percolationMeasure L β).prod (percolationMeasure L (β - βy))) := by
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hc1 : ENNReal.ofReal ζ ≠ 0 := by simpa using hζ
  have hc1' : ENNReal.ofReal ζ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc2 : ENNReal.ofReal (G * χ) ≠ 0 := by simpa using hGχ
  have hc2' : ENNReal.ofReal (G * χ) ≠ ⊤ := ENNReal.ofReal_ne_top
  set c1 := ENNReal.ofReal ζ with hc1d
  set c2 := ENNReal.ofReal (G * χ) with hc2d
  set I := ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)) ^ m
        ∂((percolationMeasure L β).prod (percolationMeasure L (β - βy))) with hI
  have hFeq : ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞) / c1) ^ m
        ∂((percolationMeasure L β).prod (percolationMeasure L (β - βy))) = I * (c1 ^ m)⁻¹ := by
    have hx : ∀ x : ℝ≥0∞, (x / c1) ^ m = x ^ m * (c1 ^ m)⁻¹ := by
      intro x
      rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
    simp only [hx, hI]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hc1))
  have hIlt : I < ⊤ := lintegral_later_pow_lt_top L hβ _ A m hm
  rw [hFeq]
  refine ⟨ENNReal.mul_lt_top hIlt (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (pow_ne_zero _ hc1))), ?_⟩
  have hxk : ∀ (k : ℕ) (x : ℝ≥0∞), (x / c1) ^ k = x ^ k * (c1 ^ k)⁻¹ := by
    intro k x
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
  have hcast : (((β - βy : ℝ≥0)) : ℝ) = Δ := by rw [hΔ]; exact NNReal.coe_sub hyβ
  have hT := lintegral_hit_le_later_pow L βy β A m hm1
  rw [hcast] at hT
  set K : ℝ≥0∞ := c2 * (c1 ^ (m - 1))⁻¹ with hKd
  have hKtop : K ≠ ⊤ :=
    ENNReal.mul_ne_top hc2' (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hc1))
  have hpt : ∀ ω : Bond → Bool, ENNReal.ofReal (h / 4) * ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
        (if mergeRate L A C / c2 ≤ ENNReal.ofReal ystar then
          (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / c1) ^ (m - 1) else 0) ≤
      K * ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (m - 1) *
          ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal)))) := by
    intro ω
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun C => ?_
    by_cases hY : mergeRate L A C / c2 ≤ ENNReal.ofReal ystar
    · simp only [hY, ↓reduceIte, hxk]
      have key := hit_lower L A C Δ G χ ystar h hGχ (by rw [hΔ]; exact sub_nonneg.mpr (by exact_mod_cast hyβ))
        hh hlow hys hsmall hY
      calc ENNReal.ofReal (h / 4) * (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
            (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (m - 1) * (c1 ^ (m - 1))⁻¹))
          = (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (m - 1)
              * (c1 ^ (m - 1))⁻¹)) * (ENNReal.ofReal (h / 4) * mergeRate L A C) := by ring
        _ ≤ (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (m - 1)
              * (c1 ^ (m - 1))⁻¹)) * (c2 * ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal)))) := by
            gcongr
        _ = _ := by simp only [hKd]; ring
    · simp only [hY, ↓reduceIte, mul_zero]
      exact zero_le
  set I' := ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          mergeRate L A C *
          (if mergeRate L A C / c2 ≤ ENNReal.ofReal ystar then
            (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / c1) ^ (m - 1) else 0)
          ∂percolationMeasure L β with hI'
  set T := ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (m - 1) *
          ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal))))
          ∂percolationMeasure L β with hTd
  have hint : ENNReal.ofReal (h / 4) * I' ≤ K * T := by
    rw [hI', hTd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ hKtop]
    exact lintegral_mono hpt
  have hKI : ENNReal.ofReal (h / 4) * I' ≤ K * I := hint.trans (by gcongr)
  have hAcard : ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) = (A.card : ℝ≥0∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    simp
  have ha0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hatop : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc2card : ENNReal.ofReal (G * χ * A.card) = c2 * (A.card : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul hGχ.le, ENNReal.ofReal_natCast]
  have hexp : (A.card : ℝ≥0∞) / c1 * (I' / (c2 * (A.card : ℝ≥0∞))) = I' * (c1⁻¹ * c2⁻¹) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc2) (Or.inl hc2')]
    calc (A.card : ℝ≥0∞) * c1⁻¹ * (I' * (c2⁻¹ * (A.card : ℝ≥0∞)⁻¹))
        = ((A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * (I' * (c1⁻¹ * c2⁻¹)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel ha0 hatop, one_mul]
  have hpowinv : (c1 ^ (m - 1))⁻¹ * c1⁻¹ = (c1 ^ m)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (pow_ne_zero _ hc1)) (Or.inl (ENNReal.pow_ne_top hc1')), ← pow_succ,
      Nat.sub_add_cancel hm1]
  rw [hAcard, hc2card, mul_assoc, hexp]
  calc ENNReal.ofReal (h / 4) * (I' * (c1⁻¹ * c2⁻¹))
      = (ENNReal.ofReal (h / 4) * I') * (c1⁻¹ * c2⁻¹) := by ring
    _ ≤ (K * I) * (c1⁻¹ * c2⁻¹) := by gcongr
    _ = (c2 * c2⁻¹) * (I * ((c1 ^ (m - 1))⁻¹ * c1⁻¹)) := by simp only [hKd]; ring
    _ = I * (c1 ^ m)⁻¹ := by rw [ENNReal.mul_inv_cancel hc2 hc2', one_mul, hpowinv]

theorem chi_mono_nn (L : ℕ) {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    chiReal L a ≤ chiReal L b := by
  rw [chiReal_coe, chiReal_coe]
  exact ENNReal.toReal_mono (susceptibility_lt_top hb).ne (susceptibility_mono L hab)

theorem small_threshold (ε Cw : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 < d → d < η →
      d ≤ 1 / 2 ∧ d ^ (ε / 2) ≤ 1 / 2 ∧ Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
  have h1 : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ 1 / 2 :=
    nhdsWithin_le_nhds (show ∀ᶠ d : ℝ in 𝓝 0, d ≤ 1 / 2 from
      (show ∀ᶠ d : ℝ in 𝓝 0, d < 1 / 2 from Iio_mem_nhds (by norm_num)).mono fun _ h => h.le)
  have h2 : ∀ᶠ d : ℝ in 𝓝[>] 0, d ^ (ε / 2) ≤ 1 / 2 := by
    have hcont : Tendsto (fun d : ℝ => d ^ (ε / 2)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (ε / 2) (Or.inr (by positivity))).tendsto
      simpa [Real.zero_rpow (by positivity : ε / 2 ≠ 0)] using this
    exact nhdsWithin_le_nhds ((hcont.eventually
      (show ∀ᶠ d : ℝ in 𝓝 0, d < 1 / 2 from Iio_mem_nhds (by norm_num))).mono fun _ h => le_of_lt h)
  have h3 : ∀ᶠ d : ℝ in 𝓝[>] 0, Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
    have hlim : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
      refine (this.congr' ?_).trans (by simp)
      filter_upwards with d
      simp only [Real.rpow_one, one_div, Real.log_inv]
      ring
    exact (hlim.eventually (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 2 from
      Iio_mem_nhds (by norm_num))).mono fun _ h => h.le
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and (h2.and h3))
  exact ⟨η, hη, fun d hd hdη => by
    have := hsub (show d ∈ Set.Ioo 0 η from ⟨hd, hdη⟩)
    exact ⟨this.1, this.2.1, this.2.2⟩⟩

end Auxiliary1007
end Z6
