module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.TreeGraphBounds

/-! # Exterior cluster counts for future seed volume moments -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6.Auxiliary65

/-- The susceptibility ratio across the prescribed lookback. -/
theorem exp_lookback {d : ℝ} (hd : 0 < d) (n : ℕ) :
    Real.exp (-(10 * ((n : ℝ) + 1) * Real.log (1 / d))) = d ^ (10 * (n + 1)) := by
  rw [one_div, Real.log_inv]
  have he : -(10 * ((n : ℝ) + 1) * -Real.log d) =
      ((10 * (n + 1) : ℕ) : ℝ) * Real.log d := by push_cast; ring
  rw [he, Real.exp_nat_mul, Real.exp_log hd]

private abbrev Site := Fin 6 → ℤ

private theorem connectionWitness {ω : Bond → Bool} {x y : Site} (hy : y ∈ cluster ω x) :
    ∃ F : Finset Bond, (∀ e ∈ F, ω e = true) ∧
      (∀ η : Bond → Bool, (∀ e ∈ F, η e = true) → y ∈ cluster η x) ∧
      ∀ e ∈ F, ∀ v ∈ e.1, v ∈ cluster ω x := by
  classical
  induction hy with
  | refl =>
    exact ⟨∅, by simp, fun _ _ => Relation.ReflTransGen.refl, by simp⟩
  | @tail a b hxa hab ih =>
    obtain ⟨F, hF, hf, hc⟩ := ih
    obtain ⟨hne, hbond⟩ := hab
    let e : Bond := ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    refine ⟨insert e F, ?_, ?_, ?_⟩
    · exact (Finset.forall_mem_insert _ _ _).mpr ⟨hbond, hF⟩
    · intro η hh
      exact (hf η (fun d hd => hh d (Finset.mem_insert_of_mem hd))).tail
        ⟨hne, hh e (Finset.mem_insert_self _ _)⟩
    · intro d hd v hv
      rcases Finset.mem_insert.mp hd with rfl | hd
      · rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hxa
        · exact hxa.tail ⟨hne, hbond⟩
      · exact hc d hd v hv

/-- Marks in distinct components of a deleted configuration admit disjoint
connection witnesses in the full configuration. -/
theorem distinct_mark_groups_le {ι : Type*} [Fintype ι] (L : ℕ) (β : ℝ≥0)
    (cut : (Bond → Bool) → Bond → Bool) (hcut : ∀ ω, cut ω ≤ ω)
    (root : ι → Fin 6 → ℤ) (marks : ι → Finset (Fin 6 → ℤ)) :
    percolationMeasure L β {ω |
      (∀ i, ∀ v ∈ marks i, v ∈ cluster (cut ω) (root i)) ∧
      Function.Injective (fun i => cluster (cut ω) (root i))} ≤
      ∏ i, percolationMeasure L β {η | ∀ v ∈ marks i, v ∈ cluster η (root i)} := by
  classical
  let E := fun i => {η : Bond → Bool | ∀ v ∈ marks i, v ∈ cluster η (root i)}
  apply le_trans _ (percolationMeasure_disjointFamily_le L β (E := E)
    (fun i η ζ hηζ hm v hv => isUpperSet_connection _ _ hηζ (hm v hv)) Finset.univ)
  apply measure_mono
  rintro ω ⟨hm, hinj⟩
  have hw (i : ι) (v : marks i) := connectionWitness (hm i v v.property)
  choose F hopen hforce hcluster using hw
  let W := fun i => Finset.univ.biUnion (F i)
  refine ⟨W, ?_, ?_⟩
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hei
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hej
    obtain ⟨x, hx⟩ : ∃ x, x ∈ e.1 := Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) e.1
    exact hij (hinj ((cluster_eq_of_mem (hcluster i v e hv x hx)).symm.trans
      (cluster_eq_of_mem (hcluster j w e hw x hx))))
  · intro i _
    constructor
    · intro e he
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
      exact Bool.le_iff_imp.mp (hcut ω e) (hopen i v e hv)
    · intro η hη v hv
      exact hforce i ⟨v, hv⟩ η fun e he =>
        hη e (Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, he⟩)

private abbrev Config := Bond → Bool

private def boundaryAt (A : Finset Site) (x : Site) : Set Config :=
  {η | ∃ a ∈ A, ∃ h : a ≠ x, η ⟨s(a, x), Sym2.mk_isDiag_iff.not.mpr h⟩ = true}

private theorem boundary_upper (A : Finset Site) (x : Site) :
    IsUpperSet (boundaryAt A x) := by
  rintro η ζ hle ⟨a, ha, h, he⟩
  exact ⟨a, ha, h, Bool.le_iff_imp.mp (hle _) he⟩

private theorem distinct_boundary_le {ι : Type*} [Fintype ι] (L : ℕ) (β : ℝ≥0)
    (A : Finset Site) (x : ι → Site) (hx : Function.Injective x)
    (hout : ∀ i, x i ∉ A) :
    percolationMeasure L β {η | ∀ i, η ∈ boundaryAt A (x i)} ≤
      ∏ i, percolationMeasure L β (boundaryAt A (x i)) := by
  classical
  apply le_trans _ (percolationMeasure_disjointFamily_le L β
    (fun i => boundary_upper A (x i)) Finset.univ)
  apply measure_mono
  intro η hη
  choose a ha hne he using hη
  let e (i : ι) : Bond := ⟨s(a i,x i), Sym2.mk_isDiag_iff.not.mpr (hne i)⟩
  refine ⟨fun i => {e i}, ?_, ?_⟩
  · intro i _ j _ hij
    apply Finset.disjoint_singleton.mpr
    intro heq
    have hm : x i ∈ s(a j,x j) := by
      change x i ∈ (e j).val
      rw [← heq]
      exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hm with h | h
    · exact hout i (h ▸ ha j)
    · exact hij (hx h)
  · intro i _
    exact ⟨fun d hd => (Finset.mem_singleton.mp hd) ▸ he i,
      fun ζ hh => ⟨a i, ha i, hne i, hh (e i) (Finset.mem_singleton_self _)⟩⟩

private theorem marked_boundary_product {ι : Type*} [Fintype ι]
    (L : ℕ) (b c : ℝ≥0) (A : Finset Site) (x : ι → Site) (marks : ι → Finset Site) :
    ((percolationMeasure L c).prod (percolationMeasure L (c-b)))
      {q | (∀ i, ∀ v ∈ marks i, v ∈ cluster (closeAt A q.1) (x i)) ∧
        Function.Injective (fun i => cluster (closeAt A q.1) (x i)) ∧
        (∀ i, x i ∉ A) ∧ (∀ i, q.2 ∈ boundaryAt A (x i))} ≤
      ∏ i, percolationMeasure L (c-b) (boundaryAt A (x i)) *
        percolationMeasure L c {ω | ∀ v ∈ marks i, v ∈ cluster ω (x i)} := by
  classical
  by_cases h : Function.Injective x ∧ ∀ i, x i ∉ A
  · let E : Set Config := {ω | (∀ i, ∀ v ∈ marks i, v ∈ cluster (closeAt A ω) (x i)) ∧
        Function.Injective (fun i => cluster (closeAt A ω) (x i))}
    let B : Set Config := {η | ∀ i, η ∈ boundaryAt A (x i)}
    let D := {q : Config × Config | (∀ i, ∀ v ∈ marks i, v ∈ cluster (closeAt A q.1) (x i)) ∧
        Function.Injective (fun i => cluster (closeAt A q.1) (x i)) ∧
        (∀ i, x i ∉ A) ∧ (∀ i, q.2 ∈ boundaryAt A (x i))}
    have hsub : ((percolationMeasure L c).prod (percolationMeasure L (c-b))) D ≤ ((percolationMeasure L c).prod (percolationMeasure L (c-b))) (E ×ˢ B) :=
      measure_mono (fun _ hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2.2⟩ :
        D ⊆ E ×ˢ B)
    rw [Measure.prod_prod] at hsub
    rw [Finset.prod_mul_distrib, mul_comm]
    exact hsub.trans (mul_le_mul' (distinct_mark_groups_le _ _ _ (Auxiliary13.closeAt_le A) _ _)
      (distinct_boundary_le _ _ _ _ h.1 h.2))
  · have he : {q : Config × Config | (∀ i, ∀ v ∈ marks i, v ∈ cluster (closeAt A q.1) (x i)) ∧
        Function.Injective (fun i => cluster (closeAt A q.1) (x i)) ∧
        (∀ i, x i ∉ A) ∧ (∀ i, q.2 ∈ boundaryAt A (x i))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun q hq => h ⟨fun i j hij => hq.2.1 (congrArg _ hij), hq.2.2.1⟩
    rw [he, measure_empty]
    exact zero_le

private theorem exterior_reached {A : Finset Site} {ω η : Config} {a v : Site}
    (ha : a ∈ A) (hv : v ∈ cluster (seedConfig A ω η) a) :
    v ∈ A ∨ ∃ x ∉ A, η ∈ boundaryAt A x ∧ x ∈ cluster (closeAt A ω) v := by
  classical
  induction hv with
  | refl => exact Or.inl ha
  | @tail u v _ huv ih =>
    by_cases hv : v ∈ A
    · exact Or.inl hv
    right
    obtain ⟨hne, he⟩ := huv
    by_cases hu : u ∈ A
    · refine ⟨v, hv, ⟨u, hu, hne, ?_⟩, mem_cluster_self _ _⟩
      have ht : ∃ a ∈ A, a ∈ s(u,v) := ⟨u, hu, Sym2.mem_mk_left _ _⟩
      have hn : ¬∀ x ∈ s(u,v), x ∈ A := fun h => hv (h _ (Sym2.mem_mk_right _ _))
      simpa only [seedConfig, ht, ite_true, hn, ite_false] using he
    · obtain ⟨x, hx, hh, hc⟩ := ih.resolve_left hu
      have hn : ¬∃ a ∈ A, a ∈ s(u,v) := by
        rintro ⟨y, hy, h⟩
        rcases Sym2.mem_iff.mp h with rfl | rfl
        · exact hu hy
        · exact hv hy
      have hconn : v ∈ cluster (closeAt A ω) u :=
        Relation.ReflTransGen.single ⟨hne, by simpa only [closeAt, seedConfig, hn, ite_false] using he⟩
      exact ⟨x, hx, hh, (cluster_eq_of_mem hconn).symm ▸ hc⟩

private abbrev Partition (p : ℕ) :=
  (l : Fin (p+1)) × {f : Fin p → Fin l.val // Function.Surjective f}

private def blockMarks {p : ℕ} (P : Partition p) (y : Fin p → Site) (i : Fin P.1.val) :
    Finset Site := (Finset.univ.filter fun j => P.2.val j = i).image y

private noncomputable def exterior (A : Finset Site) (q : Config × Config) : Set Site :=
  (⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a) \ (A : Set Site)

private theorem group_exterior_marks {p : ℕ} (A : Finset Site) (q : Config × Config)
    (y : Fin p → Site) (hy : ∀ j, y j ∈ exterior A q) :
    ∃ (P : Partition p) (x : Fin P.1.val → Site),
      (∀ i, ∀ v ∈ blockMarks P y i, v ∈ cluster (closeAt A q.1) (x i)) ∧
      Function.Injective (fun i => cluster (closeAt A q.1) (x i)) ∧
      (∀ i, x i ∉ A) ∧ (∀ i, q.2 ∈ boundaryAt A (x i)) := by
  classical
  let C (j : Fin p) := cluster (closeAt A q.1) (y j)
  let D := Finset.univ.image C
  let e := Fintype.equivFinOfCardEq (α := D) (Fintype.card_coe D)
  let val (j : Fin p) : D := ⟨C j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hval : Function.Surjective val := by
    rintro ⟨c, hc⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
    exact ⟨j, Subtype.ext hj⟩
  let l : Fin (p+1) := ⟨D.card, by
    have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin p))) (f := C)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.lt_succ_iff] using h⟩
  let f := e ∘ val
  have hf : Function.Surjective f := e.surjective.comp hval
  let rep i := (hf i).choose
  have hrep i : f (rep i) = i := (hf i).choose_spec
  let P : Partition p := ⟨l, f, hf⟩
  have hb (i : Fin l.val) : ∃ x ∉ A, q.2 ∈ boundaryAt A x ∧ x ∈ C (rep i) := by
    obtain ⟨a, ha, hv⟩ := Set.mem_iUnion₂.mp (hy (rep i)).1
    exact (exterior_reached ha hv).resolve_left (hy (rep i)).2
  choose x hout hh hc using hb
  have heq (i : Fin l.val) : cluster (closeAt A q.1) (x i) = C (rep i) :=
    cluster_eq_of_mem (hc i)
  refine ⟨P, x, ?_, ?_, hout, hh⟩
  · intro i v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hij : f j = i := (Finset.mem_filter.mp hj).2
    have hC : C j = C (rep i) := congrArg Subtype.val (e.injective (hij.trans (hrep i).symm))
    rw [heq, ← hC]
    exact mem_cluster_self _ _
  · intro i j hij
    have hc' : val (rep i) = val (rep j) :=
      Subtype.ext ((heq i).symm.trans (hij.trans (heq j)))
    exact (hrep i).symm.trans ((congrArg e hc').trans (hrep j))

private theorem exterior_tuple_le {p : ℕ} (L : ℕ) (b c : ℝ≥0) (A : Finset Site)
    (y : Fin p → Site) :
    ((percolationMeasure L c).prod (percolationMeasure L (c-b))) {q | ∀ j, y j ∈ exterior A q} ≤
      ∑' (P : Partition p) (x : Fin P.1.val → Site), ∏ i,
        percolationMeasure L (c-b) (boundaryAt A (x i)) *
        percolationMeasure L c {ω | ∀ v ∈ blockMarks P y i, v ∈ cluster ω (x i)} := by
  classical
  let E (P : Partition p) (x : Fin P.1.val → Site) : Set (Config × Config) :=
    {q | (∀ i, ∀ v ∈ blockMarks P y i, v ∈ cluster (closeAt A q.1) (x i)) ∧
        Function.Injective (fun i => cluster (closeAt A q.1) (x i)) ∧
        (∀ i, x i ∉ A) ∧ (∀ i, q.2 ∈ boundaryAt A (x i))}
  have hsub : {q | ∀ j, y j ∈ exterior A q} ⊆ ⋃ P, ⋃ x, E P x := by
    intro q hq
    obtain ⟨P, x, hx⟩ := group_exterior_marks A q y hq
    exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨x, hx⟩⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun P => ?_))
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun x =>
    marked_boundary_product L b c A x (blockMarks P y))

private theorem moment_as_tuples {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (S : Ω → Set Site) (hm : ∀ v, MeasurableSet {ω | v ∈ S ω}) :
    (∫⁻ ω, ((S ω).encard : ℝ≥0∞) ^ Fintype.card ι ∂μ) =
      ∑' y : ι → Site, μ {ω | ∀ i, y i ∈ S ω} := by
  classical
  let e := Fintype.equivFin ι
  let reindex := Equiv.arrowCongr e (Equiv.refl Site)
  rw [← reindex.symm.tsum_eq]
  have henc (K : Set Site) : (K.encard : ℝ≥0∞) = ∑' x, K.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [← ENNReal.tsum_set_one, tsum_subtype K (fun _ => (1 : ℝ≥0∞))]
  let E (y : Fin (Fintype.card ι) → Site) := {ω | ∀ i, y i ∈ S ω}
  have hE (y) : MeasurableSet (E y) := by
    rw [show E y = ⋂ i, {ω | y i ∈ S ω} by ext; simp [E]]
    exact MeasurableSet.iInter fun i => hm _
  have hprod (y : Fin (Fintype.card ι) → Site) :
      (fun ω => ∏ i, (S ω).indicator (fun _ => (1 : ℝ≥0∞)) (y i)) = (E y).indicator (fun _ => 1) := by
    funext ω
    simp only [Set.indicator_apply, Finset.prod_boole, Finset.mem_univ, true_implies, E, Set.mem_ofPred_eq]
  simp_rw [henc, TreeGraph.tsum_pow_eq]
  conv_lhs => arg 2; ext ω; arg 1; ext y; rw [show _ = _ from congrFun (hprod y) ω]
  rw [lintegral_tsum fun y => (measurable_const.indicator (hE y)).aemeasurable]
  apply tsum_congr
  intro y
  refine (lintegral_indicator_one (μ := μ) (hE y)).trans ?_
  congr 1
  ext ω
  change (∀ j, y j ∈ S ω) ↔ ∀ i : ι, y (e i) ∈ S ω
  exact e.surjective.forall

private theorem tsum_boundaryAt_le (L : ℕ) (hL : 1 ≤ L) (δ : ℝ≥0) (A : Finset Site) :
    (∑' x, percolationMeasure L δ (boundaryAt A x)) ≤ A.card * (δ : ℝ≥0∞) := by
  classical
  let edge (a x : Site) : Set Config := {η | ∃ h : a ≠ x,
    η ⟨s(a,x), Sym2.mk_isDiag_iff.not.mpr h⟩ = true}
  have he (a x) : percolationMeasure L δ (edge a x) ≤ (δ : ℝ≥0∞) * ENNReal.ofReal (interaction L (x-a)) := by
    by_cases h : a = x
    · subst x
      simp [edge]
    let d : Bond := ⟨s(a,x), Sym2.mk_isDiag_iff.not.mpr h⟩
    have heq : edge a x = (fun η : Config => η d) ⁻¹' {true} := by ext; simp [edge, h, d]
    rw [heq, ← Measure.map_apply (measurable_pi_apply d) (measurableSet_singleton true),
      percolationMeasure, Measure.infinitePi_map_eval,
      ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        rfl (by simp), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := δ), ← ENNReal.ofReal_mul (NNReal.coe_nonneg δ)]
    apply ENNReal.ofReal_le_ofReal
    change 1 - Real.exp (-((δ : ℝ) * interaction L (x-a))) ≤ _
    linarith [Real.add_one_le_exp (-((δ : ℝ) * interaction L (x-a)))]
  have hs (a : Site) : (∑' x : Site, ENNReal.ofReal (interaction L (x-a))) = 1 := by
    trans ∑' v, ENNReal.ofReal (interaction L v)
    · exact (Equiv.subRight a).tsum_eq (fun v => ENNReal.ofReal (interaction L v))
    rw [
      ← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
      Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) (by omega),
      ENNReal.ofReal_one]
  calc
    _ ≤ ∑' x : Site, ∑' a : A, (δ : ℝ≥0∞) * ENNReal.ofReal (interaction L (x-a.val)) := by
      apply tsum_le_tsum
      intro x
      have hsub : boundaryAt A x ⊆ ⋃ a : A, edge a x := by
        rintro η ⟨a, ha, hh⟩
        exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hh⟩
      exact (measure_mono hsub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun a => he a x))
    _ = _ := by
      rw [tsum_comm]
      simp only [ENNReal.tsum_mul_left, hs, mul_one, tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

private theorem tsum_product_bound {ι α : Type*} [Fintype ι] {κ : ι → Type*}
    (r : α → ∀ i, κ i) (hr : Function.Injective r) (g : ∀ i, κ i → ℝ≥0∞) :
    (∑' a, ∏ i, g i (r a i)) ≤ ∏ i, ∑' u, g i u := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun D => ?_
  let B := fun i => D.image fun a => r a i
  have hsub : D.image r ⊆ Fintype.piFinset B := by
    rintro _ ha
    obtain ⟨a, hmem, rfl⟩ := Finset.mem_image.mp ha
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hmem
  calc
    _ = ∑ v ∈ D.image r, ∏ i, g i (v i) := (Finset.sum_image hr.injOn).symm
    _ ≤ ∑ v ∈ Fintype.piFinset B, ∏ i, g i (v i) := Finset.sum_le_sum_of_subset hsub
    _ = ∏ i, ∑ u ∈ B i, g i u := (Finset.prod_univ_sum B g).symm
    _ ≤ _ := Finset.prod_le_prod fun i _ => sum_le_tsum _

private abbrev Fiber {p : ℕ} (P : Partition p) (i : Fin P.1.val) :=
  {j : Fin p // P.2.val j = i}

private theorem block_sum {p : ℕ} (P : Partition p) (L : ℕ) (hL : 1 ≤ L)
    (b c : ℝ≥0) (A : Finset Site) :
    (∑' (y : Fin p → Site) (x : Fin P.1.val → Site), ∏ i,
        percolationMeasure L (c-b) (boundaryAt A (x i)) *
        percolationMeasure L c {ω | ∀ v ∈ blockMarks P y i, v ∈ cluster ω (x i)}) ≤
      ∏ i : Fin P.1.val, (A.card * ((c-b : ℝ≥0) : ℝ≥0∞)) *
        volumeMoment L c (Fintype.card (Fiber P i)) := by
  classical
  let r (q : (Fin p → Site) × (Fin P.1.val → Site)) (i : Fin P.1.val) :
      Site × (Fiber P i → Site) := (q.2 i, fun j => q.1 j.val)
  have hr : Function.Injective r := by
    intro a b hab
    apply Prod.ext
    · funext j
      exact congrArg (fun f => (f (P.2.val j)).2 ⟨j,rfl⟩) hab
    · funext i
      exact congrArg (fun f => (f i).1) hab
  let g (i : Fin P.1.val) (u : Site × (Fiber P i → Site)) :=
    percolationMeasure L (c-b) (boundaryAt A u.1) *
      percolationMeasure L c {ω | ∀ j, u.2 j ∈ cluster ω u.1}
  have hE (i : Fin P.1.val) (y : Fin p → Site) (x : Fin P.1.val → Site) :
      {ω | ∀ v ∈ blockMarks P y i, v ∈ cluster ω (x i)} =
        {ω | ∀ j : Fiber P i, y j.val ∈ cluster ω (x i)} := by
    ext ω
    simp [blockMarks, Fiber]
  simp_rw [hE]
  rw [← tsum_prod' (f := fun q => ∏ i, g i (r q i))]
  refine (tsum_product_bound r hr g).trans (Finset.prod_le_prod fun i _ => ?_)
  have hv (x : Site) : (∑' y : Fiber P i → Site,
      percolationMeasure L c {ω | ∀ j, y j ∈ cluster ω x}) = volumeMoment L c (Fintype.card (Fiber P i)) := by
    rw [← moment_as_tuples (percolationMeasure L c) (fun ω => cluster ω x)
      (fun v => (Bridge.measurable_cluster x) (measurableSet_mem v))]
    have ht := lintegral_cluster_add L c 0 x (fun K => (K.encard : ℝ≥0∞) ^ Fintype.card (Fiber P i))
    simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using ht
  simp only [g, tsum_prod', ENNReal.tsum_mul_left, hv, ENNReal.tsum_mul_right]
  exact mul_le_mul_left (tsum_boundaryAt_le L hL (c-b) A) _

private theorem measurable_exterior (A : Finset Site) (v : Site) :
    MeasurableSet {q | v ∈ exterior A q} := by
  classical
  have hm : Measurable (fun q : Config × Config => seedConfig A q.1 q.2) := by
    refine measurable_pi_iff.mpr fun e => ?_
    unfold seedConfig
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply e).comp measurable_snd
    · exact (measurable_pi_apply e).comp measurable_fst
  by_cases hv : v ∈ A
  · simp [exterior, hv]
  have he : {q | v ∈ exterior A q} = ⋃ a ∈ A, {q | v ∈ cluster (seedConfig A q.1 q.2) a} := by
    ext q
    simp [exterior, hv]
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
    ((Bridge.measurable_cluster a).comp hm) (measurableSet_mem v)

private theorem raw_exterior_moment (p L : ℕ) (hL : 1 ≤ L) (b c : ℝ≥0) (A : Finset Site) :
    (∫⁻ q, ((exterior A q).encard : ℝ≥0∞) ^ p
      ∂(percolationMeasure L c).prod (percolationMeasure L (c-b))) ≤
        ∑' P : Partition p, ∏ i : Fin P.1.val, (A.card * ((c-b : ℝ≥0) : ℝ≥0∞)) *
          volumeMoment L c (Fintype.card (Fiber P i)) := by
  classical
  have ht := moment_as_tuples (ι := Fin p)
    ((percolationMeasure L c).prod (percolationMeasure L (c-b))) (exterior A) (measurable_exterior A)
  rw [Fintype.card_fin] at ht
  rw [ht]
  refine (tsum_le_tsum (exterior_tuple_le L b c A)).trans ?_
  rw [tsum_comm]
  exact tsum_le_tsum fun P => block_sum P L hL b c A

private theorem raw_seed_moment (p L : ℕ) (hL : 1 ≤ L) (b c : ℝ≥0) (A : Finset Site) :
    (∫⁻ q : Config × Config, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a) : Set Site).encard : ℝ≥0∞) ^ p
      ∂(percolationMeasure L c).prod (percolationMeasure L (c-b))) ≤
      2 ^ p * ((A.card : ℝ≥0∞) ^ p + ∑' P : Partition p, ∏ i : Fin P.1.val,
        (A.card * ((c-b : ℝ≥0) : ℝ≥0∞)) * volumeMoment L c (Fintype.card (Fiber P i))) := by
  let μ := (percolationMeasure L c).prod (percolationMeasure L (c-b))
  let Y (q : Config × Config) := ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  have h (q) : ((Y q).encard : ℝ≥0∞) ≤ A.card + ((exterior A q).encard : ℝ≥0∞) := by
    have h' := Set.encard_le_encard_sdiff_add_encard (Y q) (A : Set Site)
    rw [add_comm, Set.encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  calc
    _ ≤ ∫⁻ q, 2 ^ p * ((A.card : ℝ≥0∞) ^ p + ((exterior A q).encard : ℝ≥0∞) ^ p) ∂μ := by
      apply lintegral_mono
      intro q
      refine (pow_le_pow_left' (h q) p).trans ?_
      simpa only [ENNReal.rpow_natCast] using
        ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (p := (p : ℝ)) (A.card : ℝ≥0∞)
          ((exterior A q).encard : ℝ≥0∞) (Nat.cast_nonneg p)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left measurable_const]
      simp only [lintegral_const, measure_univ, mul_one]
      gcongr
      exact raw_exterior_moment p L hL b c A

private theorem seed_moment_real (i L : ℕ) (hL : 1 ≤ L) (b c : ℝ≥0) (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (hA : A.Nonempty) :
    susceptibility L b / (susceptibility L c * A.card * ENNReal.ofReal (zetaReal L c) ^ i) *
      (∫⁻ q : Config × Config, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a) : Set Site).encard : ℝ≥0∞) ^ (i+1)
        ∂(percolationMeasure L c).prod (percolationMeasure L (c-b))) ≤
      ENNReal.ofReal ((chiReal L b / (chiReal L c * A.card * zetaReal L c ^ i)) *
        (2 ^ (i+1) * ((A.card : ℝ) ^ (i+1) +
          ∑ P : Partition (i+1), ∏ j : Fin P.1.val,
            (A.card * ((c : ℝ)-b)) * (volumeMoment L c (Fintype.card (Fiber P j))).toReal))) := by
  classical
  have hb := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hbc) hc
  have hc' : ENNReal.ofReal (c : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hz := zero_lt_one.trans_le (one_le_zetaReal hc')
  have hac : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hdiff : 0 ≤ (c : ℝ)-b := sub_nonneg.mpr (by exact_mod_cast hbc)
  have hcoef : ENNReal.ofReal (chiReal L b / (chiReal L c * A.card * zetaReal L c ^ i)) =
      susceptibility L b / (susceptibility L c * A.card * ENNReal.ofReal (zetaReal L c) ^ i) := by
    rw [ENNReal.ofReal_div_of_pos (mul_pos (mul_pos (chiReal_pos hc') hac) (pow_pos hz i)),
      ENNReal.ofReal_mul (mul_nonneg (chiReal_pos hc').le hac.le), ENNReal.ofReal_mul (chiReal_pos hc').le, ENNReal.ofReal_pow hz.le,
      ENNReal.ofReal_natCast, chiReal_coe, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne,
      ENNReal.ofReal_toReal (susceptibility_lt_top hc).ne]
  rw [ENNReal.ofReal_mul (by unfold chiReal; positivity), hcoef]
  apply mul_le_mul_right
  refine (raw_seed_moment (i+1) L hL b c A).trans_eq ?_
  rw [tsum_fintype, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  simp only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hac.le,
    ENNReal.ofReal_natCast]
  congr 2
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hac.le hdiff), ENNReal.ofReal_mul hac.le,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hc _).ne, ENNReal.ofReal_natCast,
    ← NNReal.coe_sub hbc, ENNReal.ofReal_coe_nnreal]

private theorem mark_counts {i : ℕ} (P : Partition (i+1)) :
    (∀ j, 1 ≤ Fintype.card (Fiber P j)) ∧
    (∑ j, Fintype.card (Fiber P j)) = i+1 ∧
    (∑ j, (Fintype.card (Fiber P j)-1)) = i+1-P.1.val := by
  classical
  have hpos j : 1 ≤ Fintype.card (Fiber P j) := by
    obtain ⟨x, hx⟩ := P.2.property j
    exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv P.2.val)
  simp only [Fintype.card_sigma, Fintype.card_fin] at hsum
  refine ⟨hpos, hsum, ?_⟩
  rw [Finset.sum_tsub_distrib _ (fun j _ => hpos j)]
  simpa [Fiber] using congrArg (fun n => n - P.1.val) hsum

private theorem normalized_product {i : ℕ} (P : Partition (i+1))
    {a ζ χ θ Δ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (hχ : 0 < χ) (hθ : 0 < θ)
    (m : ℕ → ℝ) :
    θ / (a * ζ ^ i) * (∏ j, (a * Δ * m (Fintype.card (Fiber P j)))) =
      (θ * χ * Δ) ^ P.1.val * (a / (θ * ζ)) ^ (P.1.val-1) *
        ∏ j, (m (Fintype.card (Fiber P j)) /
          (χ * ζ ^ (Fintype.card (Fiber P j)-1))) := by
  classical
  let l := P.1.val
  have hl : 0 < l := (P.2.val (0 : Fin (i+1))).isLt.trans_le' (Nat.zero_le _)
  have hle := P.1.isLt
  have h0 : l = (l-1)+1 := by omega
  have hi : i = (l-1) + (i+1-l) := by dsimp [l] at *; omega
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (mark_counts P).2.2]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change θ / (a * ζ ^ i) * ((a^l * Δ^l) * _) =
    (θ * χ * Δ)^l * (a / (θ * ζ))^(l-1) * (_ / (χ^l * ζ^(i+1-l)))
  conv_lhs => arg 1; rw [hi, pow_add]
  simp only [mul_pow, div_pow]
  have hpow (t : ℝ) : t^l = t^(l-1) * t := by conv_lhs => rw [h0, pow_succ]
  rw [hpow a, hpow θ]
  field_simp

private theorem lower_power {z : ℝ} (hz : 0 ≤ z) {j i : ℕ} (hji : j ≤ i) :
    z^j ≤ 1 + z^i := by
  rcases le_total z 1 with h | h
  · exact (pow_le_one₀ hz h).trans (le_add_of_nonneg_right (pow_nonneg hz _))
  · exact (pow_le_pow_right₀ h hji).trans (le_add_of_nonneg_left zero_le_one)

private theorem partition_bound {i : ℕ} (P : Partition (i+1)) {B Q Z θ S R : ℝ}
    (hB : 1 ≤ B) (hQ : 1 ≤ Q) (hZ : 0 ≤ Z) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hS : 0 ≤ S) (hSQ : S ≤ Q) (hR : 0 ≤ R) (hRB : R ≤ B * θ * Z)
    (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k)
    (hzk : ∀ k, 1 ≤ k → k ≤ i+1 → z k ≤ B * Q ^ (2*(k-1))) :
    S ^ P.1.val * R ^ (P.1.val-1) * (∏ j, z (Fintype.card (Fiber P j))) ≤
      Q * z (i+1) + B ^ (2*(i+1)) * θ * Q ^ (2*(i+1)) * (1 + Z^i) := by
  classical
  let l := P.1.val
  have hl : 0 < l := (P.2.val (0 : Fin (i+1))).isLt.trans_le' (Nat.zero_le _)
  have hlp : l ≤ i+1 := Nat.le_of_lt_succ P.1.isLt
  obtain ⟨hk, hsum, hminus⟩ := mark_counts P
  have hkmax (j) : Fintype.card (Fiber P j) ≤ i+1 := le_trans (Finset.single_le_sum (f := fun u => Fintype.card (Fiber P u)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hsum.le
  by_cases hl1 : l = 1
  · let j : Fin l := ⟨0, hl⟩
    have hu (u : Fin l) : u = j := Fin.ext (by have := u.isLt; dsimp [j]; omega)
    have heq : (∏ u, z (Fintype.card (Fiber P u))) = z (i+1) := by
      rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _) (fun u _ hn => (hn (hu u)).elim)]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun u _ hn => (hn (hu u)).elim)] at hsum
      rw [hsum]
    change _ ^ l * _ ^ (l-1) * _ ≤ _
    rw [heq, hl1]
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right hSQ (hz _)).trans (le_add_of_nonneg_right (by positivity))
  have hprod : (∏ j, z (Fintype.card (Fiber P j))) ≤ B^l * Q^(2*(i+1-l)) := by
    calc
      _ ≤ ∏ j, B * Q^(2*(Fintype.card (Fiber P j)-1)) :=
        Finset.prod_le_prod₀ (fun j _ => hz _) (fun j _ => hzk _ (hk j) (hkmax j))
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hminus]; simp [l]
  have hbound : S^l * R^(l-1) * (∏ j, z (Fintype.card (Fiber P j))) ≤
      Q^l * (B * θ * Z)^(l-1) * (B^l * Q^(2*(i+1-l))) := by
    gcongr
    exact Finset.prod_nonneg fun _ _ => hz _
  apply hbound.trans
  apply le_add_of_nonneg_left (mul_nonneg (by positivity) (hz _)) |>.trans'
  rw [mul_pow, mul_pow]
  calc
    _ = B^((l-1)+l) * θ^(l-1) * Q^(l+2*(i+1-l)) * Z^(l-1) := by simp only [pow_add]; ring
    _ ≤ _ := by
      gcongr
      · omega
      · simpa using pow_le_pow_of_le_one hθ hθ1 (show 1 ≤ l-1 by omega)
      · omega
      · exact lower_power hZ (by omega)

/-- Sum the exterior-cluster partitions and the contribution of vertices in
the seed, with a constant independent of the intensities and the seed. -/
theorem seed_estimate (i : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ) (_ : 1 ≤ L) (b c : ℝ≥0) (_ : b ≤ c)
      (_ : (c : ℝ≥0∞) < criticalIntensity L),
      let G := flowG L b
      let θ := chiReal L b / chiReal L c
      let z := fun k => (volumeMoment L c k).toReal / (chiReal L c * zetaReal L c ^ (k-1))
      0 < G → G ≤ B → θ ≤ 1 →
      chiReal L b * ((c : ℝ)-b) ≤ B/G →
      zetaReal L b ≤ B * θ^2 * zetaReal L c →
      (∀ k, 1 ≤ k → k ≤ i+1 → z k ≤ B * (B/G)^(2*(k-1))) →
      ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        susceptibility L b / (susceptibility L c * A.card * ENNReal.ofReal (zetaReal L c) ^ i) *
          (∫⁻ q : (Bond → Bool) × (Bond → Bool),
            (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a) : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (i+1)
            ∂(percolationMeasure L c).prod (percolationMeasure L (c-b))) ≤
          ENNReal.ofReal (C/G * z (i+1) + C*θ/G^(2*(i+1)) *
            (1 + (normalizedVolume L b (A : Set (Fin 6 → ℤ)))^i)) := by
  classical
  let N : ℝ := Fintype.card (Partition (i+1))
  let D : ℝ := 2^(i+1) * (1+N)
  let C := D * B^(2*(i+1)) * B^(2*(i+1))
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro L hL b c hbc hc G θ z hG hGB hθ1 hΔ hζratio hzk A hA
  let a : ℝ := A.card
  let ζ := zetaReal L c
  let ζs := zetaReal L b
  let χ := chiReal L c
  let Δ := (c : ℝ)-b
  let Q := B/G
  let Z := normalizedVolume L b (A : Set Site)
  have hb := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hbc) hc
  have hc' : ENNReal.ofReal (c : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < χ := chiReal_pos hc'
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal hc')
  have hζs : 0 < ζs := zero_lt_one.trans_le (one_le_zetaReal hb')
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hA.card_pos
  have hθ : 0 < θ := div_pos (chiReal_pos hb') hχ
  have hQ : 1 ≤ Q := (one_le_div hG).2 hGB
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (by exact_mod_cast hbc)
  have hZeq : Z = a/ζs := by simp [Z, a, ζs, normalizedVolume]
  have hZ : 0 ≤ Z := hZeq ▸ (div_pos ha hζs).le
  have hθχ : θ * χ = chiReal L b := div_mul_cancel₀ _ hχ.ne'
  have hR : a/(θ*ζ) ≤ B*θ*Z := by
    rw [hZeq, div_le_iff₀ (mul_pos hθ hζ)]
    calc
      a = (a/ζs)*ζs := (div_mul_cancel₀ _ hζs.ne').symm
      _ ≤ (a/ζs)*(B*θ^2*ζ) := by gcongr
      _ = _ := by ring
  have hz k : 0 ≤ z k := div_nonneg ENNReal.toReal_nonneg (mul_pos hχ (pow_pos hζ _)).le
  let fac := θ/(a*ζ^i)
  let bound := Q*z (i+1) + B^(2*(i+1))*θ*Q^(2*(i+1))*(1+Z^i)
  have part (P : Partition (i+1)) :
      fac * (∏ j, a * Δ * (volumeMoment L c (Fintype.card (Fiber P j))).toReal) ≤ bound := by
    rw [show fac = θ/(a*ζ^i) from rfl, normalized_product P ha hζ hχ hθ (fun k => (volumeMoment L c k).toReal)]
    exact partition_bound P hB hQ hZ hθ.le hθ1 (by positivity) (by rw [hθχ]; exact hΔ)
      (by positivity) hR z hz hzk
  have hAζ : a/ζ ≤ B*Z := by
    calc
      _ = θ*(a/(θ*ζ)) := by field_simp
      _ ≤ 1*(B*θ*Z) := by gcongr
      _ ≤ 1*(B*1*Z) := by gcongr
      _ = _ := by ring
  have seed : fac*a^(i+1) ≤ bound := by
    change _ ≤ _ + _
    apply le_add_of_nonneg_left (mul_nonneg (by positivity) (hz _)) |>.trans'
    calc
      _ = θ*(a/ζ)^i := by dsimp [fac]; rw [pow_succ, div_pow]; field_simp
      _ ≤ θ*(B*Z)^i := by gcongr
      _ = B^i*θ*Z^i := by rw [mul_pow]; ring
      _ ≤ B^(2*(i+1))*θ*(1+Z^i) := by gcongr <;> first | omega | linarith
      _ ≤ _ := by
        have hpow := one_le_pow₀ hQ (n := 2*(i+1))
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_mul_of_one_le_right (by positivity) hpow
  have hcoef : chiReal L b / (χ*a*ζ^i) = fac := by dsimp [fac, θ, χ]; ring
  refine (seed_moment_real i L hL b c hbc hc A hA).trans (ENNReal.ofReal_le_ofReal ?_)
  change chiReal L b / (χ*a*ζ^i) * (2^(i+1) * (a^(i+1) +
    ∑ P : Partition (i+1), ∏ j, a*Δ*(volumeMoment L c (Fintype.card (Fiber P j))).toReal)) ≤ _
  rw [hcoef, mul_left_comm fac, mul_add, Finset.mul_sum]
  calc
    _ ≤ 2^(i+1) * (bound + ∑ _P : Partition (i+1), bound) := by
      gcongr
      apply part
    _ = D*bound := by simp [D, N, nsmul_eq_mul]; ring
    _ = (D*B)/G * z (i+1) + C*θ/G^(2*(i+1))*(1+Z^i) := by
      dsimp [bound, Q, C]; rw [div_pow]; ring
    _ ≤ _ := by
      have h1 : B ≤ B^(2*(i+1)) := le_self_pow₀ hB (by omega)
      have h2 := one_le_pow₀ hB (n := 2*(i+1))
      have hC : D*B ≤ C := (mul_le_mul_of_nonneg_left h1 hD.le).trans
        (le_mul_of_one_le_right (by positivity) h2)
      gcongr

end Z6.Auxiliary65

end
