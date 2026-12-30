module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
import Z6.Bridge.Law

/-!
# Tree-graph bounds, uniformly in a deleted set

`Z6.tree_graph_bounds`: the rooted tree-graph bound of `Z6.rooted_tree_graph_bound` with the edge
factors written as the full-space two-point function, for percolation off a finite set `U`, and
its three- and four-point forms.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary13

/-- The connection probability is the two-point function of the displacement. -/
theorem percolationMeasure_mem_cluster (L : ℕ) (β : ℝ≥0) (u v : Fin 6 → ℤ) :
    percolationMeasure L β {η | v ∈ cluster η u} = twoPoint L β (v - u) := by
  have hm : MeasurableSet {η : Bond → Bool | v ∈ cluster η u} :=
    (Bridge.measurable_cluster u) (measurableSet_mem v)
  rw [twoPoint, ← (measurePreserving_shiftConfig L β u).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have h := add_mem_cluster_shiftConfig_iff u ω 0 (v - u)
  rw [zero_add, sub_add_cancel] at h
  exact h

/-- Closing bonds only lowers connection events. -/
theorem closeAt_le (U : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : closeAt U ω ≤ ω := by
  classical
  intro e
  simp only [closeAt]
  split_ifs
  · exact Bool.false_le _
  · exact le_rfl

theorem mem_cluster_of_closeAt {U : Finset (Fin 6 → ℤ)} {ω : Bond → Bool} {x y : Fin 6 → ℤ}
    (h : y ∈ cluster (closeAt U ω) x) : y ∈ cluster ω x :=
  isUpperSet_connection x y (closeAt_le U ω) h

theorem twoPoint_sub_comm (L : ℕ) (β : ℝ≥0) (u v : Fin 6 → ℤ) :
    twoPoint L β (u - v) = twoPoint L β (v - u) := by
  rw [← neg_sub, twoPoint_neg]

/-- The parent of an edge, read off from a strict superset of least cardinality. -/
theorem parOf_eq_some {k : ℕ} {H : Finset (Finset (Fin k))} {A B : ↥H} (hAB : A.1 ⊂ B.1)
    (h : ∀ C ∈ H, A.1 ⊂ C → C.card ≤ B.1.card → C = B.1) : TreeGraph.parOf H A = some B := by
  cases hp : TreeGraph.parOf H A with
  | none => exact absurd hAB (TreeGraph.parOf_none hp B)
  | some B' =>
    obtain ⟨h1, h2⟩ := TreeGraph.parOf_some hp
    exact congrArg some (Subtype.ext (h B'.1 B'.2 h1 (h2 B hAB)))

theorem parOf_univ {k : ℕ} {H : Finset (Finset (Fin k))} (hU : Finset.univ ∈ H) :
    TreeGraph.parOf H ⟨Finset.univ, hU⟩ = none := by
  cases hp : TreeGraph.parOf H ⟨Finset.univ, hU⟩ with
  | none => rfl
  | some B => exact absurd (TreeGraph.parOf_some hp).1 fun h => h.2 (Finset.subset_univ _)

theorem prod_coe_dite {α : Type*} [DecidableEq α] {H : Finset α} (F : ↥H → ℝ≥0∞) :
    ∏ A : ↥H, F A = ∏ A ∈ H, if h : A ∈ H then F ⟨A, h⟩ else 1 := by
  rw [← Finset.prod_coe_sort H]
  exact Finset.prod_congr rfl fun A _ => by rw [dite_eq_left A.2]

/-! ### Two marks -/

theorem shape_two (H : ↥(binaryHierarchies 2)) :
    H.1 = {{0}, {1}, Finset.univ} := by
  have hsub : ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) ⊆ H.1 := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact TreeGraph.sing_mem H 0
    · exact TreeGraph.sing_mem H 1
    · exact TreeGraph.univ_mem H
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [TreeGraph.card_hier]; decide)).symm

theorem facts_two :
    ({0} : Finset (Fin 2)) ⊂ Finset.univ ∧
    (∀ C ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))), ({0} : Finset (Fin 2)) ⊂ C →
      C.card ≤ (Finset.univ : Finset (Fin 2)).card → C = Finset.univ) ∧
    ({1} : Finset (Fin 2)) ⊂ Finset.univ ∧
    (∀ C ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))), ({1} : Finset (Fin 2)) ⊂ C →
      C.card ≤ (Finset.univ : Finset (Fin 2)).card → C = Finset.univ) ∧
    ({0} : Finset (Fin 2)) ∉ ({{1}, Finset.univ} : Finset (Finset (Fin 2))) ∧
    ({1} : Finset (Fin 2)) ∉ ({Finset.univ} : Finset (Finset (Fin 2))) := by
  decide

theorem bound_two (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) (y : Fin 2 → Fin 6 → ℤ)
    (H : ↥(binaryHierarchies 2)) :
    ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = y i},
        ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim x zH.1) ≤
      ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y 0) * twoPoint L β (w - y 1) := by
  obtain ⟨H, hHm⟩ := H
  have hH := shape_two ⟨H, hHm⟩
  dsimp only at hH
  subst hH
  obtain ⟨f1, f2, f3, f4, n1, n2⟩ := facts_two
  have m0 : ({0} : Finset (Fin 2)) ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) := by
    simp
  have m1 : ({1} : Finset (Fin 2)) ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) := by
    simp
  have mU : (Finset.univ : Finset (Fin 2)) ∈
      ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) := by simp
  have p0 := parOf_eq_some (A := ⟨{0}, m0⟩) (B := ⟨Finset.univ, mU⟩) f1 f2
  have p1 := parOf_eq_some (A := ⟨{1}, m1⟩) (B := ⟨Finset.univ, mU⟩) f3 f4
  have pU := parOf_univ mU
  let e : {zH : ↥({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) → Fin 6 → ℤ //
      ∀ i, zH ⟨{i}, TreeGraph.sing_mem ⟨_, hHm⟩ i⟩ = y i} → Fin 6 → ℤ :=
    fun zH => zH.1 ⟨Finset.univ, mU⟩
  have he : Function.Injective e := by
    intro zH zH' h
    refine Subtype.ext (funext fun A => ?_)
    obtain ⟨A, hA⟩ := A
    have hA' := hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA'
    rcases hA' with rfl | rfl | rfl
    · exact (zH.2 0).trans (zH'.2 0).symm
    · exact (zH.2 1).trans (zH'.2 1).symm
    · exact h
  refine le_of_eq_of_le (tsum_congr fun zH => ?_)
    (tsum_comp_le_tsum_of_injective he
      fun w => twoPoint L β (w - x) * twoPoint L β (w - y 0) * twoPoint L β (w - y 1))
  rw [prod_coe_dite, Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_singleton,
    dite_eq_left m0, dite_eq_left m1, dite_eq_left mU, p0, p1, pU]
  simp only [Option.elim_some, Option.elim_none, e]
  rw [zH.2 0, zH.2 1, twoPoint_sub_comm L β (y 0), twoPoint_sub_comm L β (y 1)]
  ring

/-! ### Three marks -/

/-- The first mark below the internal edge of the `c`-th four-point shape. -/
def leafI : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The second mark below the internal edge of the `c`-th four-point shape. -/
def leafJ : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The mark attached to the root branch point in the `c`-th four-point shape. -/
def leafL : Fin 3 → Fin 3 := ![2, 1, 0]

theorem leaf_cases (c : Fin 3) :
    (leafI c = 0 ∧ leafJ c = 1 ∧ leafL c = 2) ∨ (leafI c = 0 ∧ leafJ c = 2 ∧ leafL c = 1) ∨
      (leafI c = 1 ∧ leafJ c = 2 ∧ leafL c = 0) := by
  fin_cases c <;> decide

theorem pairs_three (C : Finset (Fin 3)) (hne : C.Nonempty)
    (hC : C ∉ ({{0}, {1}, {2}, Finset.univ} : Finset (Finset (Fin 3)))) :
    C = {0, 1} ∨ C = {0, 2} ∨ C = {1, 2} := by
  revert C
  decide

theorem shape_three (H : ↥(binaryHierarchies 3)) : ∃ c : Fin 3,
    H.1 = {{leafI c, leafJ c}, {leafI c}, {leafJ c}, {leafL c}, Finset.univ} := by
  have hsub : ({{0}, {1}, {2}, Finset.univ} : Finset (Finset (Fin 3))) ⊆ H.1 := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact TreeGraph.sing_mem H 0
    · exact TreeGraph.sing_mem H 1
    · exact TreeGraph.sing_mem H 2
    · exact TreeGraph.univ_mem H
  have hcard : (H.1 \ {{0}, {1}, {2}, Finset.univ}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, TreeGraph.card_hier]
    decide
  obtain ⟨C, hC⟩ := Finset.card_eq_one.1 hcard
  have hCm : C ∈ H.1 \ {{0}, {1}, {2}, Finset.univ} := hC ▸ Finset.mem_singleton_self C
  obtain ⟨hCH, hCS⟩ := Finset.mem_sdiff.1 hCm
  have hne : C.Nonempty := (Finset.mem_filter.1 H.2).2.2.2.1 C hCH
  have hHeq : H.1 = insert C {{0}, {1}, {2}, Finset.univ} := by
    rw [← Finset.union_sdiff_of_subset hsub, hC, Finset.union_comm, ← Finset.insert_eq]
  rcases pairs_three C hne hCS with rfl | rfl | rfl
  · exact ⟨0, by rw [hHeq]; decide⟩
  · exact ⟨1, by rw [hHeq]; decide⟩
  · exact ⟨2, by rw [hHeq]; decide⟩

theorem facts_three (i j l : Fin 3)
    (h : (i = 0 ∧ j = 1 ∧ l = 2) ∨ (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 1 ∧ j = 2 ∧ l = 0)) :
    ({i} : Finset (Fin 3)) ⊂ {i, j} ∧
    (∀ C ∈ ({{i, j}, {i}, {j}, {l}, Finset.univ} : Finset (Finset (Fin 3))),
      ({i} : Finset (Fin 3)) ⊂ C → C.card ≤ ({i, j} : Finset (Fin 3)).card → C = {i, j}) ∧
    ({j} : Finset (Fin 3)) ⊂ {i, j} ∧
    (∀ C ∈ ({{i, j}, {i}, {j}, {l}, Finset.univ} : Finset (Finset (Fin 3))),
      ({j} : Finset (Fin 3)) ⊂ C → C.card ≤ ({i, j} : Finset (Fin 3)).card → C = {i, j}) ∧
    ({l} : Finset (Fin 3)) ⊂ Finset.univ ∧
    (∀ C ∈ ({{i, j}, {i}, {j}, {l}, Finset.univ} : Finset (Finset (Fin 3))),
      ({l} : Finset (Fin 3)) ⊂ C → C.card ≤ (Finset.univ : Finset (Fin 3)).card →
        C = Finset.univ) ∧
    ({i, j} : Finset (Fin 3)) ⊂ Finset.univ ∧
    (∀ C ∈ ({{i, j}, {i}, {j}, {l}, Finset.univ} : Finset (Finset (Fin 3))),
      ({i, j} : Finset (Fin 3)) ⊂ C → C.card ≤ (Finset.univ : Finset (Fin 3)).card →
        C = Finset.univ) ∧
    ({i, j} : Finset (Fin 3)) ∉ ({{i}, {j}, {l}, Finset.univ} : Finset (Finset (Fin 3))) ∧
    ({i} : Finset (Fin 3)) ∉ ({{j}, {l}, Finset.univ} : Finset (Finset (Fin 3))) ∧
    ({j} : Finset (Fin 3)) ∉ ({{l}, Finset.univ} : Finset (Finset (Fin 3))) ∧
    ({l} : Finset (Fin 3)) ∉ ({Finset.univ} : Finset (Finset (Fin 3))) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem bound_three (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) (y : Fin 3 → Fin 6 → ℤ) (i j l : Fin 3)
    (hijl : (i = 0 ∧ j = 1 ∧ l = 2) ∨ (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 1 ∧ j = 2 ∧ l = 0))
    (H : ↥(binaryHierarchies 3)) (hH : H.1 = {{i, j}, {i}, {j}, {l}, Finset.univ}) :
    ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ a, zH ⟨{a}, TreeGraph.sing_mem H a⟩ = y a},
        ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim x zH.1) ≤
      ∑' (a : Fin 6 → ℤ) (b : Fin 6 → ℤ), twoPoint L β (a - x) * twoPoint L β (a - y l) *
        twoPoint L β (b - a) * twoPoint L β (b - y i) * twoPoint L β (b - y j) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, n1, n2, n3, n4⟩ := facts_three i j l hijl
  rw [← hH] at f2 f4 f6 f8
  have mC : ({i, j} : Finset (Fin 3)) ∈ H.1 := by rw [hH]; simp
  have mi : ({i} : Finset (Fin 3)) ∈ H.1 := by rw [hH]; simp
  have mj : ({j} : Finset (Fin 3)) ∈ H.1 := by rw [hH]; simp
  have ml : ({l} : Finset (Fin 3)) ∈ H.1 := by rw [hH]; simp
  have mU : (Finset.univ : Finset (Fin 3)) ∈ H.1 := by rw [hH]; simp
  have pi := parOf_eq_some (A := ⟨{i}, mi⟩) (B := ⟨{i, j}, mC⟩) f1 f2
  have pj := parOf_eq_some (A := ⟨{j}, mj⟩) (B := ⟨{i, j}, mC⟩) f3 f4
  have pl := parOf_eq_some (A := ⟨{l}, ml⟩) (B := ⟨Finset.univ, mU⟩) f5 f6
  have pC := parOf_eq_some (A := ⟨{i, j}, mC⟩) (B := ⟨Finset.univ, mU⟩) f7 f8
  have pU := parOf_univ mU
  let e : {zH : ↥H.1 → Fin 6 → ℤ // ∀ a, zH ⟨{a}, TreeGraph.sing_mem H a⟩ = y a} →
      (Fin 6 → ℤ) × (Fin 6 → ℤ) :=
    fun zH => (zH.1 ⟨Finset.univ, mU⟩, zH.1 ⟨{i, j}, mC⟩)
  have he : Function.Injective e := by
    intro zH zH' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Subtype.ext (funext fun A => ?_)
    obtain ⟨A, hA⟩ := A
    have hA' := hA
    rw [hH] at hA'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA'
    rcases hA' with rfl | rfl | rfl | rfl | rfl
    · exact h2
    · exact (zH.2 i).trans (zH'.2 i).symm
    · exact (zH.2 j).trans (zH'.2 j).symm
    · exact (zH.2 l).trans (zH'.2 l).symm
    · exact h1
  refine le_of_eq_of_le (tsum_congr fun zH => ?_)
    ((tsum_comp_le_tsum_of_injective he fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      twoPoint L β (p.1 - x) * twoPoint L β (p.1 - y l) * twoPoint L β (p.2 - p.1) *
        twoPoint L β (p.2 - y i) * twoPoint L β (p.2 - y j)).trans_eq
        (tsum_prod (f := fun a b : Fin 6 → ℤ => twoPoint L β (a - x) * twoPoint L β (a - y l) *
          twoPoint L β (b - a) * twoPoint L β (b - y i) * twoPoint L β (b - y j))))
  rw [prod_coe_dite, Finset.prod_congr hH fun _ _ => rfl, Finset.prod_insert n1,
    Finset.prod_insert n2, Finset.prod_insert n3, Finset.prod_insert n4, Finset.prod_singleton,
    dite_eq_left mC, dite_eq_left mi, dite_eq_left mj, dite_eq_left ml, dite_eq_left mU,
    pi, pj, pl, pC, pU]
  simp only [Option.elim_some, Option.elim_none, e]
  rw [zH.2 i, zH.2 j, zH.2 l, twoPoint_sub_comm L β (y i), twoPoint_sub_comm L β (y j),
    twoPoint_sub_comm L β (y l)]
  ring

/-! ### Assembly -/

theorem tree_bound (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) {k : ℕ} (hk : 1 ≤ k)
    (r : Fin 6 → ℤ) (y : Fin k → Fin 6 → ℤ) :
    percolationMeasure L β {ω | ∀ i, y i ∈ cluster (closeAt U ω) r} ≤
      ∑' H : ↥(binaryHierarchies k),
        ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = y i},
          ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim r zH.1) := by
  have hsub : {ω | ∀ i, y i ∈ cluster (closeAt U ω) r} ⊆ {ω | ∀ i, y i ∈ cluster ω r} :=
    fun ω hω i => mem_cluster_of_closeAt (hω i)
  refine (measure_mono hsub).trans ((rooted_tree_graph_bound L β hk r y).trans (le_of_eq ?_))
  simp_rw [percolationMeasure_mem_cluster]

theorem three_point (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) (x y z : Fin 6 → ℤ) :
    percolationMeasure L β {ω | y ∈ cluster (closeAt U ω) x ∧ z ∈ cluster (closeAt U ω) x} ≤
      ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z) := by
  have hset : {ω | y ∈ cluster (closeAt U ω) x ∧ z ∈ cluster (closeAt U ω) x} =
      {ω | ∀ i, (![y, z] : Fin 2 → Fin 6 → ℤ) i ∈ cluster (closeAt U ω) x} := by
    ext ω
    simp [Fin.forall_fin_two]
  rw [hset]
  refine (tree_bound L β U (k := 2) (by norm_num) x ![y, z]).trans ?_
  have hinj : Function.Injective fun _ : ↥(binaryHierarchies 2) => () := fun H H' _ =>
    Subtype.ext ((shape_two H).trans (shape_two H').symm)
  calc _ ≤ ∑' _ : ↥(binaryHierarchies 2),
        ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z) :=
        tsum_le_tsum fun H => bound_two L β x ![y, z] H
    _ ≤ ∑' _ : Unit,
        ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z) :=
        tsum_comp_le_tsum_of_injective hinj fun _ =>
          ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z)
    _ = _ := by simp

theorem four_point (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) (x y₁ y₂ y₃ : Fin 6 → ℤ) :
    percolationMeasure L β {ω | y₁ ∈ cluster (closeAt U ω) x ∧ y₂ ∈ cluster (closeAt U ω) x ∧
        y₃ ∈ cluster (closeAt U ω) x} ≤
      ∑' (a : Fin 6 → ℤ) (b : Fin 6 → ℤ),
        (twoPoint L β (a - x) * twoPoint L β (a - y₃) * twoPoint L β (b - a) *
            twoPoint L β (b - y₁) * twoPoint L β (b - y₂) +
          twoPoint L β (a - x) * twoPoint L β (a - y₂) * twoPoint L β (b - a) *
            twoPoint L β (b - y₁) * twoPoint L β (b - y₃) +
          twoPoint L β (a - x) * twoPoint L β (a - y₁) * twoPoint L β (b - a) *
            twoPoint L β (b - y₂) * twoPoint L β (b - y₃)) := by
  set Y : Fin 3 → Fin 6 → ℤ := ![y₁, y₂, y₃] with hY
  have hset : {ω | y₁ ∈ cluster (closeAt U ω) x ∧ y₂ ∈ cluster (closeAt U ω) x ∧
        y₃ ∈ cluster (closeAt U ω) x} = {ω | ∀ i, Y i ∈ cluster (closeAt U ω) x} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [hset]
  refine (tree_bound L β U (k := 3) (by norm_num) x Y).trans ?_
  let cf : ↥(binaryHierarchies 3) → Fin 3 := fun H => (shape_three H).choose
  have hinj : Function.Injective cf := by
    intro H H' h
    have e1 := (shape_three H).choose_spec
    have e2 := (shape_three H').choose_spec
    simp only [cf] at h
    rw [h] at e1
    exact Subtype.ext (e1.trans e2.symm)
  let G : Fin 3 → ℝ≥0∞ := fun c => ∑' (a : Fin 6 → ℤ) (b : Fin 6 → ℤ),
    twoPoint L β (a - x) * twoPoint L β (a - Y (leafL c)) * twoPoint L β (b - a) *
      twoPoint L β (b - Y (leafI c)) * twoPoint L β (b - Y (leafJ c))
  calc _ ≤ ∑' H : ↥(binaryHierarchies 3), G (cf H) := tsum_le_tsum fun H =>
        bound_three L β x Y _ _ _ (leaf_cases (cf H)) H (shape_three H).choose_spec
    _ ≤ ∑' c, G c := tsum_comp_le_tsum_of_injective hinj G
    _ = G 0 + G 1 + G 2 := by rw [tsum_fintype, Fin.sum_univ_three]
    _ = _ := by
        simp only [tsum_add]
        rfl

end Auxiliary13

open UnitAddTorus Filter

/-- **Rooted tree-graph bounds, uniformly in a deleted set.** For every finite deleted set `U`
(percolation off `U`: every bond touching `U` closed, `closeAt U`), a root `r` and `k ≥ 1` marks
`y`, the probability that the `k + 1` points are connected off `U` is at most the sum over the
labelled trivalent shapes `H` (`binaryHierarchies k`, zero-length edges allowed) and the
branch-point positions `zH` of the product over the `2k - 1` edges of the full-space two-point
function `τ`. In particular `P^U(x, y, z connected) ≤ ∑_w τ(w - x) τ(w - y) τ(w - z)`, and the
four-point bound is the sum of the three shapes. No subcriticality is needed (BK holds at every
`β`). -/
theorem tree_graph_bounds (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) :
    (∀ {k : ℕ}, 1 ≤ k → ∀ (r : Fin 6 → ℤ) (y : Fin k → Fin 6 → ℤ),
      percolationMeasure L β {ω | ∀ i, y i ∈ cluster (closeAt U ω) r} ≤
        ∑' H : ↥(binaryHierarchies k),
          ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = y i},
            ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim r zH.1)) ∧
    (∀ x y z : Fin 6 → ℤ,
      percolationMeasure L β {ω | y ∈ cluster (closeAt U ω) x ∧ z ∈ cluster (closeAt U ω) x} ≤
        ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z)) ∧
    (∀ x y₁ y₂ y₃ : Fin 6 → ℤ,
      percolationMeasure L β {ω | y₁ ∈ cluster (closeAt U ω) x ∧ y₂ ∈ cluster (closeAt U ω) x ∧
          y₃ ∈ cluster (closeAt U ω) x} ≤
        ∑' (a : Fin 6 → ℤ) (b : Fin 6 → ℤ),
          (twoPoint L β (a - x) * twoPoint L β (a - y₃) * twoPoint L β (b - a) *
              twoPoint L β (b - y₁) * twoPoint L β (b - y₂) +
            twoPoint L β (a - x) * twoPoint L β (a - y₂) * twoPoint L β (b - a) *
              twoPoint L β (b - y₁) * twoPoint L β (b - y₃) +
            twoPoint L β (a - x) * twoPoint L β (a - y₁) * twoPoint L β (b - a) *
              twoPoint L β (b - y₂) * twoPoint L β (b - y₃))) := by
  exact ⟨fun hk r y => Auxiliary13.tree_bound L β U hk r y, Auxiliary13.three_point L β U,
    Auxiliary13.four_point L β U⟩

end Z6
