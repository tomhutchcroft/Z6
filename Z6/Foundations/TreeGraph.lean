module

public import Z6.Foundations.Rerooting
public import Z6.External.BK
public import Z6.Combinatorics.TreeWitnesses
public import Z6.Combinatorics.ShapeCount
public import Z6.Statements.BinaryHierarchies
public import Z6.Bridge.Critical
import Z6.Bridge.Moments
import PercLib.Percolation.Bond.FiniteSetCriterion
import PercLib.Percolation.Bond.Susceptibility
import Mathlib.Data.Fintype.Prod

/-! # Tree-graph bound for the volume moments -/

public section

open MeasureTheory
open scoped NNReal ENNReal

universe u

namespace Z6
namespace TreeGraph

/-- Summing a product of propagators along a forest. -/
theorem tsum_pi_tree_prod {S : Type*} [Countable S] (w : S → S → ℝ≥0∞) (c : ℝ≥0∞)
    (hw : ∀ u, ∑' x, w u x = c) (x0 : S) :
    ∀ (n : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ (m : ι → ℕ) (par : ι → Option ι), (∀ i j, par i = some j → m i < m j) →
      ∑' z : ι → S, ∏ i, w ((par i).elim x0 z) (z i) = c ^ n := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ hcard m par hpar
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    simp
  | succ n ih =>
    intro ι _ _ hcard m par hpar
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
    have hleaf : ∀ i, par i ≠ some a := fun i h => by
      have h1 := hpar i a h
      have h2 := ha i (Finset.mem_univ i)
      omega
    have hne : ∀ i j, par i = some j → j ≠ a := fun i j h hj => hleaf i (hj ▸ h)
    have hcard' : Fintype.card {x : ι // x ≠ a} = n := by
      rw [Fintype.card_subtype_compl, hcard]
      simp
    let par' : {x : ι // x ≠ a} → Option {x : ι // x ≠ a} := fun i =>
      (par i.1).pmap (fun j hj => (⟨j, hne i.1 j hj⟩ : {x : ι // x ≠ a})) (fun j hj => hj)
    have hpar' : ∀ i j, par' i = some j → (fun x : {x : ι // x ≠ a} => m x.1) i <
        (fun x : {x : ι // x ≠ a} => m x.1) j := by
      intro i j h
      obtain ⟨j', hj', -, rfl⟩ := Option.pmap_eq_some_iff.1 h
      exact hpar i.1 j' hj'
    have hIH := ih hcard' (fun x => m x.1) par' hpar'
    have hsplit : ∀ (x : S) (z' : {x : ι // x ≠ a} → S),
        ∏ i, w ((par i).elim x0 ((Equiv.piSplitAt a (fun _ => S)).symm (x, z'))) 
          ((Equiv.piSplitAt a (fun _ => S)).symm (x, z') i) =
        w ((par a).elim x0 ((Equiv.piSplitAt a (fun _ => S)).symm (x, z'))) x *
          ∏ i : {x : ι // x ≠ a}, w ((par' i).elim x0 z') (z' i) := by
      intro x z'
      have hza : (Equiv.piSplitAt a (fun _ => S)).symm (x, z') a = x := by
        simp [Equiv.piSplitAt_symm_apply]
      have hz : ∀ i : {x : ι // x ≠ a},
          (Equiv.piSplitAt a (fun _ => S)).symm (x, z') i.1 = z' i := fun i => by
        simp [Equiv.piSplitAt_symm_apply, i.2]
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ a, hza]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hz i]
      congr 1
      cases hp : par i.1 with
      | none => simp [par', hp]
      | some j =>
        have hpj : par' i = some ⟨j, hne i.1 j hp⟩ := by simp [par', hp]
        rw [hpj]
        exact hz ⟨j, hne i.1 j hp⟩
    have hpa : ∀ (x : S) (z' : {x : ι // x ≠ a} → S),
        (par a).elim x0 ((Equiv.piSplitAt a (fun _ => S)).symm (x, z')) =
          (par a).elim x0 ((Equiv.piSplitAt a (fun _ => S)).symm (x0, z')) := by
      intro x z'
      cases hp : par a with
      | none => rfl
      | some j =>
        have hj := hne a j hp
        simp [Equiv.piSplitAt_symm_apply, hj]
    rw [← (Equiv.tsum_eq (Equiv.piSplitAt a (fun _ => S)).symm _), tsum_prod', pow_succ']
    simp_rw [hsplit, hpa _ _]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, hw]
    rw [ENNReal.tsum_mul_left, hIH]

/-- The two-point function `τ(u, v) = P(v ∈ K_u)` as a measure of the event of connection. -/
theorem percolationMeasure_connect (L : ℕ) (β : ℝ≥0) (u v : Fin 6 → ℤ) :
    percolationMeasure L β {η | v ∈ cluster η u} =
      PercLib.Percolation.Bond.tau (PercLib.Percolation.Bond.intensityProfile
        (Bridge.boxKernel L) β) u v := by
  have hm : MeasurableSet {η : Bond → Bool | v ∈ cluster η u} :=
    (Bridge.measurable_cluster u) (measurableSet_mem v)
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig hm]
  unfold PercLib.Percolation.Bond.tau
  congr 1
  ext η
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, PercLib.Percolation.Bond.conn]
  rw [Bridge.cluster_toBondConfig]
  rfl

/-- Summing the two-point function over positions gives the susceptibility, from every root. -/
theorem tsum_percolationMeasure_connect (L : ℕ) (β : ℝ≥0) (u : Fin 6 → ℤ) :
    ∑' v, percolationMeasure L β {η | v ∈ cluster η u} = susceptibility L β := by
  simp_rw [percolationMeasure_connect]
  rw [← PercLib.Percolation.Bond.chi_eq_tsum_tau, Bridge.susceptibility_eq_chi]
  exact PercLib.Percolation.Bond.chi_eq_of_transitive _ (Bridge.boxKernel_transitive L) β u 0

theorem tsum_pow_eq {S : Type*} (f : S → ℝ≥0∞) :
    ∀ k : ℕ, (∑' x, f x) ^ k = ∑' y : Fin k → S, ∏ i, f (y i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, ← (Equiv.tsum_eq (Fin.consEquiv (fun _ : Fin (k + 1) => S)) _), tsum_prod']
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => tsum_congr fun y => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- `m_k` as the sum over `k`-tuples of sites of the probability that all lie in the cluster. -/
theorem volumeMoment_eq_tsum (L : ℕ) (β : ℝ≥0) (k : ℕ) :
    volumeMoment L β k =
      ∑' y : Fin k → (Fin 6 → ℤ), percolationMeasure L β {ω | ∀ i, y i ∈ cluster ω 0} := by
  classical
  have henc : ∀ K : Set (Fin 6 → ℤ),
      (K.encard : ℝ≥0∞) = ∑' x, K.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro K
    rw [← ENNReal.tsum_set_one, tsum_subtype K (fun _ => (1 : ℝ≥0∞))]
  have hmeas : ∀ y : Fin k → (Fin 6 → ℤ),
      MeasurableSet {ω : Bond → Bool | ∀ i, y i ∈ cluster ω 0} := fun y => by
    have : {ω : Bond → Bool | ∀ i, y i ∈ cluster ω 0} = ⋂ i, {ω | y i ∈ cluster ω 0} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i => (Bridge.measurable_cluster 0) (measurableSet_mem (y i))
  unfold volumeMoment
  simp_rw [henc, tsum_pow_eq]
  rw [lintegral_tsum fun y => ?_]
  · refine tsum_congr fun y => ?_
    have : ∀ ω, ∏ i, (cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) (y i) =
        {ω : Bond → Bool | ∀ i, y i ∈ cluster ω 0}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.prod_boole]
      simp
    simp_rw [this]
    exact lintegral_indicator_one (hmeas y)
  · have : (fun ω : Bond → Bool => ∏ i, (cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) (y i)) =
        {ω : Bond → Bool | ∀ i, y i ∈ cluster ω 0}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.prod_boole]
      simp
    rw [this]
    exact (measurable_const.indicator (hmeas y)).aemeasurable

/-- The parent edge of `A` in the hierarchy `H`: a member of `H` strictly containing `A` of
least cardinality, if there is one. -/
noncomputable def parOf {k : ℕ} (H : Finset (Finset (Fin k))) (A : ↥H) : Option ↥H :=
  open Classical in
  if hs : (Finset.univ.filter fun B : ↥H => A.1 ⊂ B.1).Nonempty then
    some (Finset.exists_min_image (Finset.univ.filter fun B : ↥H => A.1 ⊂ B.1) (fun B : ↥H => B.1.card) hs).choose
  else none

theorem parOf_some {k : ℕ} {H : Finset (Finset (Fin k))} {A B : ↥H} (h : parOf H A = some B) :
    A.1 ⊂ B.1 ∧ ∀ C : ↥H, A.1 ⊂ C.1 → B.1.card ≤ C.1.card := by
  classical
  unfold parOf at h
  split_ifs at h with hs
  rw [Option.some_inj] at h
  subst h
  obtain ⟨h1, h2⟩ := (Finset.exists_min_image (Finset.univ.filter fun B : ↥H => A.1 ⊂ B.1) (fun B : ↥H => B.1.card) hs).choose_spec
  refine ⟨(Finset.mem_filter.1 h1).2, fun C hC => h2 C ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC⟩

theorem parOf_none {k : ℕ} {H : Finset (Finset (Fin k))} {A : ↥H} (h : parOf H A = none) :
    ∀ C : ↥H, ¬ A.1 ⊂ C.1 := by
  classical
  unfold parOf at h
  split_ifs at h with hs
  intro C hC
  exact hs ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, hC⟩⟩

theorem sing_mem {k : ℕ} (H : ↥(binaryHierarchies k)) (i : Fin k) :
    ({i} : Finset (Fin k)) ∈ H.1 := (Finset.mem_filter.1 H.2).2.1 i

theorem univ_mem {k : ℕ} (H : ↥(binaryHierarchies k)) :
    (Finset.univ : Finset (Fin k)) ∈ H.1 := (Finset.mem_filter.1 H.2).2.2.1

theorem card_hier {k : ℕ} (H : ↥(binaryHierarchies k)) : H.1.card = 2 * k - 1 :=
  (Finset.mem_filter.1 H.2).2.2.2.2.2

def edgeEvent {k : ℕ} (r : Fin 6 → ℤ) (H : Finset (Finset (Fin k))) (zH : ↥H → Fin 6 → ℤ) (A : ↥H) :
    Set (Bond → Bool) :=
  {η | zH A ∈ cluster η ((parOf H A).elim r zH)}

theorem event_subset {k : ℕ} (hk : 1 ≤ k) (r : Fin 6 → ℤ) (y : Fin k → Fin 6 → ℤ) :
    {ω : Bond → Bool | ∀ i, y i ∈ cluster ω r} ⊆
      ⋃ H : ↥(binaryHierarchies k),
        ⋃ zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, sing_mem H i⟩ = y i},
          DisjointFamily (edgeEvent r H.1 zH.1) Finset.univ := by
  classical
  intro ω hω
  obtain ⟨H, hH, z, t, F, hz, ht, hpar, hF, hdisj⟩ := tree_witnesses hk hω
  have ttop : ∀ A : ↥H, t A.1 = (parOf H A).elim r (fun A : ↥H => z A.1) := by
    intro A
    cases hp : parOf H A with
    | none =>
      have : A.1 = Finset.univ := by
        by_contra hne
        exact parOf_none hp ⟨Finset.univ, (Finset.mem_filter.1 hH).2.2.1⟩
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hne⟩)
      simp [this, ht]
    | some B =>
      obtain ⟨h1, h2⟩ := parOf_some hp
      refine hpar A.1 A.2 B.1 B.2 h1 fun C hC ⟨hC1, hC2⟩ => ?_
      have h3 : B.1.card ≤ C.card := h2 ⟨C, hC⟩ hC1
      have := Finset.card_lt_card hC2
      omega
  simp only [Set.mem_iUnion]
  refine ⟨⟨H, hH⟩, ⟨fun A => z A.1, fun i => hz i⟩, fun A => F A.1, ?_, ?_⟩
  · intro a _ b _ hab
    exact hdisj a.1 a.2 b.1 b.2 fun h => hab (Subtype.ext h)
  · intro a _
    refine ⟨(hF a.1 a.2).1, fun η hη => ?_⟩
    have := (hF a.1 a.2).2 η hη
    rw [ttop a] at this
    exact this

theorem measure_event_le (L : ℕ) (β : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) (r : Fin 6 → ℤ) (y : Fin k → Fin 6 → ℤ) :
    percolationMeasure L β {ω | ∀ i, y i ∈ cluster ω r} ≤
      ∑' H : ↥(binaryHierarchies k),
        ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, sing_mem H i⟩ = y i},
          ∏ A : ↥H.1, percolationMeasure L β
            {η | zH.1 A ∈ cluster η ((parOf H.1 A).elim r zH.1)} := by
  calc _ ≤ percolationMeasure L β (⋃ H : ↥(binaryHierarchies k),
        ⋃ zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, sing_mem H i⟩ = y i},
          DisjointFamily (edgeEvent r H.1 zH.1) Finset.univ) := measure_mono (event_subset hk r y)
    _ ≤ ∑' H : ↥(binaryHierarchies k), percolationMeasure L β
        (⋃ zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, sing_mem H i⟩ = y i},
          DisjointFamily (edgeEvent r H.1 zH.1) Finset.univ) := measure_iUnion_le _
    _ ≤ _ := by
      refine tsum_le_tsum fun H => (measure_iUnion_le _).trans ?_
      refine tsum_le_tsum fun zH => ?_
      exact percolationMeasure_disjointFamily_le L β
        (fun A => isUpperSet_connection _ _) Finset.univ

theorem tsum_tsum_subtype {k : ℕ} (H : ↥(binaryHierarchies k))
    (g : (↥H.1 → Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' y : Fin k → Fin 6 → ℤ,
      ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, sing_mem H i⟩ = y i}, g zH.1 =
        ∑' zH, g zH := by
  classical
  have h1 : ∀ y : Fin k → Fin 6 → ℤ,
      ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, sing_mem H i⟩ = y i}, g zH.1 =
        ∑' zH, if ∀ i, zH ⟨{i}, sing_mem H i⟩ = y i then g zH else 0 := fun y => by
    refine (tsum_subtype {zH : ↥H.1 → Fin 6 → ℤ | ∀ i, zH ⟨{i}, sing_mem H i⟩ = y i} g).trans
      (tsum_congr fun zH => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun zH => ?_
  rw [tsum_eq_single (fun i => zH ⟨{i}, sing_mem H i⟩)]
  · simp
  · intro y hy
    exact ite_eq_right_iff.2 fun h => absurd (funext fun i => (h i).symm) hy

end TreeGraph

/-- The three-point case is `k = 2` and the four-point case `k = 3` (3 shapes). The explicit
unlabelled forms are not stated here; the uniformity in a deleted set is not proved here. -/
theorem rooted_tree_graph_bound (L : ℕ) (β : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) (r : Fin 6 → ℤ)
    (y : Fin k → Fin 6 → ℤ) :
    percolationMeasure L β {ω | ∀ i, y i ∈ cluster ω r} ≤
      ∑' H : ↥(binaryHierarchies k),
        ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = y i},
          ∏ A : ↥H.1, percolationMeasure L β
            {η | zH.1 A ∈ cluster η ((TreeGraph.parOf H.1 A).elim r zH.1)} :=
  TreeGraph.measure_event_le L β hk r y

/-- **Tree-graph bound for the volume moments.** For every `k ≥ 1`, every `L` and every intensity `β`,
`m_k = 𝔼|K|^k ≤ (2k-3)!! χ^(2k-1)` in `ℝ≥0∞`.

The `k`-th moment is the sum over `k`-tuples of marks of the probability that all marks lie in the
cluster of the origin.  Each such event is contained in the union, over the `(2k-3)!!` trivalent
shapes and the positions of the branch points, of the disjoint occurrence of the `2k-1` edge
connections (`Z6.tree_witnesses`); BK (`Z6.percolationMeasure_disjointFamily_le`) bounds its
probability by the product of the two-point functions, and summing the positions along the tree
gives a factor `χ` per edge (translation invariance). -/
theorem volumeMoment_le_tree (L : ℕ) (β : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    volumeMoment L β k ≤
      ((Nat.doubleFactorial (2 * k - 3) : ℕ) : ℝ≥0∞) * susceptibility L β ^ (2 * k - 1) := by
  classical
  have htree : ∀ H : ↥(binaryHierarchies k),
      ∑' zH : ↥H.1 → Fin 6 → ℤ, ∏ A : ↥H.1, percolationMeasure L β
        {η | zH A ∈ cluster η ((TreeGraph.parOf H.1 A).elim 0 zH)} =
          susceptibility L β ^ (2 * k - 1) := fun H =>
    TreeGraph.tsum_pi_tree_prod (fun u v => percolationMeasure L β {η | v ∈ cluster η u})
      (susceptibility L β) (TreeGraph.tsum_percolationMeasure_connect L β) 0 (2 * k - 1)
      (by rw [Fintype.card_coe]; exact TreeGraph.card_hier H) (fun A => A.1.card)
      (TreeGraph.parOf H.1) fun i j h => Finset.card_lt_card (TreeGraph.parOf_some h).1
  calc volumeMoment L β k
      = ∑' y : Fin k → Fin 6 → ℤ, percolationMeasure L β {ω | ∀ i, y i ∈ cluster ω 0} :=
        TreeGraph.volumeMoment_eq_tsum L β k
    _ ≤ ∑' y : Fin k → Fin 6 → ℤ, ∑' H : ↥(binaryHierarchies k),
        ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = y i},
          ∏ A : ↥H.1, percolationMeasure L β
            {η | zH.1 A ∈ cluster η ((TreeGraph.parOf H.1 A).elim 0 zH.1)} :=
        tsum_le_tsum fun y => TreeGraph.measure_event_le L β hk 0 y
    _ = ∑' H : ↥(binaryHierarchies k), ∑' y : Fin k → Fin 6 → ℤ,
        ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = y i},
          ∏ A : ↥H.1, percolationMeasure L β
            {η | zH.1 A ∈ cluster η ((TreeGraph.parOf H.1 A).elim 0 zH.1)} := tsum_comm
    _ = ∑' H : ↥(binaryHierarchies k), susceptibility L β ^ (2 * k - 1) := by
        refine tsum_congr fun H => ?_
        rw [TreeGraph.tsum_tsum_subtype H
          (fun zH => ∏ A : ↥H.1, percolationMeasure L β
            {η | zH A ∈ cluster η ((TreeGraph.parOf H.1 A).elim 0 zH)})]
        exact htree H
    _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          card_binaryHierarchies hk, nsmul_eq_mul]

end Z6
