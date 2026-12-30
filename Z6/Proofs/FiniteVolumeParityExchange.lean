module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-! # Finite-volume parity exchange -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary192

-- Finite rate identities from Z6.Proofs.EvenOverlapBoundaryFormula.
private theorem mergeRate_finset_as_ofReal (L : ℕ) (S B : Finset (Fin 6 → ℤ)) :
    mergeRate L S B = ENNReal.ofReal (∑ x ∈ B, attachWeight L S x) := by
  rw [Auxiliary49.mergeRate_finite_left]
  change (∑' x : B, ENNReal.ofReal (attachWeight L S x)) = _
  rw [Finset.tsum_subtype B (fun x => ENNReal.ofReal (attachWeight L S x))]
  exact (ENNReal.ofReal_sum_of_nonneg fun x _ => attachWeight_nonneg L S x).symm

private theorem mergeRate_finset_toReal (L : ℕ) (S B : Finset (Fin 6 → ℤ)) :
    (mergeRate L S B).toReal = ∑ x ∈ B, attachWeight L S x := by
  rw [mergeRate_finset_as_ofReal, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => attachWeight_nonneg L S x

private abbrev Site := Fin 6 → ℤ
private abbrev Shape := Finset Site
private abbrev Label := Shape × Finset Bond
private abbrev Cfg := Bond → Bool

private def inside (D : Set Site) (e : Bond) := ∀ x ∈ e.1, x ∈ D
private noncomputable def cut (D : Set Site) (ω : Cfg) : Cfg :=
  fun e => if ∀ x ∈ e.1, x ∈ D then ω e else false

private def atom (D : Set Site) (ω : Cfg) (x : Site) (a : Label) :=
  x ∈ D ∧ cluster (cut D ω) x = (a.1 : Set Site) ∧
    ∀ e, e ∈ a.2 ↔ (∀ y ∈ e.1, y ∈ a.1) ∧ cut D ω e = true

private theorem contained {D : Set Site} {ω : Cfg} {x : Site} {a : Label}
    (h : atom D ω x a) : (a.1 : Set Site) ⊆ D := by
  rw [← h.2.1]
  intro y hy
  unfold cluster at hy
  induction hy with
  | refl => exact h.1
  | @tail u v _ huv _ =>
    obtain ⟨hne, he⟩ := huv
    unfold cut at he
    split at he
    · rename_i hi
      exact hi v (by simp)
    · contradiction

private noncomputable def state (a : Label) : Cfg := fun e => decide (e ∈ a.2)

private theorem internal {ω : Cfg} {x : Site} {a : Label}
    (hc : cluster ω x = (a.1 : Set Site))
    (he : ∀ e, e ∈ a.2 ↔ (∀ y ∈ e.1, y ∈ a.1) ∧ ω e = true) :
    cluster (cut a.1 (state a)) x = (a.1 : Set Site) := by
  refine Eq.trans ?_ hc
  apply Set.Subset.antisymm
  · apply cluster_mono
    intro e
    simp only [Bool.le_iff_imp, cut, state]
    split
    · exact fun h => ((he e).mp (of_decide_eq_true h)).2
    · simp
  · intro y hy
    unfold cluster at hy
    induction hy with
    | refl => exact mem_cluster_self _ _
    | @tail u v hu huv ih =>
      have h1 : u ∈ a.1 := show u ∈ (a.1 : Set Site) from hc ▸ (show u ∈ cluster ω x from hu)
      have h2 : v ∈ a.1 := show v ∈ (a.1 : Set Site) from
        hc ▸ (show v ∈ cluster ω x from hu.tail huv)
      obtain ⟨hne, hop⟩ := huv
      refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
      simp [cut, state, he, h1, h2, hop, Sym2.mem_iff]

private theorem atom_iff {D : Shape} {x : Site} {a : Label}
    (hx : x ∈ a.1) (hd : a.1 ⊆ D)
    (hb : ∀ e ∈ a.2, inside a.1 e) (ω : Cfg) :
    atom D ω x a ↔ cluster (cut D ω) x = (a.1 : Set Site) ∧
      ∀ e, inside a.1 e → ω e = state a e := by
  have he (e : Bond) (hi : inside a.1 e) : cut D ω e = ω e :=
    ite_eq_left fun y hy => hd (hi y hy)
  constructor
  · intro h
    refine ⟨h.2.1, fun e hi => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [state, decide_eq_true_eq, h.2.2 e, he e hi]
    exact ⟨fun hω => ⟨hi, hω⟩, And.right⟩
  · rintro ⟨hc, hw⟩
    refine ⟨hd hx, hc, fun e => ?_⟩
    constructor
    · intro h
      exact ⟨hb e h, by rw [he e (hb e h), hw e (hb e h)]; simp [state, h]⟩
    · rintro ⟨hi, ho⟩
      rw [he e hi, hw e hi] at ho
      exact of_decide_eq_true ho

variable {n : ℕ} (idx : Finset (Fin n))

private def family (r : Fin n → Site) (q : Fin n → Label) (D : Set Site) : Set Cfg :=
  {ω | Set.InjOn (fun i => (q i).1) (idx : Set (Fin n)) ∧
    ∀ i ∈ idx, atom D ω (r i) (q i)}

private noncomputable def enum : Fin idx.card ≃ ↥idx := idx.equivFin.symm

private theorem union_eq (q : Fin n → Label) :
    Finset.univ.biUnion (fun j : Fin idx.card => (q (enum idx j)).1) = idx.biUnion (fun i => (q i).1) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, (enum idx j).property, hj⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨(enum idx).symm ⟨i, hi⟩, by simpa⟩

private theorem family_sub (r : Fin n → Site) (q : Fin n → Label) {D : Set Site} (h : (family idx r q D).Nonempty) :
    (↑(idx.biUnion fun i => (q i).1) : Set Site) ⊆ D := by
  obtain ⟨ω, _, hw⟩ := h
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  exact contained (hw i hi) hxi

private theorem pair_disjoint (r : Fin n → Site) (q : Fin n → Label) {D : Set Site} {ω : Cfg} (h : ω ∈ family idx r q D) :
    Pairwise (fun j k => Disjoint (q (enum idx j)).1 (q (enum idx k)).1) := by
  intro j k hjk
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hc (i : Fin idx.card) (hi : x ∈ (q (enum idx i)).1) :
      cluster (cut D ω) x = ((q (enum idx i)).1 : Set Site) := by
    have hh := (h.2 _ (enum idx i).property).2.1
    exact (cluster_eq_of_mem (hh.symm ▸ (show x ∈ ((q (enum idx i)).1 : Set Site) from hi))).trans hh
  exact hjk ((enum idx).injective (Subtype.ext (h.1 (enum idx j).property (enum idx k).property
    (Finset.coe_injective ((hc j hx).symm.trans (hc k hy))))))

private noncomputable def weight (β : ℝ≥0) (t : ℝ) :=
  ENNReal.ofReal (Real.exp (-(β : ℝ) * t))

private theorem weight_add (β : ℝ≥0) (x y : ℝ) :
    weight β (x + y) = weight β x * weight β y := by
  unfold weight
  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

section
variable (h_prescribed_clusters_probability_in_volume : ∀ (L : ℕ) (β : ℝ≥0)
    (D : Finset (Fin 6 → ℤ)) (m : ℕ) (A : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (σ : Fin m → Bond → Bool)
    (_hr : ∀ j, r j ∈ A j) (_hD : ∀ j, A j ⊆ D) (_hd : Pairwise (fun i j => Disjoint (A i) (A j))),
    let inside := fun (S : Finset (Fin 6 → ℤ)) (e : Bond) => ∀ x ∈ e.1, x ∈ S
    let restrict := fun S (ω : Bond → Bool) e => if inside S e then ω e else false
    let prescribed := fun j => {ω : Bond → Bool | ∀ e, inside (A j) e → ω e = σ j e}
    let μ := percolationMeasure L β
    let U := Finset.univ.biUnion A
    (∀ j, cluster (restrict (A j) (σ j)) (r j) = (A j : Set (Fin 6 → ℤ))) →
      μ {ω | ∀ j, cluster (restrict D ω) (r j) = (A j : Set (Fin 6 → ℤ)) ∧ ω ∈ prescribed j} =
        (∏ j, μ (prescribed j)) * ENNReal.ofReal (Real.exp (-(β : ℝ) *
          ((∑ j, ∑ k ∈ Finset.Ioi j, (mergeRate L (A j) (A k)).toReal) +
            (mergeRate L U (D \ U)).toReal))))

include h_prescribed_clusters_probability_in_volume

private theorem factor (L : ℕ) (β : ℝ≥0) (r : Fin n → Site) (q : Fin n → Label)
    {D₀ : Set Site} {ω : Cfg} (h : ω ∈ family idx r q D₀) :
    ∃ C : ℝ≥0∞, ∀ D : Shape, (idx.biUnion fun i => (q i).1) ⊆ D →
      let U := idx.biUnion fun i => (q i).1
      percolationMeasure L β (family idx r q D) =
        C * weight β (mergeRate L U (D \ U)).toReal := by
  let A := fun j => (q (enum idx j)).1
  let R := fun j => r (enum idx j)
  let σ := fun j => state (q (enum idx j))
  let P := fun j => {η : Cfg | ∀ e, inside (A j) e → η e = σ j e}
  have ha (j : Fin idx.card) := h.2 _ (enum idx j).property
  have hr (j) : R j ∈ A j := by
    change R j ∈ (A j : Set Site)
    rw [show (A j : Set Site) = cluster (cut D₀ ω) (R j) from (ha j).2.1.symm]
    exact mem_cluster_self _ _
  have hc (j) : cluster (cut (A j) (σ j)) (R j) = (A j : Set Site) :=
    internal (a := q (enum idx j)) (ha j).2.1 (ha j).2.2
  refine ⟨(∏ j, percolationMeasure L β (P j)) *
    weight β (∑ j, ∑ k ∈ Finset.Ioi j, (mergeRate L (A j) (A k)).toReal), ?_⟩
  intro D hD U
  have hd (j) : A j ⊆ D :=
    fun _ hx => hD (Finset.mem_biUnion.mpr ⟨_, (enum idx j).property, hx⟩)
  have heq : family idx r q D =
      {η : Cfg | ∀ j, cluster (cut D η) (R j) = (A j : Set Site) ∧ η ∈ P j} := by
    ext η
    have hh (j) := atom_iff (a := q (enum idx j)) (hr j) (hd j)
      (fun e he => (((ha j).2.2 e).mp he).1) η
    constructor
    · exact fun hη j => (hh j).mp (hη.2 _ (enum idx j).property)
    · intro hη
      refine ⟨h.1, fun i hi => ?_⟩
      let j := (enum idx).symm ⟨i, hi⟩
      simpa [j, R] using (hh j).mpr (hη j)
  have hp := h_prescribed_clusters_probability_in_volume L β D idx.card A R σ hr hd
    (pair_disjoint idx r q h) hc
  rw [heq, mul_assoc, ← weight_add, show U = Finset.univ.biUnion A from (union_eq idx q).symm]
  exact hp

private theorem delete_region (L : ℕ) (β : ℝ≥0) (r : Fin n → Site) (q : Fin n → Label)
    (V B : Shape) (hb : B ⊆ V) (hu : (idx.biUnion fun i => (q i).1) ⊆ V \ B) :
    percolationMeasure L β (family idx r q V) =
      percolationMeasure L β (family idx r q ((V : Set Site) \ B)) *
        weight β (mergeRate L (idx.biUnion fun i => (q i).1) B).toReal := by
  by_cases h : ∃ D : Set Site, (family idx r q D).Nonempty
  · obtain ⟨D, ω, hw⟩ := h
    obtain ⟨C, hf⟩ := factor idx h_prescribed_clusters_probability_in_volume L β r q hw
    let U := idx.biUnion fun i => (q i).1
    have hsub : B ⊆ V \ U := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hb hx, fun hxu => (Finset.mem_sdiff.mp (hu hxu)).2 hx⟩
    have hdiff : (V \ B) \ U = (V \ U) \ B := by
      ext x
      simp [and_assoc, and_left_comm, and_comm]
    rw [← Finset.coe_sdiff, hf V (hu.trans Finset.sdiff_subset), hf (V \ B) hu,
      mul_assoc, ← weight_add]
    simp only [← Finset.coe_sdiff]
    rw [hdiff, mergeRate_finset_toReal, mergeRate_finset_toReal, mergeRate_finset_toReal,
      Finset.sum_sdiff hsub]
  · have hempty (D : Set Site) : family idx r q D = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun hh => h ⟨D, hh⟩)
    simp [hempty]

end

private theorem singleton_family (r : Fin n → Site) (q : Fin n → Label) (i : Fin n)
    (D : Set Site) :
    family {i} r q D = {ω | atom D ω (r i) (q i)} := by
  ext ω
  simp [family, Set.injOn_singleton]

private theorem weight_sum (β : ℝ≥0) (f : Fin n → ℝ) :
    weight β (∑ i ∈ idx, f i) = ∏ i ∈ idx, weight β (f i) := by
  induction idx using Finset.induction_on with
  | empty => simp [weight]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, weight_add, ih]

private noncomputable def independent (μ : Measure Cfg) (r : Fin n → Site)
    (q : Fin n → Label) (D : Set Site) :=
  ∏ i ∈ idx, μ {ω | atom D ω (r i) (q i)}

private theorem independent_sub (μ : Measure Cfg) (r : Fin n → Site) (q : Fin n → Label)
    {D : Set Site} (h : independent idx μ r q D ≠ 0) :
    (↑(idx.biUnion fun i => (q i).1) : Set Site) ⊆ D := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨ω, hw⟩ := nonempty_of_measure_ne_zero (Finset.prod_ne_zero_iff.mp h i hi)
  exact contained hw hxi

private theorem support (μ : Measure Cfg) (r : Fin n → Site) (q : Fin n → Label)
    (odd : Finset (Fin n)) (V : Shape) :
    let E := idx.biUnion fun i => (q i).1
    let O := odd.biUnion fun i => (q i).1
    (independent idx μ r q V * μ (family odd r q ((V : Set Site) \ E)) ≠ 0 ∨
      μ (family odd r q V) * independent idx μ r q ((V : Set Site) \ O) ≠ 0) →
    E ⊆ V ∧ O ⊆ V ∧ Disjoint E O := by
  intro E O h
  rcases h with hi | hj
  · have he := independent_sub idx μ r q (left_ne_zero_of_mul hi)
    have ho := family_sub odd r q (nonempty_of_measure_ne_zero (right_ne_zero_of_mul hi))
    exact ⟨he, fun _ hx => (ho hx).1, Finset.disjoint_left.mpr fun _ hx hy => (ho hy).2 hx⟩
  · have ho := family_sub odd r q (nonempty_of_measure_ne_zero (left_ne_zero_of_mul hj))
    have he := independent_sub idx μ r q (right_ne_zero_of_mul hj)
    exact ⟨fun _ hx => (he hx).1, ho, Finset.disjoint_left.mpr fun _ hx hy => (he hx).2 hy⟩

private theorem cross_disjoint (g : ContactGraph) (A : Fin g.n → Shape)
    (h : Disjoint (g.evenUnion A) (g.oddUnion A)) (i j : Fin g.n)
    (hne : g.odd i ≠ g.odd j) : Disjoint (A i) (A j) := by
  have aux (a b : Fin g.n) (ha : g.odd a = false) (hb : g.odd b = true) :
      Disjoint (A a) (A b) :=
    h.mono (fun _ hx => Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha⟩, hx⟩) (fun _ hx => Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hx⟩)
  cases hi : g.odd i <;> cases hj : g.odd j
  · exact (hne (hi.trans hj.symm)).elim
  · exact aux i j hi hj
  · exact (aux j i hj hi).symm
  · exact (hne (hi.trans hj.symm)).elim

private theorem boundary_weight (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (A : Fin g.n → Shape) :
    (∏ i ∈ g.parityClass false, weight β (mergeRate L (A i) (g.oddUnion A)).toReal) =
      weight β (mergeRate L (g.oddUnion A) (g.evenUnion A)).toReal *
        weight β (sharedBoundary L g A) := by
  rw [← weight_sum, ← weight_add, Auxiliary45.mergeRate_symm, sharedBoundary,
    ENNReal.toReal_sum (fun i _ => by rw [mergeRate_finset_as_ofReal]; exact ENNReal.ofReal_ne_top),
    add_sub_cancel]

  rfl

end Auxiliary192

open Auxiliary192

/-- Other label constraints, contacts and marks multiply both sides by the same weight. The cluster
probability input gives the deletion formula. -/
theorem finite_volume_parity_exchange_of_inputs
    (h_prescribed_clusters_probability_in_volume : ∀ (L : ℕ) (β : ℝ≥0)
    (D : Finset (Fin 6 → ℤ)) (m : ℕ) (A : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (σ : Fin m → Bond → Bool)
    (_hr : ∀ j, r j ∈ A j) (_hD : ∀ j, A j ⊆ D) (_hd : Pairwise (fun i j => Disjoint (A i) (A j))),
    let inside := fun (S : Finset (Fin 6 → ℤ)) (e : Bond) => ∀ x ∈ e.1, x ∈ S
    let restrict := fun S (ω : Bond → Bool) e => if inside S e then ω e else false
    let prescribed := fun j => {ω : Bond → Bool | ∀ e, inside (A j) e → ω e = σ j e}
    let μ := percolationMeasure L β
    let U := Finset.univ.biUnion A
    (∀ j, cluster (restrict (A j) (σ j)) (r j) = (A j : Set (Fin 6 → ℤ))) →
      μ {ω | ∀ j, cluster (restrict D ω) (r j) = (A j : Set (Fin 6 → ℤ)) ∧ ω ∈ prescribed j} =
        (∏ j, μ (prescribed j)) * ENNReal.ofReal (Real.exp (-(β : ℝ) *
          ((∑ j, ∑ k ∈ Finset.Ioi j, (mergeRate L (A j) (A k)).toReal) +
            (mergeRate L U (D \ U)).toReal))))
    (h_even_overlap_boundary_formula : ∀ (L : ℕ) (g : ContactGraph)
    (A : Fin g.n → Finset (Fin 6 → ℤ)),
    let even := g.parityClass false
    let count := fun x => (even.filter fun i => x ∈ A i).card
    let excess := fun x => attachWeight L (g.oddUnion A) x * ((count x - 1 : ℕ) : ℝ)
    Summable excess ∧ sharedBoundary L g A = ∑' x, excess x ∧ 0 ≤ sharedBoundary L g A ∧
      sharedBoundary L g A ≤ ∑ j ∈ g.parityClass true, ∑ i ∈ even,
        ∑ i' ∈ even.filter (fun i' => i < i'), (mergeRate L (A j) (A i ∩ A i')).toReal)
    (L : ℕ) (β : ℝ≥0) (V : Finset (Fin 6 → ℤ))
    (g : ContactGraph) (r : Fin g.n → Fin 6 → ℤ) :
    let Tuple := Fin g.n → Finset (Fin 6 → ℤ) × Finset Bond
    let μ := percolationMeasure L β
    let event := fun (D : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (q : Tuple) (i : Fin g.n) =>
      let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
      r i ∈ D ∧ cluster σ (r i) = ((q i).1 : Set (Fin 6 → ℤ)) ∧
        ∀ e, e ∈ (q i).2 ↔ (∀ x ∈ e.1, x ∈ (q i).1) ∧ σ e = true
    let joint := fun D (q : Tuple) p => μ {ω |
      Set.InjOn (fun i => (q i).1) (g.parityClass p : Set (Fin g.n)) ∧
        ∀ i ∈ g.parityClass p, event D ω q i}
    let I := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
      (∏ i ∈ g.parityClass false, μ {ω | event D ω q i}) *
        joint (D \ g.evenUnion (fun i => (q i).1)) q true
    let J := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
      joint D q true * ∏ i ∈ g.parityClass false,
        μ {ω | event (D \ g.oddUnion (fun j => (q j).1)) ω q i}
    let tilt := fun q : Tuple => ENNReal.ofReal
      (Real.exp (-(β : ℝ) * sharedBoundary L g (fun i => (q i).1)))
    ∀ q, I V q = J V q * tilt q ∧
      ((∃ i j, g.odd i ≠ g.odd j ∧ ¬ Disjoint (q i).1 (q j).1) → I V q = 0 ∧ J V q = 0) := by
  have _ := h_even_overlap_boundary_formula
  intro Tuple μ event joint I J tilt q
  let A := fun i => (q i).1
  let E := g.evenUnion A
  let O := g.oddUnion A
  by_cases h : I V q ≠ 0 ∨ J V q ≠ 0
  · obtain ⟨he, ho, hd⟩ : E ⊆ V ∧ O ⊆ V ∧ Disjoint E O :=
      support (g.parityClass false) μ r q (g.parityClass true) V h
    refine ⟨?_, ?_⟩
    · have hodd : joint V q true = joint ((V : Set Site) \ E) q true *
          weight β (mergeRate L O E).toReal :=
        delete_region (g.parityClass true) h_prescribed_clusters_probability_in_volume
          L β r q V E he (fun _ hx => Finset.mem_sdiff.mpr
            ⟨ho hx, fun hy => Finset.disjoint_left.mp hd hy hx⟩)
      have heven (i) (hi : i ∈ g.parityClass false) :
          μ {ω | event V ω q i} = μ {ω | event ((V : Set Site) \ O) ω q i} *
            weight β (mergeRate L (A i) O).toReal := by
        have hsub : A i ⊆ V \ O := by
          intro x hx
          have hx' : x ∈ E := Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
          exact Finset.mem_sdiff.mpr ⟨he hx', Finset.disjoint_left.mp hd hx'⟩
        have hp := delete_region {i} h_prescribed_clusters_probability_in_volume L β r q V O ho
          (by simpa only [Finset.singleton_biUnion] using hsub)
        rw [singleton_family, singleton_family, Finset.singleton_biUnion] at hp
        exact hp
      unfold I J
      rw [Finset.prod_congr rfl heven, Finset.prod_mul_distrib, boundary_weight L β g A, hodd]
      change _ = _ * weight β (sharedBoundary L g A)
      ac_rfl
    · rintro ⟨i, j, hij, hbad⟩
      exact (hbad (cross_disjoint g A hd i j hij)).elim
  · push Not at h
    exact ⟨by rw [h.1, h.2, zero_mul], fun _ => h⟩

end Z6

end
