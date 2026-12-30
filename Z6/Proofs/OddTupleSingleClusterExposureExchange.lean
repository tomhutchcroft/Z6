module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-!
# Exchange of exposure order for an odd tuple and one cluster

Sum the finite-volume formula over connected internal bond patterns. Finite range then permits a
common finite volume for all the cluster tests.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

open Auxiliary78.Domain (cut)

private def tupleEvent {m : ℕ} (D : Set Site) (A : Fin m → Finset Site) (r : Fin m → Site) :
    Set Config :=
  {ω | ∀ j, cluster (cut D ω) (r j) = (A j : Set Site)}

private def internalEvent (A : Finset Site) (r : Site) : Set Config :=
  {ω | cluster (cut A ω) r = (A : Set Site)}

private noncomputable abbrev rate (L : ℕ) (A B : Finset Site) : ℝ :=
  (mergeRate L A B).toReal

private noncomputable def boundaryCost {m : ℕ} (L : ℕ) (D : Finset Site)
    (A : Fin m → Finset Site) : ℝ :=
  let U := Finset.univ.biUnion A
  (∑ j, ∑ k ∈ Finset.Ioi j, rate L (A j) (A k)) + rate L U (D \ U)

private theorem cluster_inside {D : Set Site} {A : Finset Site} (hA : (A : Set Site) ⊆ D)
    {ω : Config} {r : Site} (h : cluster (cut D ω) r = (A : Set Site)) :
    cluster (cut A ω) r = (A : Set Site) := by
  apply Set.Subset.antisymm
  · calc
      cluster (cut A ω) r ⊆ cluster (cut D ω) r := cluster_mono (by
        intro e
        unfold cut
        by_cases he : ∀ x ∈ e.1, x ∈ (A : Set Site)
        · rw [ite_eq_left he, ite_eq_left (fun x hx => hA (he x hx))]
        · rw [ite_eq_right he]
          exact Bool.false_le _) r
      _ = (A : Set Site) := h
  · intro y hy
    have hy' : y ∈ cluster (cut D ω) r := h.symm ▸ hy
    clear hy
    change Relation.ReflTransGen _ r y at hy' ⊢
    induction hy' with
    | refl => exact .refl
    | @tail a b hra hab ih =>
      obtain ⟨hne, hopen⟩ := hab
      have ha : a ∈ (A : Set Site) := h ▸ hra
      have hb : b ∈ (A : Set Site) := h ▸ (hra.tail ⟨hne, hopen⟩)
      have he : ∀ x ∈ s(a, b), x ∈ (A : Set Site) := by
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ha
        · exact hb
      have he' : ∀ x ∈ s(a, b), x ∈ D := fun x hx => hA (he x hx)
      exact ih.tail ⟨hne, by simpa only [cut, ite_eq_left he, ite_eq_left he'] using hopen⟩

private abbrev InsideBond (A : Finset Site) := {e : Bond // ∀ x ∈ e.1, x ∈ (A : Set Site)}

private instance (A : Finset Site) : Finite (InsideBond A) := by
  let f (p : A × A) : Sym2 Site := s((p.1 : Site), (p.2 : Site))
  let g (e : InsideBond A) : Set.range f := ⟨e.1.1, by
    obtain ⟨⟨e, _⟩, he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      exact ⟨(⟨x, he x (Sym2.mem_mk_left _ _)⟩, ⟨y, he y (Sym2.mem_mk_right _ _)⟩), rfl⟩⟩
  exact Finite.of_injective g fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun p : Set.range f => (p : Sym2 Site)) h))

private noncomputable def extendPattern {A : Finset Site} (σ : InsideBond A → Bool) :
    Config :=
  fun e => if he : ∀ x ∈ e.1, x ∈ (A : Set Site) then σ ⟨e, he⟩ else false

private def ConnectedPattern (A : Finset Site) (r : Site) :=
  {σ : InsideBond A → Bool // cluster (extendPattern σ) r = (A : Set Site)}

private instance (A : Finset Site) (r : Site) : Finite (ConnectedPattern A r) :=
  Subtype.finite

private def patternEvent {A : Finset Site} (σ : InsideBond A → Bool) : Set Config :=
  {ω | ∀ e : InsideBond A, ω e.1 = σ e}

private theorem measurable_patternEvent {A : Finset Site} (σ : InsideBond A → Bool) :
    MeasurableSet (patternEvent σ) := by
  rw [show patternEvent σ = ⋂ e : InsideBond A, {ω : Config | ω e.1 = σ e} by
    ext ω
    simp [patternEvent]]
  exact MeasurableSet.iInter fun e => measurableSet_eq_fun (measurable_pi_apply e.1)
    measurable_const

private theorem measurable_tupleEvent {m : ℕ} (D : Set Site) (A : Fin m → Finset Site)
    (r : Fin m → Site) : MeasurableSet (tupleEvent D A r) := by
  have hcut : Measurable (cut D) := by
    apply measurable_pi_iff.mpr
    intro e
    dsimp only [cut]
    split_ifs
    · exact measurable_pi_apply e
    · exact measurable_const
  rw [show tupleEvent D A r = ⋂ j, {ω : Config | cluster (cut D ω) (r j) = (A j : Set Site)} by
    ext ω
    simp [tupleEvent]]
  exact MeasurableSet.iInter fun j => (measurableSet_cluster_eq (r j) (A j)).preimage hcut

private theorem extend_eq_cut {A : Finset Site} {σ : InsideBond A → Bool} {ω : Config}
    (h : ω ∈ patternEvent σ) : extendPattern σ = cut A ω := by
  funext e
  by_cases he : ∀ x ∈ e.1, x ∈ (A : Set Site)
  · rw [extendPattern, cut, dite_eq_left he, ite_eq_left he]
    exact (h ⟨e, he⟩).symm
  · rw [extendPattern, cut, dite_eq_right he, ite_eq_right he]

private theorem pattern_eq_of_mem {A : Finset Site} {σ τ : InsideBond A → Bool} {ω : Config}
    (hσ : ω ∈ patternEvent σ) (hτ : ω ∈ patternEvent τ) : σ = τ :=
  funext fun e => (hσ e).symm.trans (hτ e)

private theorem internal_mass (μ : Measure Config) (A : Finset Site) (r : Site)
    [Fintype (ConnectedPattern A r)] :
    μ (internalEvent A r) = ∑ σ : ConnectedPattern A r, μ (patternEvent σ.1) := by
  have hset : internalEvent A r = ⋃ σ : ConnectedPattern A r, patternEvent σ.1 := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      let σ : InsideBond A → Bool := fun e => ω e.1
      have hm : ω ∈ patternEvent σ := fun _ => rfl
      exact ⟨⟨σ, (extend_eq_cut hm).symm ▸ h⟩, hm⟩
    · rintro ⟨σ, hσ⟩
      change cluster (cut A ω) r = (A : Set Site)
      rw [← extend_eq_cut hσ]
      exact σ.2
  rw [hset, measure_iUnion]
  · exact tsum_fintype _
  · intro σ τ hne
    exact Set.disjoint_left.mpr fun _ hσ hτ => hne (Subtype.ext (pattern_eq_of_mem hσ hτ))
  · intro σ
    exact measurable_patternEvent σ.1

private theorem cut_extend {A : Finset Site} (σ : InsideBond A → Bool) :
    cut A (extendPattern σ) = extendPattern σ := by
  funext e
  by_cases he : ∀ x ∈ e.1, x ∈ (A : Set Site)
  · rw [cut, ite_eq_left he]
  · rw [cut, ite_eq_right he, extendPattern, dite_eq_right he]

private theorem tuple_mass (L : ℕ) (β : ℝ≥0) {m : ℕ} (D : Finset Site)
    (A : Fin m → Finset Site) (r : Fin m → Site) (hA : ∀ j, (A j : Set Site) ⊆ D)
    (hformula : ∀ σ : ∀ j, ConnectedPattern (A j) (r j),
      percolationMeasure L β (tupleEvent D A r ∩ ⋂ j, patternEvent (σ j).1) =
        (∏ j, percolationMeasure L β (patternEvent (σ j).1)) *
          ENNReal.ofReal (Real.exp (-(β : ℝ) * boundaryCost L D A))) :
    percolationMeasure L β (tupleEvent D A r) =
      (∏ j, percolationMeasure L β (internalEvent (A j) (r j))) *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * boundaryCost L D A)) := by
  let (j : Fin m) : Fintype (ConnectedPattern (A j) (r j)) := Fintype.ofFinite _
  let pieces (σ : ∀ j, ConnectedPattern (A j) (r j)) :=
    tupleEvent D A r ∩ ⋂ j, patternEvent (σ j).1
  have hset : tupleEvent D A r = ⋃ σ, pieces σ := by
    ext ω
    simp only [Set.mem_iUnion, pieces, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    have hpat (j : Fin m) : ω ∈ patternEvent (fun e : InsideBond (A j) => ω e.1) :=
      fun _ => rfl
    refine ⟨fun j => ⟨fun e => ω e.1, ?_⟩, h, hpat⟩
    rw [extend_eq_cut (hpat j)]
    exact cluster_inside (hA j) (h j)
  have hmeas (σ : ∀ j, ConnectedPattern (A j) (r j)) : MeasurableSet (pieces σ) :=
    (measurable_tupleEvent D A r).inter (MeasurableSet.iInter fun j =>
      measurable_patternEvent (σ j).1)
  have hdisj : Pairwise (fun σ τ => Disjoint (pieces σ) (pieces τ)) := by
    intro σ τ hne
    apply Set.disjoint_left.mpr
    intro ω hσ hτ
    apply hne
    funext j
    exact Subtype.ext (pattern_eq_of_mem (Set.mem_iInter.mp hσ.2 j) (Set.mem_iInter.mp hτ.2 j))
  calc
    percolationMeasure L β (tupleEvent D A r) =
        ∑ σ, percolationMeasure L β (pieces σ) := by
      rw [hset, measure_iUnion hdisj hmeas, tsum_fintype]
    _ = _ := by
      simp_rw [pieces, hformula, internal_mass]
      rw [Fintype.prod_sum, Finset.sum_mul]

private theorem rate_finset (L : ℕ) (A B : Finset Site) :
    rate L A B = ∑ a ∈ A, ∑ b ∈ B, interaction L (b - a) := by
  change (mergeRate L (A : Set Site) (B : Set Site)).toReal = _
  rw [Auxiliary57.mergeRate_toReal_eq_tsum, tsum_fintype]
  calc
    _ = ∑ a : A, ∑ b ∈ B, interaction L (b - a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [tsum_fintype]
      exact Finset.sum_finset_coe (fun b => interaction L (b - a)) B
    _ = _ := Finset.sum_coe_sort A (fun a => ∑ b ∈ B, interaction L (b - a))

private theorem rate_union_left (L : ℕ) {A B : Finset Site} (C : Finset Site)
    (h : Disjoint A B) : rate L (A ∪ B) C = rate L A C + rate L B C := by
  simp only [rate_finset]
  exact Finset.sum_union h

private theorem rate_union_right (L : ℕ) (A : Finset Site) {B C : Finset Site}
    (h : Disjoint B C) : rate L A (B ∪ C) = rate L A B + rate L A C := by
  simp only [rate_finset, Finset.sum_union h, Finset.sum_add_distrib]

private theorem rate_biUnion_right {m : ℕ} (L : ℕ) (E : Finset Site)
    (O : Fin m → Finset Site) (hd : Pairwise (fun i j => Disjoint (O i) (O j))) :
    rate L E (Finset.univ.biUnion O) = ∑ j, rate L E (O j) := by
  simp only [rate_finset, Finset.sum_biUnion (fun i _ j _ hij => hd hij)]
  exact Finset.sum_comm

private theorem boundaryCost_cons {m : ℕ} (L : ℕ) (D E : Finset Site)
    (O : Fin m → Finset Site) :
    boundaryCost L D (Fin.cons E O) =
      (∑ j, rate L E (O j)) + (∑ j, ∑ k ∈ Finset.Ioi j, rate L (O j) (O k)) +
        rate L (E ∪ Finset.univ.biUnion O) (D \ (E ∪ Finset.univ.biUnion O)) := by
  have hU : Finset.univ.biUnion (Fin.cons E O) = E ∪ Finset.univ.biUnion O := by
    ext x
    simp [Finset.mem_biUnion, Fin.exists_fin_succ]
  simp only [boundaryCost, hU, Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ,
    Fin.cons_zero, Fin.cons_succ]

private theorem boundaryCost_single (L : ℕ) (D E : Finset Site) :
    boundaryCost L D (fun _ : Fin 1 => E) = rate L E (D \ E) := by
  simp [boundaryCost, rate]

private theorem exp_cost_add (β : ℝ≥0) (a b : ℝ) :
    ENNReal.ofReal (Real.exp (-(β : ℝ) * (a + b))) =
      ENNReal.ofReal (Real.exp (-(β : ℝ) * a)) *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * b)) := by
  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem finite_exchange (L : ℕ) (β : ℝ≥0)
    (h_mass : ∀ {m : ℕ} (D : Finset Site) (A : Fin m → Finset Site) (r : Fin m → Site),
      (∀ j, r j ∈ A j) → (∀ j, A j ⊆ D) →
      Pairwise (fun i j => Disjoint (A i) (A j)) →
      percolationMeasure L β (tupleEvent D A r) =
        (∏ j, percolationMeasure L β (internalEvent (A j) (r j))) *
          ENNReal.ofReal (Real.exp (-(β : ℝ) * boundaryCost L D A)))
    {m : ℕ} (D : Finset Site) (O : Fin m → Finset Site) (r : Fin m → Site)
    (E : Finset Site) (v : Site) (hr : ∀ j, r j ∈ O j) (hv : v ∈ E)
    (hO : ∀ j, O j ⊆ D) (hE : E ⊆ D) (hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hOE : ∀ j, Disjoint (O j) E) :
    let U := Finset.univ.biUnion O
    let even := fun S : Set Site => {ω | cluster (cut S ω) v = (E : Set Site)}
    let μ := percolationMeasure L β
    μ (tupleEvent D O r) * μ (even ((D \ U : Finset Site) : Set Site)) =
        μ (tupleEvent D O r ∩ even D) ∧
      μ (tupleEvent D O r ∩ even D) =
        μ (even D) * μ (tupleEvent ((D \ E : Finset Site) : Set Site) O r) := by
  intro U even μ
  let S := D \ (E ∪ U)
  have hdUE : Disjoint U E := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxE
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hOE j) hj hxE
  have hES : Disjoint E S := Finset.disjoint_left.mpr fun x hx hxS =>
    (Finset.mem_sdiff.mp hxS).2 (Finset.mem_union_left _ hx)
  have hUS : Disjoint U S := Finset.disjoint_left.mpr fun x hx hxS =>
    (Finset.mem_sdiff.mp hxS).2 (Finset.mem_union_right _ hx)
  have hDE : D \ E = U ∪ S := by
    ext x
    have hUD : x ∈ U → x ∈ D := by
      intro hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      exact hO j hj
    have hUD' : x ∈ U → x ∉ E := fun hx hxe => Finset.disjoint_left.mp hdUE hx hxe
    simp only [S, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hDU : D \ U = E ∪ S := by
    ext x
    have hxD : x ∈ E → x ∈ D := fun hx => hE hx
    have hxU : x ∈ E → x ∉ U := fun hx hxu => Finset.disjoint_left.mp hdUE hxu hx
    simp only [S, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hjoint : tupleEvent D O r ∩ even D = tupleEvent D (Fin.cons E O) (Fin.cons v r) := by
    ext ω
    simp [tupleEvent, even, Fin.forall_fin_succ, and_comm]
  have hsingle (V : Finset Site) (hV : E ⊆ V) :
      μ (even V) =
        μ (internalEvent E v) * ENNReal.ofReal (Real.exp (-(β : ℝ) * rate L E (V \ E))) := by
    rw [show even V = tupleEvent V (fun _ : Fin 1 => E) (fun _ => v) by
      ext ω
      simp [even, tupleEvent]]
    rw [h_mass V _ _ (fun _ => hv) (fun _ => hV) (fun i j hij => (hij (Subsingleton.elim i j)).elim)]
    simp only [μ, Fin.prod_univ_one, boundaryCost_single]
  have hJointMass := h_mass D (Fin.cons E O) (Fin.cons v r)
    (by simpa [Fin.forall_fin_succ] using And.intro hv hr)
    (by simpa [Fin.forall_fin_succ] using And.intro hE hO)
    (by
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => simpa using (hOE j).symm
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa using hOE i
        | succ j => simpa using hd (fun he => hij (congrArg Fin.succ he)))
  have hEdel : E ⊆ D \ U := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hE hx, fun hxu => Finset.disjoint_left.mp hdUE hxu hx⟩
  have hOdel (j : Fin m) : O j ⊆ D \ E := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hO j hx, fun hxe => Finset.disjoint_left.mp (hOE j) hx hxe⟩
  have hDUdel : (D \ U) \ E = S := by ext x; simp [S]; tauto
  have hDEdel : (D \ E) \ U = S := by ext x; simp [S]; tauto
  have hsymm : rate L U E = rate L E U := congrArg ENNReal.toReal (Auxiliary45.mergeRate_symm L U E)
  have hcost₁ : boundaryCost L D O + rate L E ((D \ U) \ E) =
      boundaryCost L D (Fin.cons E O) := by
    rw [boundaryCost_cons, ← rate_biUnion_right L E O hd]
    change _ = rate L E U + _ + rate L (E ∪ U) S
    rw [boundaryCost, hDUdel, hDU, rate_union_right L U hES, rate_union_left L S hdUE.symm,
      hsymm]
    abel
  have hcost₂ : rate L E (D \ E) + boundaryCost L (D \ E) O =
      boundaryCost L D (Fin.cons E O) := by
    rw [boundaryCost_cons, ← rate_biUnion_right L E O hd]
    change _ = rate L E U + _ + rate L (E ∪ U) S
    rw [boundaryCost, hDEdel, hDE, rate_union_right L E hUS, rate_union_left L S hdUE.symm]
    abel
  rw [hjoint]
  change percolationMeasure L β _ * percolationMeasure L β _ = _ ∧ _ = _
  rw [hJointMass]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rw [h_mass D O r hr hO hd, hsingle _ hEdel, ← hcost₁, exp_cost_add]
    ac_rfl
  · rw [hsingle _ hE, h_mass (D \ E) O r hr hOdel hd, ← hcost₂, exp_cost_add]
    ac_rfl

private theorem ae_open_positive_rate (L : ℕ) (β : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ e : Bond, ω e = true → 0 < bondRate L e := by
  apply ae_all_iff.mpr
  intro e
  by_cases he : 0 < bondRate L e
  · exact Eventually.of_forall fun _ _ => he
  · have hm : percolationMeasure L β {ω | ω e = true} = 0 := by
      rw [Auxiliary218.percolation_eval_true, Auxiliary218.bondRate_eq_zero he]
      simp
    exact (measure_eq_zero_iff_ae_notMem.mp hm).mono fun _ h ho => (h ho).elim

/-- A finite volume can retain every positive-rate bond touching a specified finite set. -/
private theorem finite_volume (L : ℕ) (D : Set Site) (T : Finset Site) (hT : (T : Set Site) ⊆ D) :
    ∃ V : Finset Site, T ⊆ V ∧ (V : Set Site) ⊆ D ∧
      ∀ e : Bond, 0 < bondRate L e → (∃ x ∈ e.1, x ∈ T) → ∀ x ∈ e.1, x ∈ D → x ∈ V := by
  have hB := Auxiliary218.finite_bonds L T.finite_toSet
  let B := hB.toFinset
  refine ⟨(T ∪ B.biUnion (fun e => e.1.toFinset)).filter (· ∈ D), ?_, ?_, ?_⟩
  · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hx, hT hx⟩
  · exact fun x hx => (Finset.mem_filter.mp hx).2
  · intro e he ht x hx hxD
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_), hxD⟩
    exact ⟨e, hB.mem_toFinset.mpr ⟨he, ht⟩, Sym2.mem_toFinset.mpr hx⟩

private theorem cluster_test_finite_volume (L : ℕ) {D : Set Site} {V T : Finset Site}
    (hV : (V : Set Site) ⊆ D)
    (hkeep : ∀ e : Bond, 0 < bondRate L e → (∃ x ∈ e.1, x ∈ T) →
      ∀ x ∈ e.1, x ∈ D → x ∈ V)
    (R A : Finset Site) (x : Site) (hx : x ∈ A) (hA : A ⊆ T)
    {ω : Config} (hω : ∀ e : Bond, ω e = true → 0 < bondRate L e) :
    cluster (cut (D \ (R : Set Site)) ω) x = (A : Set Site) ↔
      cluster (cut ((V \ R : Finset Site) : Set Site) ω) x = (A : Set Site) := by
  rw [Finset.coe_sdiff]
  apply Auxiliary59.cluster_eq_of_agree_touching A x hx
  intro e he
  by_cases hopen : ω e = true
  · have hinside : (∀ z ∈ e.1, z ∈ D \ (R : Set Site)) ↔
        (∀ z ∈ e.1, z ∈ (V : Set Site) \ (R : Set Site)) := by
      refine ⟨fun h z hz => ⟨?_, (h z hz).2⟩, fun h z hz => ⟨hV (h z hz).1, (h z hz).2⟩⟩
      obtain ⟨a, ha, hae⟩ := he
      exact hkeep e (hω e hopen) ⟨a, hae, hA ha⟩ z hz (h z hz).1
    rw [cut, cut, hinside]
  · have hfalse : ω e = false := Bool.eq_false_of_not_eq_true hopen
    simp [cut, hfalse]

set_option linter.unusedVariables false in
/-- The odd shape is a tuple of distinct specified clusters. The domain may be the whole lattice or a
deleted domain. -/
theorem odd_tuple_single_cluster_exposure_exchange_of_inputs
    (h_prescribed_clusters_probability_in_volume :
      ∀ (L : ℕ) (β : ℝ≥0)
        (D : Finset (Fin 6 → ℤ)) (m : ℕ) (A : Fin m → Finset (Fin 6 → ℤ))
        (r : Fin m → Fin 6 → ℤ) (σ : Fin m → Bond → Bool)
        (hr : ∀ j, r j ∈ A j) (hD : ∀ j, A j ⊆ D)
        (hd : Pairwise (fun i j => Disjoint (A i) (A j))),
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
    (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) {m : ℕ} (O : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (hr : ∀ i, r i ∈ O i) (hv : v ∈ E) (hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
    (hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hOE : ∀ i, Disjoint (O i) E) :
    let U := Finset.univ.biUnion O
    let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.1, x ∈ S then ω e else false
    let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
    let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
    let μ := percolationMeasure L β
    μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
      μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)) := by
  intro U config odd even μ
  have hmass {n : ℕ} (V : Finset Site) (A : Fin n → Finset Site) (q : Fin n → Site)
      (hq : ∀ j, q j ∈ A j) (hV : ∀ j, A j ⊆ V)
      (hAA : Pairwise (fun i j => Disjoint (A i) (A j))) :
      μ (tupleEvent V A q) = (∏ j, μ (internalEvent (A j) (q j))) *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * boundaryCost L V A)) := by
    refine tuple_mass L β V A q (fun j => Finset.coe_subset.mpr (hV j)) ?_
    intro σ
    have hC (j : Fin n) :
        cluster (cut (A j) (extendPattern (σ j).1)) (q j) = (A j : Set Site) := by
      rw [cut_extend]
      exact (σ j).2
    have hpattern (j : Fin n) :
        {ω : Config | ∀ e, (∀ x ∈ e.1, x ∈ A j) → ω e = extendPattern (σ j).1 e} =
          patternEvent (σ j).1 := by
      ext ω
      refine ⟨fun h e => ?_, fun h e he => ?_⟩
      · have h' := h e.1 e.2
        rwa [extendPattern, dite_eq_left e.2] at h'
      · rw [extendPattern, dite_eq_left (show ∀ x ∈ e.1, x ∈ (A j : Set Site) from he)]
        exact h ⟨e, he⟩
    have hp := h_prescribed_clusters_probability_in_volume L β V n A q
      (fun j => extendPattern (σ j).1) hq hV hAA hC
    dsimp only at hp
    simp_rw [hpattern] at hp
    have hatom : tupleEvent V A q ∩ ⋂ j, patternEvent (σ j).1 =
        {ω | ∀ j, cluster (cut V ω) (q j) = (A j : Set Site) ∧ ω ∈ patternEvent (σ j).1} := by
      ext ω
      simp only [tupleEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, forall_and]
    rw [hatom, boundaryCost]
    simp only [rate, Finset.coe_sdiff]
    exact hp
  let T := U ∪ E
  have hOU (j : Fin m) : O j ⊆ U := Finset.subset_biUnion_of_mem O (Finset.mem_univ j)
  have hUT : U ⊆ T := Finset.subset_union_left
  have hET : E ⊆ T := Finset.subset_union_right
  have hT : (T : Set Site) ⊆ D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxU | hxE
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hxU
      exact hO j hj
    · exact hE hxE
  obtain ⟨V, hTV, hVD, hkeep⟩ := finite_volume L D T hT
  have hOdd (R : Finset Site) :
      tupleEvent (D \ (R : Set Site)) O r =ᵐ[μ]
        tupleEvent ((V \ R : Finset Site) : Set Site) O r := by
    filter_upwards [ae_open_positive_rate L β] with ω hω
    simp only [tupleEvent, Set.mem_ofPred_eq]
    exact forall_congr' fun j =>
      cluster_test_finite_volume L hVD hkeep R (O j) (r j) (hr j) ((hOU j).trans hUT) hω
  have hEven (R : Finset Site) :
      even (D \ (R : Set Site)) =ᵐ[μ] even ((V \ R : Finset Site) : Set Site) := by
    filter_upwards [ae_open_positive_rate L β] with ω hω
    exact cluster_test_finite_volume L hVD hkeep R E v hv hET hω
  have hOddD : tupleEvent D O r =ᵐ[μ] tupleEvent V O r := by
    simpa only [Finset.coe_empty, Set.sdiff_empty, Finset.sdiff_empty] using hOdd ∅
  have hEvenD : even D =ᵐ[μ] even V := by
    simpa only [Finset.coe_empty, Set.sdiff_empty, Finset.sdiff_empty] using hEven ∅
  have hJoint : tupleEvent D O r ∩ even D =ᵐ[μ] tupleEvent V O r ∩ even V := by
    filter_upwards [hOddD, hEvenD] with ω ho he
    exact and_congr ho he
  change μ (tupleEvent D O r) * μ (even (D \ U)) = μ (tupleEvent D O r ∩ even D) ∧
    μ (tupleEvent D O r ∩ even D) = μ (even D) * μ (tupleEvent (D \ E) O r)
  rw [measure_congr hOddD, measure_congr (hEven U), measure_congr hJoint, measure_congr hEvenD,
    measure_congr (hOdd E)]
  exact finite_exchange L β hmass V O r E v hr hv
    (fun j => ((hOU j).trans hUT).trans hTV) (hET.trans hTV) hd hOE

end Z6

end
