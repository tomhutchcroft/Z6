module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Combinatorics.TreeWitnesses
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Evolution.DeficitPositivityAux

/-! # Last-visit pair deletion bound: auxiliary lemmas -/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

@[expose] public section

namespace Z6
namespace Auxiliary227

open TreeWitnesses

theorem closeAt_anti {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (ω : Bond → Bool) :
    closeAt V ω ≤ closeAt U ω := by
  classical
  intro e
  by_cases h2 : ∃ a ∈ U, a ∈ e.1
  · have h1 : ∃ a ∈ V, a ∈ e.1 := by obtain ⟨a, ha, hae⟩ := h2; exact ⟨a, h ha, hae⟩
    simp only [closeAt, h1, h2, ite_true]
    exact le_rfl
  · by_cases h1 : ∃ a ∈ V, a ∈ e.1
    · simp only [closeAt, h1, h2, ite_true, ite_false]
      exact Bool.false_le _
    · simp only [closeAt, h1, h2, ite_false]
      exact le_rfl

/-- Deleting more sites shrinks the cluster. -/
theorem clusterOff_mono {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (ω : Bond → Bool)
    (x : Fin 6 → ℤ) : clusterOff V ω x ⊆ clusterOff U ω x := by
  intro y hy
  obtain ⟨hxV, hy⟩ := hy
  exact ⟨fun hx => hxV (h hx), cluster_mono (closeAt_anti h ω) x hy⟩

theorem not_mem_of_mem_cluster_closeAt' {A : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    {x y : Fin 6 → ℤ} (hx : x ∉ A) (hy : y ∈ cluster (closeAt A ω) x) : y ∉ A :=
  Auxiliary49.not_mem_of_mem_cluster_closeAt hx hy

theorem isUpperSet_mem_clusterOff (U : Finset (Fin 6 → ℤ)) (v w : Fin 6 → ℤ) :
    IsUpperSet {η : Bond → Bool | w ∈ clusterOff U η v} := by
  intro a b hab ha
  obtain ⟨hv, h⟩ := ha
  exact ⟨hv, isUpperSet_connection v w (monotone_closeAt U hab) h⟩

/-- An open chain avoiding `U` is a witness: its bonds, opened in any configuration, connect
its endpoints off `U`. -/
theorem chain_witness {ω : Bond → Bool} {U : Finset (Fin 6 → ℤ)} {q : List (Fin 6 → ℤ)}
    (hq : q.IsChain (adj ω)) (hU : ∀ x ∈ q, x ∉ U) {a b : Fin 6 → ℤ}
    (hh : q.head? = some a) (hl : q.getLast? = some b) :
    (∀ e ∈ toBonds (bonds q), ω e = true) ∧
    ∀ η : Bond → Bool, (∀ e ∈ toBonds (bonds q), η e = true) →
      b ∈ cluster (closeAt U η) a := by
  classical
  constructor
  · intro e he
    rw [mem_toBonds] at he
    obtain ⟨a', b', hab, -⟩ := bonds_chain hq he
    have hx := adj_of_mem_bonds hq (hab ▸ he)
    obtain ⟨hne', hopen⟩ := hx
    have : e = ⟨s(a', b'), Sym2.mk_isDiag_iff.not.mpr hne'⟩ := Subtype.ext hab
    rw [this]
    exact hopen
  · intro η hη
    refine chain_cluster q a b hq hh hl fun x y hxy => ?_
    obtain ⟨hne, -⟩ := adj_of_mem_bonds hq hxy
    obtain ⟨hxq, hyq⟩ := mem_of_mem_bonds hxy
    refine ⟨hne, ?_⟩
    have hnt : ¬ ∃ c ∈ U, c ∈ (⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond).1 := by
      rintro ⟨c, hc, hce⟩
      rcases Sym2.mem_iff.1 hce with rfl | rfl
      · exact hU _ hxq hc
      · exact hU _ hyq hc
    simp only [closeAt, hnt, ite_false]
    exact hη _ ((mem_toBonds).2 hxy)

theorem closeAt_le (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : closeAt A ω ≤ ω := by
  classical
  intro e
  by_cases h : ∃ a ∈ A, a ∈ e.1
  · simp only [closeAt, h, ite_true]
    exact Bool.false_le _
  · simp only [closeAt, h, ite_false]
    exact le_rfl

theorem adj_mono {ω ω' : Bond → Bool} (h : ω ≤ ω') {a b : Fin 6 → ℤ} (hab : adj ω a b) :
    adj ω' a b := by
  obtain ⟨hne, hopen⟩ := hab
  exact ⟨hne, Bool.le_iff_imp.1 (h _) hopen⟩

theorem mem_cluster_of_chain {η : Bond → Bool} (q : List (Fin 6 → ℤ)) :
    ∀ {a : Fin 6 → ℤ}, q.IsChain (adj η) → q.head? = some a →
      ∀ z ∈ q, z ∈ cluster η a := by
  induction q with
  | nil => intro a _ h; simp at h
  | cons b t ih =>
    intro a hq h z hz
    have hba : b = a := by simpa using h
    subst hba
    rcases List.mem_cons.1 hz with rfl | hz
    · exact mem_cluster_self η _
    · cases t with
      | nil => simp at hz
      | cons c t' =>
        rw [List.isChain_cons_cons] at hq
        exact Relation.ReflTransGen.head hq.1 (ih hq.2 rfl z hz)

/-- The three events of the last-visit decomposition: `v` is joined to `w` off `A`, the bond
`⟨w, y⟩` is open, and `y` is joined to `x` off `A ∪ C`. -/
def lvEvents (A C : Finset (Fin 6 → ℤ)) (v x w y : Fin 6 → ℤ) (h : w ≠ y) :
    Fin 3 → Set (Bond → Bool) :=
  ![{η | w ∈ clusterOff A η v},
    {η | η ⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = true},
    {η | x ∈ clusterOff (A ∪ C) η y}]

theorem isUpperSet_lvEvents (A C : Finset (Fin 6 → ℤ)) (v x w y : Fin 6 → ℤ) (h : w ≠ y)
    (a : Fin 3) : IsUpperSet (lvEvents A C v x w y h a) := by
  fin_cases a
  · exact isUpperSet_mem_clusterOff A v w
  · intro a b hab ha
    exact Bool.le_iff_imp.1 (hab _) ha
  · exact isUpperSet_mem_clusterOff (A ∪ C) y x

theorem disjoint_toBonds {S T : Finset (Sym2 (Fin 6 → ℤ))} (h : Disjoint S T) :
    Disjoint (toBonds S) (toBonds T) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [mem_toBonds] at h1 h2
  exact Finset.disjoint_left.1 h h1 h2

theorem exists_last_visit (A C : Finset (Fin 6 → ℤ)) {ω : Bond → Bool} {v x : Fin 6 → ℤ}
    (hv : v ∉ A) (hxK : x ∈ cluster (closeAt A ω) v) (hxK' : x ∉ clusterOff (A ∪ C) ω v)
    (hxC : x ∉ C) :
    ∃ w ∈ C, ∃ y, ∃ h : w ≠ y, y ∉ C ∧ ω ∈ DisjointFamily (lvEvents A C v x w y h) Finset.univ := by
  classical
  obtain ⟨L, hc, hn, hh, hl⟩ := exists_chain hxK
  have hLA : ∀ z ∈ L, z ∉ A := fun z hz =>
    not_mem_of_mem_cluster_closeAt' hv (mem_cluster_of_chain L hc hh z hz)
  have hcω : L.IsChain (adj ω) := hc.imp fun a b h => adj_mono (closeAt_le A ω) h
  have hexC : ∃ a ∈ L.reverse, a ∈ C := by
    by_contra hno
    push Not at hno
    have hU : ∀ z ∈ L, z ∉ A ∪ C := fun z hz hzu => by
      rcases Finset.mem_union.1 hzu with h | h
      · exact hLA z hz h
      · exact hno z (List.mem_reverse.2 hz) h
    exact hxK' ⟨fun h => hU v (List.mem_of_mem_head? hh) h,
      (chain_witness hcω hU hh hl).2 ω (fun e he => (chain_witness hcω hU hh hl).1 e he)⟩
  obtain ⟨L1, w, L2, hL, hwC, hL1⟩ := exists_first_hit L.reverse hexC
  have hLeq : L = L2.reverse ++ w :: L1.reverse := by
    have := congrArg List.reverse hL
    simpa using this
  rcases hP2 : L1.reverse with _ | ⟨y, P2'⟩
  · exfalso
    rw [hP2] at hLeq
    have h1 : L.getLast? = some w := by rw [hLeq]; simp
    rw [hl] at h1
    exact hxC (by rw [Option.some.inj h1]; exact hwC)
  · have hL1C : ∀ z ∈ y :: P2', z ∉ C := fun z hz => hL1 z (List.mem_reverse.1 (hP2 ▸ hz))
    rw [hP2] at hLeq
    obtain ⟨hh1, hc1, hn1, hl1, hh2, hc2, hn2, hl2, hdisj, hbeq⟩ :=
      split_facts (fun a b h => adj_ne h) hLeq hh hc hn
    have hc2' := hc2
    rw [List.isChain_cons_cons] at hc2'
    have hn2' := hn2
    rw [List.nodup_cons] at hn2'
    have hmemL : ∀ z, z ∈ L2.reverse ++ [w] ∨ z ∈ y :: P2' → z ∈ L := by
      intro z hz
      rw [hLeq]
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    have hwy : w ≠ y := adj_ne hc2'.1
    have hyC : y ∉ C := hL1C y (List.mem_cons_self ..)
    have hyA : y ∉ A := hLA y (hmemL y (Or.inr (List.mem_cons_self ..)))
    have hlast3 : (y :: P2').getLast? = some x := by
      rw [← hl, ← hl2]
      simp
    have W1 := chain_witness (hc1.imp fun a b h => adj_mono (closeAt_le A ω) h)
      (fun z hz => hLA z (hmemL z (Or.inl hz))) hh1 hl1
    have W3 := chain_witness (hc2'.2.imp fun a b h => adj_mono (closeAt_le A ω) h)
      (U := A ∪ C) (fun z hz hzu => by
        rcases Finset.mem_union.1 hzu with h | h
        · exact hLA z (hmemL z (Or.inr hz)) h
        · exact hL1C z hz h) (a := y) rfl hlast3
    have hbs : bonds (w :: y :: P2') = insert s(w, y) (bonds (y :: P2')) := rfl
    have hs12 : s(w, y) ∉ bonds (L2.reverse ++ [w]) := fun h =>
      Finset.disjoint_left.1 hdisj h (by rw [hbs]; exact Finset.mem_insert_self _ _)
    have hs23 : s(w, y) ∉ bonds (y :: P2') := fun h => hn2'.1 (mem_of_mem_bonds h).1
    have d12 : Disjoint (toBonds (bonds (L2.reverse ++ [w]))) (toBonds {s(w, y)}) :=
      disjoint_toBonds (Finset.disjoint_singleton_right.2 hs12)
    have d13 : Disjoint (toBonds (bonds (L2.reverse ++ [w]))) (toBonds (bonds (y :: P2'))) :=
      disjoint_toBonds (Finset.disjoint_left.2 fun e h1 h2 =>
        Finset.disjoint_left.1 hdisj h1 (by rw [hbs]; exact Finset.mem_insert_of_mem h2))
    have d23 : Disjoint (toBonds {s(w, y)}) (toBonds (bonds (y :: P2'))) :=
      disjoint_toBonds (Finset.disjoint_singleton_left.2 hs23)
    refine ⟨w, hwC, y, hwy, hyC, ![toBonds (bonds (L2.reverse ++ [w])), toBonds {s(w, y)},
      toBonds (bonds (y :: P2'))], ?_, ?_⟩
    · intro a _ b _ hab
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      · exact d12
      · exact d13
      · exact d12.symm
      · exact d23
      · exact d13.symm
      · exact d23.symm
    · intro a _
      fin_cases a
      · exact ⟨W1.1, fun η hη => ⟨hv, W1.2 η hη⟩⟩
      · have hopen : ω ⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr hwy⟩ = true :=
          (adj_mono (closeAt_le A ω) hc2'.1).2
        have hmem : (⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr hwy⟩ : Bond) ∈
            toBonds {s(w, y)} := by
          rw [mem_toBonds]; simp
        refine ⟨fun e he => ?_, fun η hη => hη _ hmem⟩
        have he2 : e ∈ toBonds {s(w, y)} := he
        have he' : e.1 = s(w, y) := by
          rw [mem_toBonds] at he2; simpa using he2
        have : e = ⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr hwy⟩ := Subtype.ext he'
        rw [this]
        exact hopen
      · exact ⟨W3.1, fun η hη => ⟨fun h => (Finset.mem_union.1 h).elim hyA hyC, W3.2 η hη⟩⟩

theorem measure_bond_open (L : ℕ) (β : ℝ≥0) {w y : Fin 6 → ℤ} (h : w ≠ y) :
    percolationMeasure L β {η | η ⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = true} =
      ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (y - w)))) := by
  have hset : {η : Bond → Bool | η ⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr h⟩ = true} =
      Set.pi ({(⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr h⟩ : Bond)} : Finset Bond)
        (fun _ => {true}) := by
    ext η
    simp
  rw [percolationMeasure_eq_bernoulliPi, bernoulliPi, hset, Measure.infinitePi_pi]
  · simp only [Finset.prod_singleton, percolationProfile]
    rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
    simp only [Set.mem_singleton_iff, ite_true, Bool.false_eq_true, ite_false, Sym2.lift_mk]
    rw [ENNReal.ofReal]
    congr 1
    apply NNReal.eq
    have ha : 0 ≤ 1 - Real.exp (-((β : ℝ) * interaction L (y - w))) := by
      have := Real.exp_le_one_iff.2 (show -((β : ℝ) * interaction L (y - w)) ≤ 0 by
        have : 0 ≤ (β : ℝ) * interaction L (y - w) :=
          mul_nonneg β.2 (Bridge.interaction_nonneg L _)
        linarith)
      linarith
    simp only [unitInterval.toNNReal, Real.coe_toNNReal', max_eq_left ha]
    rfl
  · intro i hi
    exact measurableSet_singleton true

theorem measure_lvEvents_le (L : ℕ) (β : ℝ≥0) (A C : Finset (Fin 6 → ℤ)) (v x w y : Fin 6 → ℤ)
    (h : w ≠ y) :
    percolationMeasure L β (DisjointFamily (lvEvents A C v x w y h) Finset.univ) ≤
      twoPointOff L β A v w *
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (y - w)))) *
          twoPointOff L β (A ∪ C) y x := by
  refine (percolationMeasure_disjointFamily_le L β (isUpperSet_lvEvents A C v x w y h)
    Finset.univ).trans ?_
  rw [Fin.prod_univ_three]
  refine le_of_eq ?_
  simp only [lvEvents, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [measure_bond_open L β h]
  rfl

theorem measure_lastVisit_le (L : ℕ) (β : ℝ≥0) (A C : Finset (Fin 6 → ℤ)) (v x : Fin 6 → ℤ)
    (hv : v ∉ A) :
    percolationMeasure L β {ω | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} ≤
      (if x ∈ C then twoPointOff L β A v x else 0) +
        ∑ w ∈ C, ∑' y : {y : Fin 6 → ℤ // y ∉ C},
          twoPointOff L β A v w *
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (y.1 - w)))) *
              twoPointOff L β (A ∪ C) y.1 x := by
  classical
  by_cases hxC : x ∈ C
  · simp only [hxC, ite_true]
    refine le_trans (measure_mono ?_) le_self_add
    intro ω hω
    exact hω.1
  · simp only [hxC, ite_false, zero_add]
    let Q : (Fin 6 → ℤ) → (Fin 6 → ℤ) → Set (Bond → Bool) := fun w y =>
      if h : w ≠ y then DisjointFamily (lvEvents A C v x w y h) Finset.univ else ∅
    have hsub : {ω | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} ⊆
        ⋃ w ∈ C, ⋃ y : {y : Fin 6 → ℤ // y ∉ C}, Q w y.1 := by
      intro ω hω
      obtain ⟨w, hwC, y, hwy, hyC, hdf⟩ := exists_last_visit A C hv hω.1.2 hω.2 hxC
      simp only [Set.mem_iUnion]
      exact ⟨w, hwC, ⟨y, hyC⟩, by show ω ∈ (if h : w ≠ y then _ else _); simp only [ne_eq, hwy, not_false_eq_true, ↓reduceDIte]; exact hdf⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine Finset.sum_le_sum fun w hw => (measure_iUnion_le _).trans ?_
    refine tsum_le_tsum fun y => ?_
    have hwy : w ≠ y.1 := fun h => y.2 (h ▸ hw)
    show percolationMeasure L β (if h : w ≠ y.1 then _ else _) ≤ _
    simp only [ne_eq, hwy, not_false_eq_true, ↓reduceDIte]
    exact measure_lvEvents_le L β A C v x w y.1 hwy

theorem measurableSet_lastVisit (A C : Finset (Fin 6 → ℤ)) (v x : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} :=
  ((Auxiliary47.measurable_clusterOff' A v) (measurableSet_mem x)).inter
    ((Auxiliary47.measurable_clusterOff' (A ∪ C) v) (measurableSet_mem x)).compl

theorem lintegral_encard_lastVisit (L : ℕ) (β : ℝ≥0) (A C : Finset (Fin 6 → ℤ))
    (v : Fin 6 → ℤ) :
    ∫⁻ ω, (({x | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} : Set (Fin 6 → ℤ)).encard :
        ℝ≥0∞) ∂percolationMeasure L β =
      ∑' x, percolationMeasure L β
        {ω | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} := by
  have hind : ∀ (x : Fin 6 → ℤ) (ω : Bond → Bool),
      ({x | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} : Set (Fin 6 → ℤ)).indicator
        (fun _ => (1 : ℝ≥0∞)) x =
      {ω : Bond → Bool | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v}.indicator
        (fun _ => (1 : ℝ≥0∞)) ω := fun x ω => by
    rfl
  simp_rw [PercLib.Probability.encard_eq_tsum_indicator, hind]
  rw [lintegral_tsum fun x => (measurable_const.indicator
    (measurableSet_lastVisit A C v x)).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_indicator_const (measurableSet_lastVisit A C v x), one_mul]

theorem tsum_ite_mem_finset {α : Type*} [DecidableEq α] (C : Finset α) (f : α → ℝ≥0∞) :
    ∑' x, (if x ∈ C then f x else 0) = ∑ x ∈ C, f x := by
  classical
  rw [tsum_eq_sum (s := C) (fun b hb => by simp [hb])]
  exact Finset.sum_congr rfl fun x hx => by simp [hx]

theorem offMoment_le_add (L : ℕ) (β : ℝ≥0) (A C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :
    offMoment L β A 1 v ≤ offMoment L β (A ∪ C) 1 v +
      ∑ w ∈ C, twoPointOff L β A v w *
        (1 + ∑' y : {y : Fin 6 → ℤ // y ∉ C},
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (y.1 - w)))) *
            offMoment L β (A ∪ C) 1 y.1) := by
  classical
  by_cases hv : v ∈ A
  · rw [offMoment_of_mem L β hv one_ne_zero]
    exact zero_le
  have hpt : ∀ ω : Bond → Bool, ((clusterOff A ω v).encard : ℝ≥0∞) ^ 1 ≤
      ((clusterOff (A ∪ C) ω v).encard : ℝ≥0∞) ^ 1 +
        (({x | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} :
          Set (Fin 6 → ℤ)).encard : ℝ≥0∞) := by
    intro ω
    rw [pow_one, pow_one]
    have hsub : clusterOff A ω v ⊆ clusterOff (A ∪ C) ω v ∪
        {x | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} := by
      intro x hx
      by_cases h : x ∈ clusterOff (A ∪ C) ω v
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    have := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
    calc ((clusterOff A ω v).encard : ℝ≥0∞) ≤ _ := ENat.toENNReal_le.2 this
      _ = _ := by rw [ENat.toENNReal_add]
  have h1 : offMoment L β A 1 v ≤ offMoment L β (A ∪ C) 1 v +
      ∑' x, percolationMeasure L β
        {ω | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} := by
    rw [← lintegral_encard_lastVisit]
    unfold offMoment
    have hm : Measurable fun ω : Bond → Bool => ((clusterOff (A ∪ C) ω v).encard : ℝ≥0∞) ^ 1 :=
      (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' (A ∪ C) v)).pow_const 1
    exact (lintegral_mono hpt).trans (le_of_eq (lintegral_add_left hm _))
  refine h1.trans ?_
  gcongr
  have h2 : ∑' x, percolationMeasure L β
      {ω | x ∈ clusterOff A ω v ∧ x ∉ clusterOff (A ∪ C) ω v} ≤
      ∑' x, ((if x ∈ C then twoPointOff L β A v x else 0) +
        ∑ w ∈ C, ∑' y : {y : Fin 6 → ℤ // y ∉ C},
          twoPointOff L β A v w *
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (y.1 - w)))) *
              twoPointOff L β (A ∪ C) y.1 x) :=
    tsum_le_tsum fun x => measure_lastVisit_le L β A C v x hv
  refine h2.trans (le_of_eq ?_)
  rw [tsum_add, tsum_ite_mem_finset C (fun x => twoPointOff L β A v x)]
  have h3 : ∑' x, ∑ w ∈ C, ∑' y : {y : Fin 6 → ℤ // y ∉ C},
      twoPointOff L β A v w *
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (y.1 - w)))) *
          twoPointOff L β (A ∪ C) y.1 x =
      ∑ w ∈ C, twoPointOff L β A v w * ∑' y : {y : Fin 6 → ℤ // y ∉ C},
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (y.1 - w)))) *
          offMoment L β (A ∪ C) 1 y.1 := by
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [tsum_comm]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    ring
  rw [h3]
  simp only [mul_add, mul_one, Finset.sum_add_distrib]

theorem offMoment_anti {L : ℕ} {β : ℝ≥0} {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (k : ℕ)
    (x : Fin 6 → ℤ) : offMoment L β V k x ≤ offMoment L β U k x := by
  refine lintegral_mono fun ω => ?_
  gcongr
  exact clusterOff_mono h ω x

/-- The numerator `1 + ∑_(y ∉ C) (1 - e^(-β J(y - w))) 𝔼^C|K_y|` of the exit weight. -/
noncomputable def exitNum (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
  1 + ∑' y : {y : Fin 6 → ℤ // y ∉ C},
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (y.1 - w)))) *
      offMoment L β C 1 y.1

theorem offMoment_le_exitNum (L : ℕ) (β : ℝ≥0) (A C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :
    offMoment L β A 1 v ≤ offMoment L β (A ∪ C) 1 v +
      ∑ w ∈ C, twoPointOff L β A v w * exitNum L β C w := by
  refine (offMoment_le_add L β A C v).trans ?_
  unfold exitNum
  gcongr with w hw y
  exact offMoment_anti Finset.subset_union_right 1 y.1

theorem attachWeight_nonneg (L : ℕ) (A : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :
    0 ≤ attachWeight L A v :=
  Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _

theorem contactLossNum_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) : 0 ≤ contactLossNum L β 1 A C := by
  refine tsum_nonneg fun v => mul_nonneg (attachWeight_nonneg L A v) ?_
  rw [sub_nonneg]
  exact ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hβ A 1 v).ne
    (offMoment_anti Finset.subset_union_left 1 v)

theorem ofReal_contactLossNum_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal (contactLossNum L β 1 A C) ≤
      ∑' v, ENNReal.ofReal (attachWeight L A v) *
        ∑ w ∈ C, twoPointOff L β A v w * exitNum L β C w := by
  unfold contactLossNum
  by_cases hs : Summable fun v => attachWeight L A v *
      ((offMoment L β A 1 v).toReal - (offMoment L β (A ∪ C) 1 v).toReal)
  · have hnn : ∀ v, 0 ≤ attachWeight L A v *
        ((offMoment L β A 1 v).toReal - (offMoment L β (A ∪ C) 1 v).toReal) := fun v =>
      mul_nonneg (attachWeight_nonneg L A v) (by
        rw [sub_nonneg]
        exact ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hβ A 1 v).ne
          (offMoment_anti Finset.subset_union_left 1 v))
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
    refine tsum_le_tsum fun v => ?_
    rw [ENNReal.ofReal_mul (attachWeight_nonneg L A v)]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ A 1 v).ne,
      ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ (A ∪ C) 1 v).ne]
    exact tsub_le_iff_left.2 (offMoment_le_exitNum L β A C v)
  · rw [tsum_eq_zero_of_not_summable hs]
    simp

/-- The convolution `g = J * τ` of the statement. -/
noncomputable def gFun (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (interaction L z) * twoPoint L β (x - z)

theorem measure_mem_cluster (L : ℕ) (β : ℝ≥0) (x y : Fin 6 → ℤ) :
    percolationMeasure L β {ω | y ∈ cluster ω x} = twoPoint L β (y - x) := by
  classical
  have h := lintegral_cluster_add L β 0 x ({A : Set (Fin 6 → ℤ) | y ∈ A}.indicator 1)
  rw [zero_add] at h
  have hm : MeasurableSet {ω : Bond → Bool | y ∈ cluster ω x} :=
    Bridge.measurable_cluster x (measurableSet_mem y)
  calc percolationMeasure L β {ω | y ∈ cluster ω x}
      = ∫⁻ ω, {A : Set (Fin 6 → ℤ) | y ∈ A}.indicator 1 (cluster ω x)
          ∂percolationMeasure L β := by
        rw [← lintegral_indicator_one hm]
        refine lintegral_congr fun ω => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    _ = ∫⁻ ω, {A : Set (Fin 6 → ℤ) | y - x ∈ A}.indicator 1 (cluster ω 0)
          ∂percolationMeasure L β := by
        rw [h]
        refine lintegral_congr fun ω => ?_
        have : y ∈ (· + x) '' cluster ω 0 ↔ y - x ∈ cluster ω 0 := by
          constructor
          · rintro ⟨z, hz, rfl⟩
            simpa using hz
          · intro hz
            exact ⟨y - x, hz, by simp⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, this]
    _ = _ := (twoPoint_eq_lintegral L β (y - x)).symm

theorem twoPointOff_le_twoPoint (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (v w : Fin 6 → ℤ) :
    twoPointOff L β A v w ≤ twoPoint L β (w - v) := by
  rw [← measure_mem_cluster]
  exact measure_mono fun ω hω => Auxiliary47.clusterOff_subset_cluster A ω v hω

theorem tsum_attach_le_gFun (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    ∑' v, ENNReal.ofReal (attachWeight L A v) * twoPointOff L β A v w ≤
      ∑ a ∈ A, gFun L β (a - w) := by
  have h1 : ∀ a : Fin 6 → ℤ,
      ∑' v, ENNReal.ofReal (interaction L (v - a)) * twoPoint L β (w - v) =
        gFun L β (a - w) := by
    intro a
    unfold gFun
    rw [← (Equiv.subLeft a).tsum_eq]
    refine tsum_congr fun z => ?_
    simp only [Equiv.subLeft_apply]
    have e1 : a - z - a = -z := by abel
    have e2 : w - (a - z) = -(a - w - z) := by abel
    rw [e1, e2, Bridge.interaction_neg, twoPoint_neg]
  unfold attachWeight
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← h1 a]
  refine tsum_le_tsum fun v => ?_
  gcongr
  exact twoPointOff_le_twoPoint L β A v w

theorem ofReal_contactLossNum_le_gFun {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal (contactLossNum L β 1 A C) ≤
      ∑ w ∈ C, exitNum L β C w * ∑ a ∈ A, gFun L β (a - w) := by
  refine (ofReal_contactLossNum_le hβ A C).trans ?_
  have h1 : ∀ v, ENNReal.ofReal (attachWeight L A v) *
      ∑ w ∈ C, twoPointOff L β A v w * exitNum L β C w =
      ∑ w ∈ C, exitNum L β C w * (ENNReal.ofReal (attachWeight L A v) *
        twoPointOff L β A v w) := fun v => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [h1]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (tsum_attach_le_gFun L β A w) _

theorem card_mul_contactLoss_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset (Fin 6 → ℤ)) :
    (A.card : ℝ≥0∞) * ENNReal.ofReal (contactLoss L β 1 A C) ≤
      ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
        ∑ w ∈ C, exitNum L β C w * ∑ a ∈ A, gFun L β (a - w) := by
  have hG : 0 ≤ flowG L β := flowG_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hN := contactLossNum_nonneg hβ A C
  by_cases hA : A.card = 0
  · simp [hA]
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA
  have hD : 0 ≤ ((flowG L β * chiReal L β)⁻¹) := inv_nonneg.2 (mul_nonneg hG hχ.le)
  have hloss : contactLoss L β 1 A C =
      contactLossNum L β 1 A C * (flowG L β * chiReal L β)⁻¹ * (A.card : ℝ)⁻¹ := by
    unfold contactLoss
    simp only [Nat.sub_self, pow_zero, mul_one, div_eq_mul_inv]
    rw [mul_inv]
    ring
  rw [hloss, ENNReal.ofReal_mul (mul_nonneg hN hD), ENNReal.ofReal_mul hN]
  have hcard : (A.card : ℝ≥0∞) * ENNReal.ofReal ((A.card : ℝ)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hc,
      ENNReal.ofReal_one]
  calc (A.card : ℝ≥0∞) * (ENNReal.ofReal (contactLossNum L β 1 A C) *
        ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) * ENNReal.ofReal ((A.card : ℝ)⁻¹))
      = ENNReal.ofReal (contactLossNum L β 1 A C) *
        ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
          ((A.card : ℝ≥0∞) * ENNReal.ofReal ((A.card : ℝ)⁻¹)) := by ring
    _ = ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
        ENNReal.ofReal (contactLossNum L β 1 A C) := by rw [hcard]; ring
    _ ≤ _ := by
      gcongr
      exact ofReal_contactLossNum_le_gFun hβ A C

/-! ### Translation covariance -/

theorem closeAt_shiftConfig (U : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    closeAt (U.image (· + z)) (shiftConfig z ω) = shiftConfig z (closeAt U ω) := by
  classical
  funext e'
  obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e'
  rw [shiftConfig_apply_bondTranslate]
  have hiff : (∃ a ∈ U.image (· + z), a ∈ (bondTranslate z e).1) ↔ ∃ a ∈ U, a ∈ e.1 := by
    constructor
    · rintro ⟨a, ha, hae⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨c, hc, hcb⟩ := Sym2.mem_map.1 hae
      have : c = b := add_right_cancel hcb
      exact ⟨b, hb, this ▸ hc⟩
    · rintro ⟨a, ha, hae⟩
      exact ⟨a + z, Finset.mem_image_of_mem _ ha, Sym2.mem_map.2 ⟨a, hae, rfl⟩⟩
  by_cases h : ∃ a ∈ U, a ∈ e.1
  · simp only [closeAt, hiff.2 h, h, ite_true]
  · simp only [closeAt, mt hiff.1 h, h, ite_false, shiftConfig_apply_bondTranslate]

theorem clusterOff_shiftConfig (U : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) (ω : Bond → Bool)
    (x : Fin 6 → ℤ) :
    clusterOff (U.image (· + z)) (shiftConfig z ω) (x + z) = (· + z) '' clusterOff U ω x := by
  ext y
  constructor
  · rintro ⟨hx, hy⟩
    have hxU : x ∉ U := fun h => hx (Finset.mem_image_of_mem _ h)
    rw [closeAt_shiftConfig, cluster_shiftConfig] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨y', ⟨hxU, hy'⟩, rfl⟩
  · rintro ⟨y', ⟨hxU, hy'⟩, rfl⟩
    refine ⟨fun h => hxU (by
      obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 h
      exact add_right_cancel hbx ▸ hb), ?_⟩
    rw [closeAt_shiftConfig, cluster_shiftConfig]
    exact ⟨y', hy', rfl⟩

theorem offMoment_image (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) (k : ℕ) (x z : Fin 6 → ℤ) :
    offMoment L β (U.image (· + z)) k (x + z) = offMoment L β U k x := by
  unfold offMoment
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
    (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  simp only [clusterOff_shiftConfig]
  rw [(add_left_injective z).encard_image]

theorem attachWeight_image (L : ℕ) (A : Finset (Fin 6 → ℤ)) (z v : Fin 6 → ℤ) :
    attachWeight L (A.image (· + z)) (v + z) = attachWeight L A v := by
  unfold attachWeight
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  simp only [add_sub_add_right_eq_sub]

theorem contactLossNum_image (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Finset (Fin 6 → ℤ))
    (z : Fin 6 → ℤ) :
    contactLossNum L β m (A.image (· + z)) (C.image (· + z)) = contactLossNum L β m A C := by
  unfold contactLossNum
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.coe_addRight]
  rw [attachWeight_image, ← Finset.image_union, offMoment_image, offMoment_image]

theorem contactLoss_image (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Finset (Fin 6 → ℤ))
    (z : Fin 6 → ℤ) :
    contactLoss L β m (A.image (· + z)) (C.image (· + z)) = contactLoss L β m A C := by
  unfold contactLoss
  rw [contactLossNum_image, Finset.card_image_of_injective _ (add_left_injective z)]

theorem finLift_image {R : Type*} [Zero R] (F : Finset (Fin 6 → ℤ) → R)
    (hF : ∀ (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ), F (A.image (· + z)) = F A)
    (A : Set (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    finLift F ((· + z) '' A) = finLift F A := by
  by_cases hA : A.Finite
  · obtain ⟨A0, rfl⟩ := hA.exists_finset_coe
    rw [← Finset.coe_image, finLift_coe, finLift_coe, hF]
  · have hA' : ¬ ((· + z) '' A).Finite := fun h =>
      hA ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
    simp only [finLift, hA, hA', ↓reduceDIte]

theorem lossAC_image (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) (A C : Set (Fin 6 → ℤ)) :
    finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β 1 a c))
      ((· + z) '' C)) ((· + z) '' A) =
    finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) C) A := by
  by_cases hA : A.Finite
  · obtain ⟨A0, rfl⟩ := hA.exists_finset_coe
    rw [← Finset.coe_image, finLift_coe, finLift_coe]
    by_cases hC : C.Finite
    · obtain ⟨C0, rfl⟩ := hC.exists_finset_coe
      rw [← Finset.coe_image, finLift_coe, finLift_coe, contactLoss_image]
    · have hC' : ¬ ((· + z) '' C).Finite := fun h =>
        hC ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
      simp only [finLift, hC, hC', ↓reduceDIte]
  · have hA' : ¬ ((· + z) '' A).Finite := fun h =>
      hA ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
    simp only [finLift, hA, hA', ↓reduceDIte]

end Auxiliary227
end Z6
