module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.MarkedAttachmentMeansAux
import PercLib.Percolation.Bond.Wiring.Collapse

/-!
# Future volume exterior formula

The exterior of a wired finite seed is partitioned into clusters of the closed-at-seed
configuration. The residual boundary bonds determine which of these clusters join the seed.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary57

/-- A cluster of the configuration with seed bonds closed cannot enter the seed. -/
theorem cluster_closeAt_disjoint_seed (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    {x : Fin 6 → ℤ} (hx : x ∉ A) :
    Disjoint (cluster (closeAt A ω) x) (A : Set (Fin 6 → ℤ)) := by
  classical
  refine Set.disjoint_left.mpr ?_
  intro y hy hyA
  rcases Relation.ReflTransGen.cases_tail hy with rfl | ⟨b, -, hne, hb⟩
  · exact hx hyA
  · unfold closeAt at hb
    rw [ite_eq_left ⟨y, hyA, Sym2.mem_mk_right b y⟩] at hb
    exact Bool.false_ne_true hb

/-- Every exterior cluster avoids the seed. -/
theorem clustersOff_disjoint_seed (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    {C : Set (Fin 6 → ℤ)} (hC : C ∈ clustersOff A ω) :
    Disjoint C (A : Set (Fin 6 → ℤ)) := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact cluster_closeAt_disjoint_seed A ω hx

/-- Every exterior edge of the closed-at-seed configuration stays open in the wired one. -/
theorem closeAt_le_seedConfig (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool) :
    closeAt A ω ≤ seedConfig A ω ω' := by
  classical
  intro e
  simp only [closeAt, seedConfig]
  split_ifs <;> simp

/-- Every seed vertex belongs to the later wired cluster. -/
theorem seed_subset_later (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool) :
    (A : Set (Fin 6 → ℤ)) ⊆ ⋃ a ∈ A, cluster (seedConfig A ω ω') a := by
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨a, ha, mem_cluster_self _ a⟩

/-- A boundary bond selected by the second configuration opens in the wired configuration. -/
theorem seedConfig_boundary (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool)
    {a b : Fin 6 → ℤ} (ha : a ∈ A) (hb : b ∉ A) (hne : a ≠ b) :
    seedConfig A ω ω' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ =
      ω' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
  classical
  have ht : ∃ c ∈ A, c ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)) :=
    ⟨a, ha, Sym2.mem_mk_left a b⟩
  have hn : ¬ ∀ c ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)), c ∈ A := by
    intro h
    exact hb (h b (Sym2.mem_mk_right a b))
  simp only [seedConfig]
  split_ifs
  rfl

/-- Outside the seed, the wired configuration has the original exterior bond states. -/
theorem seedConfig_exterior (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool)
    {a b : Fin 6 → ℤ} (ha : a ∉ A) (hb : b ∉ A) (hne : a ≠ b) :
    seedConfig A ω ω' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ =
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
  classical
  have ht : ¬ ∃ c ∈ A, c ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)) := by
    rintro ⟨c, hc, hmem⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact ha hc
    · exact hb hc
  simp only [seedConfig]
  split_ifs
  rfl

/-- Wiring makes every bond between distinct seed vertices open. -/
theorem seedConfig_internal (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool)
    {a b : Fin 6 → ℤ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    seedConfig A ω ω' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
  classical
  have ht : ∃ c ∈ A, c ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)) :=
    ⟨a, ha, Sym2.mem_mk_left a b⟩
  have hall : ∀ c ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)), c ∈ A := by
    intro c hc
    rcases Sym2.mem_iff.mp hc with rfl | rfl
    · exact ha
    · exact hb
  simp only [seedConfig]
  split_ifs
  rfl

/-- A wired seed contains all of its vertices in the cluster of any seed root. -/
theorem seed_subset_cluster (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool)
    {a : Fin 6 → ℤ} (ha : a ∈ A) :
    (A : Set (Fin 6 → ℤ)) ⊆ cluster (seedConfig A ω ω') a := by
  intro b hb
  by_cases h : a = b
  · subst b
    exact mem_cluster_self _ a
  · exact Relation.ReflTransGen.single ⟨h, seedConfig_internal A ω ω' ha hb h⟩

/-- The union of wired seed clusters is one cluster. -/
theorem later_eq_cluster (A : Finset (Fin 6 → ℤ))
    (ω ω' : Bond → Bool) {a : Fin 6 → ℤ} (ha : a ∈ A) :
    (⋃ b ∈ A, cluster (seedConfig A ω ω') b) = cluster (seedConfig A ω ω') a := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    rw [cluster_eq_of_mem (seed_subset_cluster A ω ω' ha hb)] at hxb
    exact hxb
  · intro x hx
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩

/-- A residual bond directly joins the seed to an exterior cluster. -/
def boundaryHit (A : Finset (Fin 6 → ℤ)) (ω' : Bond → Bool)
    (C : Set (Fin 6 → ℤ)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ C, ∃ h : a ≠ b,
    ω' ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true

/-- The deletion map preserves bonds with both endpoints outside the seed. -/
theorem closeAt_exterior (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    {a b : Fin 6 → ℤ} (ha : a ∉ A) (hb : b ∉ A) (hne : a ≠ b) :
    closeAt A ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ =
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
  classical
  have ht : ¬ ∃ c ∈ A, c ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)) := by
    rintro ⟨c, hc, hmem⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact ha hc
    · exact hb hc
  simp only [closeAt]
  split_ifs
  rfl

/-- A hit exterior cluster is contained in the later wired cluster. -/
theorem boundaryHit_implies_later (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool)
    {x : Fin 6 → ℤ} (hx : x ∉ A)
    (h : boundaryHit A ω' (cluster (closeAt A ω) x)) :
    x ∈ ⋃ a ∈ A, cluster (seedConfig A ω ω') a := by
  obtain ⟨a, ha, b, hb, hne, hbond⟩ := h
  have hbA : b ∉ A := by
    intro hb'
    exact Set.disjoint_left.mp (cluster_closeAt_disjoint_seed A ω hx) hb hb'
  have hab : b ∈ cluster (seedConfig A ω ω') a :=
    Relation.ReflTransGen.single ⟨hne,
      (seedConfig_boundary A ω ω' ha hbA hne).trans hbond⟩
  have hxb : x ∈ cluster (closeAt A ω) b := by
    rw [cluster_eq_of_mem hb]
    exact mem_cluster_self _ x
  have hxb' : x ∈ cluster (seedConfig A ω ω') b :=
    cluster_mono (closeAt_le_seedConfig A ω ω') b hxb
  rw [cluster_eq_of_mem hab] at hxb'
  exact Set.mem_iUnion₂.mpr ⟨a, ha, hxb'⟩

/-- Every exterior vertex reached from the wired seed lies in an exterior cluster with
an open residual boundary bond. -/
theorem later_implies_boundaryHit (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool)
    {x : Fin 6 → ℤ} (hx : x ∉ A)
    (h : x ∈ ⋃ a ∈ A, cluster (seedConfig A ω ω') a) :
    boundaryHit A ω' (cluster (closeAt A ω) x) := by
  obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp h
  have hpath : ∀ y : Fin 6 → ℤ, y ∈ cluster (seedConfig A ω ω') a →
      y ∈ A ∨ boundaryHit A ω' (cluster (closeAt A ω) y) := by
    intro y hy
    change Relation.ReflTransGen _ a y at hy
    induction hy with
    | refl => exact Or.inl ha
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨hne, hopen⟩
      by_cases hc : c ∈ A
      · exact Or.inl hc
      · right
        by_cases hb : b ∈ A
        · refine ⟨b, hb, c, mem_cluster_self _ c, hne, ?_⟩
          exact (seedConfig_boundary A ω ω' hb hc hne).symm.trans hopen
        · have hω : ω ⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true :=
            (seedConfig_exterior A ω ω' hb hc hne).symm.trans hopen
          have hclose : c ∈ cluster (closeAt A ω) b :=
            Relation.ReflTransGen.single ⟨hne,
              (closeAt_exterior A ω hb hc hne).trans hω⟩
          rw [cluster_eq_of_mem hclose]
          exact ih.resolve_left hb
  exact (hpath x hax).resolve_left hx

/-- Pointwise decomposition of the later cluster into seed vertices and hit exterior clusters. -/
theorem mem_later_iff_seed_or_boundaryHit (A : Finset (Fin 6 → ℤ))
    (ω ω' : Bond → Bool) (x : Fin 6 → ℤ) :
    x ∈ (⋃ a ∈ A, cluster (seedConfig A ω ω') a) ↔
      x ∈ A ∨ (x ∉ A ∧ boundaryHit A ω' (cluster (closeAt A ω) x)) := by
  constructor
  · intro h
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr ⟨hx, later_implies_boundaryHit A ω ω' hx h⟩
  · rintro (h | ⟨hx, hhit⟩)
    · exact seed_subset_later A ω ω' h
    · exact boundaryHit_implies_later A ω ω' hx hhit

/-- The interaction rate from a finite seed to any set is finite. -/
theorem mergeRate_lt_top (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (C : Set (Fin 6 → ℤ)) : mergeRate L A C < ⊤ := by
  have hs (a : A) : Summable (fun b : C => interaction L ((b : Fin 6 → ℤ) - a)) := by
    have hfull : Summable (fun b : Fin 6 → ℤ => interaction L (b - a)) :=
      (Equiv.subRight (a : Fin 6 → ℤ)).summable_iff.mpr (Bridge.summable_interaction L)
    exact ((summable_subtype_and_compl (s := C) (f := fun b : Fin 6 → ℤ =>
      interaction L (b - a))).mpr hfull).1
  unfold mergeRate
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro a _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun b : C => Bridge.interaction_nonneg L _) (hs a)]
  exact ENNReal.ofReal_lt_top

/-- The real inner merger rate is the corresponding real series. -/
theorem inner_mergeRate_toReal_eq_tsum (L : ℕ) (a : Fin 6 → ℤ)
    (C : Set (Fin 6 → ℤ)) :
    (∑' b : C, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a))).toReal =
      ∑' b : C, interaction L ((b : Fin 6 → ℤ) - a) := by
  have hfull : Summable (fun b : Fin 6 → ℤ => interaction L (b - a)) :=
    (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
  have hs : Summable (fun b : C => interaction L ((b : Fin 6 → ℤ) - a)) :=
    ((summable_subtype_and_compl (s := C) (f := fun b : Fin 6 → ℤ =>
      interaction L (b - a))).mpr hfull).1
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun b : C => Bridge.interaction_nonneg L _) hs]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun b : C => Bridge.interaction_nonneg L _)

/-- The real merger rate is the sum over seed-to-exterior pairs. -/
theorem mergeRate_toReal_eq_tsum (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (C : Set (Fin 6 → ℤ)) :
    (mergeRate L A C).toReal =
      ∑' a : A, ∑' b : C, interaction L ((b : Fin 6 → ℤ) - a) := by
  classical
  have hinner : ∀ a : A,
      (∑' b : C, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a))) ≠ ⊤ := by
    have h := ENNReal.sum_lt_top.mp (by
      simpa only [mergeRate, tsum_fintype] using mergeRate_lt_top L A C)
    intro a
    exact (h a (Finset.mem_univ a)).ne
  calc
    (mergeRate L A C).toReal =
        ∑ a : A, (∑' b : C,
          ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a))).toReal := by
      simp only [mergeRate, tsum_fintype]
      exact ENNReal.toReal_sum (fun a _ => hinner a)
    _ = ∑' a : A, ∑' b : C, interaction L ((b : Fin 6 → ℤ) - a) := by
      rw [tsum_fintype]
      exact Finset.sum_congr rfl fun a _ => inner_mergeRate_toReal_eq_tsum L a C

/-- Distinct seed-to-exterior pairs label distinct unordered bonds. -/
theorem boundary_pair_injective (A : Finset (Fin 6 → ℤ))
    (C : Set (Fin 6 → ℤ)) (hAC : Disjoint C (A : Set (Fin 6 → ℤ))) :
    Function.Injective (fun p : A × C => s((p.1 : Fin 6 → ℤ), (p.2 : Fin 6 → ℤ))) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  change s((a : Fin 6 → ℤ), (b : Fin 6 → ℤ)) = s((a' : Fin 6 → ℤ), (b' : Fin 6 → ℤ)) at h
  rcases Sym2.eq_iff.mp h with ⟨haa, hbb⟩ | ⟨hab, -⟩
  · exact Prod.ext (Subtype.ext haa) (Subtype.ext hbb)
  · exact (Set.disjoint_left.mp hAC b'.property (hab ▸ a.property)).elim

/-- A bond from the seed to an exterior set, indexed by its two endpoints. -/
noncomputable def boundaryBond (A : Finset (Fin 6 → ℤ))
    (C : Set (Fin 6 → ℤ)) (hAC : Disjoint C (A : Set (Fin 6 → ℤ)))
    (p : A × C) : Bond :=
  ⟨s((p.1 : Fin 6 → ℤ), (p.2 : Fin 6 → ℤ)),
    Sym2.mk_isDiag_iff.not.mpr (by
      intro h
      exact Set.disjoint_left.mp hAC p.2.property (h ▸ p.1.property))⟩

/-- The boundary-hit predicate is an existential event over indexed boundary bonds. -/
theorem boundaryHit_iff_exists_boundaryBond (A : Finset (Fin 6 → ℤ))
    (C : Set (Fin 6 → ℤ)) (hAC : Disjoint C (A : Set (Fin 6 → ℤ)))
    (ω' : Bond → Bool) :
    boundaryHit A ω' C ↔ ∃ p : A × C, ω' (boundaryBond A C hAC p) = true := by
  constructor
  · rintro ⟨a, ha, b, hb, hne, hopen⟩
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
    simpa only [boundaryBond] using hopen
  · rintro ⟨⟨a, b⟩, hopen⟩
    refine ⟨a, a.property, b, b.property, ?_, ?_⟩
    · intro h
      exact Set.disjoint_left.mp hAC b.property (h ▸ a.property)
    · simpa only [boundaryBond] using hopen

/-- The event that no residual boundary bond opens is measurable. -/
theorem measurableSet_no_boundaryHit (A : Finset (Fin 6 → ℤ))
    (C : Set (Fin 6 → ℤ)) (hAC : Disjoint C (A : Set (Fin 6 → ℤ))) :
    MeasurableSet {ω' : Bond → Bool | ¬ boundaryHit A ω' C} := by
  have hset : {ω' : Bond → Bool | boundaryHit A ω' C} =
      ⋃ p : A × C, {ω' | ω' (boundaryBond A C hAC p) = true} := by
    ext ω'
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using
      boundaryHit_iff_exists_boundaryBond A C hAC ω'
  have hm : MeasurableSet {ω' : Bond → Bool | boundaryHit A ω' C} := by
    rw [hset]
    exact MeasurableSet.iUnion fun p =>
      (measurableSet_singleton true).preimage (measurable_pi_apply (boundaryBond A C hAC p))
  exact hm.compl

/-- Conditional on a fixed exterior set, the residual boundary bonds all remain closed
with the exponential of its merger rate. -/
theorem measure_no_boundaryHit (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (C : Set (Fin 6 → ℤ))
    (hAC : Disjoint C (A : Set (Fin 6 → ℤ))) :
    percolationMeasure L β {ω' | ¬ boundaryHit A ω' C} =
      ENNReal.ofReal (Real.exp (-((β : ℝ) * (mergeRate L A C).toReal))) := by
  let e : A × C → Sym2 (Fin 6 → ℤ) :=
    fun p => s((p.1 : Fin 6 → ℤ), (p.2 : Fin 6 → ℤ))
  have he : Function.Injective e := boundary_pair_injective A C hAC
  have hs : Summable (fun p : A × C => (Bridge.boxKernel L (e p) : ℝ)) := by
    apply (summable_prod_of_nonneg (fun p => NNReal.coe_nonneg _)).2
    constructor
    · intro a
      simpa only [e, Bridge.coe_boxKernel_mk] using
        ((summable_subtype_and_compl (s := C)
          (f := fun b : Fin 6 → ℤ => interaction L (b - (a : Fin 6 → ℤ)))).mpr
          ((Equiv.subRight (a : Fin 6 → ℤ)).summable_iff.mpr
            (Bridge.summable_interaction L))).1
    · exact Summable.of_finite
  have hpre : Bridge.toBondConfig ⁻¹' {ω' | ¬ boundaryHit A ω' C} =
      {η : PercLib.Percolation.Bond.Config (Fin 6 → ℤ) | ∀ p : A × C, e p ∉ η} := by
    ext η
    change (¬ boundaryHit A (Bridge.toBondConfig η) C) ↔ ∀ p : A × C, e p ∉ η
    rw [boundaryHit_iff_exists_boundaryBond A C hAC]
    simp only [not_exists, Bridge.toBondConfig_apply]
    rfl
  have hsum : (∑' p : A × C, (Bridge.boxKernel L (e p) : ℝ)) =
      (mergeRate L A C).toReal := by
    rw [mergeRate_toReal_eq_tsum]
    simpa only [e, Bridge.coe_boxKernel_mk] using hs.tsum_prod
  rw [Bridge.percolationMeasure_eq_map,
    Measure.map_apply Bridge.measurable_toBondConfig (measurableSet_no_boundaryHit A C hAC),
    hpre]
  rw [PercLib.Percolation.Bond.law_all_closed_exponential e he (Bridge.boxKernel L) β hs,
    hsum]
  simp only [neg_mul]

/-- The chance of an exterior cluster joining the seed through a residual bond. -/
theorem measure_boundaryHit (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (C : Set (Fin 6 → ℤ))
    (hAC : Disjoint C (A : Set (Fin 6 → ℤ))) :
    percolationMeasure L β {ω' | boundaryHit A ω' C} =
      ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L A C).toReal))) := by
  have hset : {ω' : Bond → Bool | boundaryHit A ω' C} =
      {ω' : Bond → Bool | ¬ boundaryHit A ω' C}ᶜ := by
    ext ω'
    simp
  rw [hset, prob_compl_eq_one_sub (measurableSet_no_boundaryHit A C hAC),
    measure_no_boundaryHit L β A C hAC, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

/-- The wired configuration is a measurable function of its two independent bond fields. -/
theorem measurable_seedConfig (A : Finset (Fin 6 → ℤ)) :
    Measurable (fun q : (Bond → Bool) × (Bond → Bool) => seedConfig A q.1 q.2) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold seedConfig
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply e).comp measurable_snd
  · exact (measurable_pi_apply e).comp measurable_fst

/-- Membership in the later wired cluster is a measurable event. -/
theorem measurableSet_mem_later (A : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :
    MeasurableSet {q : (Bond → Bool) × (Bond → Bool) |
      v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a} := by
  have hset : {q : (Bond → Bool) × (Bond → Bool) |
      v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a} =
      ⋃ a ∈ A, {q | v ∈ cluster (seedConfig A q.1 q.2) a} := by
    ext q
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
    Measurable.setOf ((measurable_set_mem v).comp ((Bridge.measurable_cluster a).comp
      (measurable_seedConfig A)))

/-- For a vertex outside the seed, its joining probability is the expectation of the
probability of hitting its exterior cluster. -/
theorem futureJoinProb_eq_lintegral_hit (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) {v : Fin 6 → ℤ} (hv : v ∉ A) :
    futureJoinProb L b c A v =
      ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
        (mergeRate L A (cluster (closeAt A ω) v)).toReal))) ∂percolationMeasure L c := by
  have hset : {q : (Bond → Bool) × (Bond → Bool) |
      ∃ a ∈ A, v ∈ cluster (seedConfig A q.1 q.2) a} =
      {q | v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a} := by
    ext q
    simp
  rw [futureJoinProb, hset, Measure.prod_apply (measurableSet_mem_later A v)]
  apply lintegral_congr
  intro ω
  have hevent : (Prod.mk ω) ⁻¹'
      {q : (Bond → Bool) × (Bond → Bool) |
        v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a} =
      {ω' : Bond → Bool | boundaryHit A ω' (cluster (closeAt A ω) v)} := by
    ext ω'
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hv, false_or, not_false_eq_true,
      true_and] using mem_later_iff_seed_or_boundaryHit A ω ω' v
  rw [hevent, measure_boundaryHit L (c - b) A _
    (cluster_closeAt_disjoint_seed A ω hv)]

/-- Every seed vertex belongs to the wired cluster with probability one. -/
theorem futureJoinProb_of_mem (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) {v : Fin 6 → ℤ} (hv : v ∈ A) :
    futureJoinProb L b c A v = 1 := by
  have hset : {q : (Bond → Bool) × (Bond → Bool) |
      ∃ a ∈ A, v ∈ cluster (seedConfig A q.1 q.2) a} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨v, hv, mem_cluster_self _ v⟩
  rw [futureJoinProb, hset, measure_univ]

/-- The hit probability of the exterior cluster of an outside vertex is measurable in
the exterior bond field. -/
theorem measurable_hit_cluster (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) {v : Fin 6 → ℤ} (hv : v ∉ A) :
    Measurable (fun ω : Bond → Bool => ENNReal.ofReal
      (1 - Real.exp (-((β : ℝ) *
        (mergeRate L A (cluster (closeAt A ω) v)).toReal)))) := by
  let E : Set ((Bond → Bool) × (Bond → Bool)) :=
    {q | v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a}
  have hE : MeasurableSet E := measurableSet_mem_later A v
  have hsec := measurable_measure_prodMk_left (ν := percolationMeasure L β) hE
  convert hsec using 1
  funext ω
  have hevent : (Prod.mk ω) ⁻¹' E =
      {ω' : Bond → Bool | boundaryHit A ω' (cluster (closeAt A ω) v)} := by
    ext ω'
    simpa only [E, Set.mem_preimage, Set.mem_ofPred_eq, hv, false_or,
      not_false_eq_true, true_and] using mem_later_iff_seed_or_boundaryHit A ω ω' v
  rw [hevent, measure_boundaryHit L β A _ (cluster_closeAt_disjoint_seed A ω hv)]

/-- Exterior sites are the disjoint union of the vertices of the exterior clusters. -/
@[expose] noncomputable def exteriorClusterEquiv (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    {v : Fin 6 → ℤ // v ∉ A} ≃
      Σ C : clustersOff A ω, (C : Set (Fin 6 → ℤ)) where
  toFun v :=
    ⟨⟨cluster (closeAt A ω) v, ⟨v, v.property, rfl⟩⟩,
      ⟨v, mem_cluster_self _ v⟩⟩
  invFun p := by
    refine ⟨p.2, ?_⟩
    intro hp
    exact Set.disjoint_left.mp (clustersOff_disjoint_seed A ω p.1.property) p.2.property hp
  left_inv v := Subtype.ext rfl
  right_inv p := by
    obtain ⟨⟨C, hC⟩, ⟨v, hv⟩⟩ := p
    obtain ⟨x, hx, rfl⟩ := hC
    have hEq : cluster (closeAt A ω) v = cluster (closeAt A ω) x := cluster_eq_of_mem hv
    apply Sigma.subtype_ext
    · exact Subtype.ext hEq
    · rfl

/-- Summing one value per exterior vertex is the same as weighting each exterior cluster
by its cardinality. -/
theorem tsum_exterior_cluster_partition (A : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' v : {v : Fin 6 → ℤ // v ∉ A}, F (cluster (closeAt A ω) v)) =
      ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * F C := by
  calc
    (∑' v : {v : Fin 6 → ℤ // v ∉ A}, F (cluster (closeAt A ω) v)) =
        ∑' p : Σ C : clustersOff A ω, (C : Set (Fin 6 → ℤ)), F p.1 := by
      exact (exteriorClusterEquiv A ω).tsum_eq
        (fun p : Σ C : clustersOff A ω, (C : Set (Fin 6 → ℤ)) => F p.1)
    _ = ∑' C : clustersOff A ω, ∑' z : (C : Set (Fin 6 → ℤ)), F C := by
      rw [tsum_sigma']
    _ = _ := by
      apply tsum_congr
      intro C
      exact ENNReal.tsum_set_const C.1 (F C.1)

/-- Expected later volume is seed size plus the expected hit exterior volume. -/
theorem tsum_futureJoinProb_eq_card_add_exterior (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) :
    (∑' v : Fin 6 → ℤ, futureJoinProb L b c A v) =
      (A.card : ℝ≥0∞) +
        ∫⁻ ω, ∑' C : clustersOff A ω,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
              (mergeRate L A C).toReal))) ∂percolationMeasure L c := by
  let hit : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun C =>
    ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) * (mergeRate L A C).toReal)))
  have hAterm : ∑ a ∈ A, futureJoinProb L b c A a = (A.card : ℝ≥0∞) := by
    calc
      ∑ a ∈ A, futureJoinProb L b c A a = ∑ _a ∈ A, (1 : ℝ≥0∞) := by
        exact Finset.sum_congr rfl fun a ha => futureJoinProb_of_mem L b c A ha
      _ = _ := by simp
  have hout : (∑' v : {v : Fin 6 → ℤ // v ∉ A}, futureJoinProb L b c A v) =
      ∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * hit C
        ∂percolationMeasure L c := by
    calc
      (∑' v : {v : Fin 6 → ℤ // v ∉ A}, futureJoinProb L b c A v) =
          ∑' v : {v : Fin 6 → ℤ // v ∉ A},
            ∫⁻ ω, hit (cluster (closeAt A ω) v) ∂percolationMeasure L c := by
        apply tsum_congr
        intro v
        exact futureJoinProb_eq_lintegral_hit L b c A v.property
      _ = ∫⁻ ω, ∑' v : {v : Fin 6 → ℤ // v ∉ A},
            hit (cluster (closeAt A ω) v) ∂percolationMeasure L c := by
        exact (lintegral_tsum fun v =>
          (measurable_hit_cluster L (c - b) A v.property).aemeasurable).symm
      _ = _ := by
        apply lintegral_congr
        intro ω
        exact tsum_exterior_cluster_partition A ω hit
  have hsplit := sum_add_tsum_compl A (futureJoinProb L b c A)
  change (∑ a ∈ A, futureJoinProb L b c A a) +
    (∑' v : {v : Fin 6 → ℤ // v ∉ A}, futureJoinProb L b c A v) = _ at hsplit
  rw [← hsplit, hAterm, hout]

/-- At spatial order zero, the seed moment is the normalized expected wired volume. -/
theorem seedSpatialMoment_zero_eq_ratio_tsum (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    seedSpatialMoment L b c 0 A =
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
        ∑' v, futureJoinProb L b c A v := by
  let n : ℝ≥0∞ := A.card
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast hA.card_pos.ne'
  have hnTop : n ≠ ⊤ := ENNReal.natCast_ne_top _
  have hχc : susceptibility L c ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L c)).ne'
  simp only [seedSpatialMoment, pow_zero, ENNReal.ofReal_one, one_mul,
    Finset.sum_const, nsmul_eq_mul]
  change susceptibility L b / (susceptibility L c * n ^ 2) *
      (n * ∑' v, futureJoinProb L b c A v) =
    susceptibility L b / (susceptibility L c * n) *
      ∑' v, futureJoinProb L b c A v
  rw [pow_two, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv, ENNReal.mul_inv]
    <;> try simp [hn, hnTop, hχc]
  calc
    susceptibility L b * ((susceptibility L c)⁻¹ * (n⁻¹ * n⁻¹)) *
        (n * ∑' v, futureJoinProb L b c A v) =
      susceptibility L b * ((susceptibility L c)⁻¹ * n⁻¹) *
        (n⁻¹ * n) * ∑' v, futureJoinProb L b c A v := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hn hnTop, mul_one, ENNReal.mul_inv]
      all_goals simp [hn, hnTop, hχc]

/-- Positive exterior volume identity, before taking finite real values. -/
theorem seedSpatialMoment_zero_eq_exterior (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    seedSpatialMoment L b c 0 A =
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
        ((A.card : ℝ≥0∞) +
          ∫⁻ ω, ∑' C : clustersOff A ω,
            ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
                (mergeRate L A C).toReal))) ∂percolationMeasure L c) := by
  rw [seedSpatialMoment_zero_eq_ratio_tsum L b c A hA,
    tsum_futureJoinProb_eq_card_add_exterior L b c A]

/-- The first exterior cluster row is the sitewise attachment row. -/
theorem exterior_first_rate_eq_attach_sum (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) :
    (∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C) =
      ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) *
          ((clusterOff A ω x).encard : ℝ≥0∞) := by
  calc
    _ = ∑' C : clustersOff A ω, ∑' x : (C : Set (Fin 6 → ℤ)),
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            ENNReal.ofReal (attachWeight L A x) := by
      apply tsum_congr
      intro C
      rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_mul_left]
    _ = ∑' x : {x : Fin 6 → ℤ // x ∉ A},
          ((cluster (closeAt A ω) x).encard : ℝ≥0∞) *
            ENNReal.ofReal (attachWeight L A x) :=
      Auxiliary49.tsum_clustersOff_vertices A ω
        (fun C x => (C.encard : ℝ≥0∞) * ENNReal.ofReal (attachWeight L A x))
    _ = _ := by
      apply tsum_congr
      intro x
      rw [clusterOff_of_notMem x.property]
      exact mul_comm _ _

/-- The first exterior cluster row is measurable. -/
theorem measurable_exterior_first_rate (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    Measurable fun ω : Bond → Bool =>
      ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C := by
  have heq : (fun ω : Bond → Bool =>
      ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C) =
      fun ω => ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) *
          ((clusterOff A ω x).encard : ℝ≥0∞) := by
    funext ω
    exact exterior_first_rate_eq_attach_sum L A ω
  rw [heq]
  exact Measurable.tsum fun x =>
    measurable_const.mul (Auxiliary49.measurable_off_cluster_card A x)

/-- The first exterior cluster row equals the first attachment moment. -/
theorem lintegral_exterior_first_rate_eq_attachMoment (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) :
    (∫⁻ ω, ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C
      ∂percolationMeasure L β) = attachMoment L β A 1 := by
  simp only [attachMoment, offMoment, pow_one]
  conv_lhs => arg 2; ext ω; rw [exterior_first_rate_eq_attach_sum L A ω]
  calc
    _ = ∑' x : {x : Fin 6 → ℤ // x ∉ A},
          ∫⁻ ω, ENNReal.ofReal (attachWeight L A x) *
            ((clusterOff A ω x).encard : ℝ≥0∞) ∂percolationMeasure L β := by
      apply lintegral_tsum
      intro x
      exact (measurable_const.mul (Auxiliary49.measurable_off_cluster_card A x)).aemeasurable
    _ = _ := by
      apply tsum_congr
      intro x
      rw [lintegral_const_mul _ (Auxiliary49.measurable_off_cluster_card A x)]

/-- The hit probability is bounded by residual intensity times the merger rate. -/
theorem hit_le_rate (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (C : Set (Fin 6 → ℤ)) :
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L A C).toReal))) ≤
      (β : ℝ≥0∞) * mergeRate L A C := by
  have hβ : 0 ≤ (β : ℝ) := β.coe_nonneg
  have hr : 0 ≤ (mergeRate L A C).toReal := ENNReal.toReal_nonneg
  have hreal : 1 - Real.exp (-((β : ℝ) * (mergeRate L A C).toReal)) ≤
      (β : ℝ) * (mergeRate L A C).toReal := by
    have h := Real.add_one_le_exp (-((β : ℝ) * (mergeRate L A C).toReal))
    linarith
  calc
    _ ≤ ENNReal.ofReal ((β : ℝ) * (mergeRate L A C).toReal) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_mul hβ, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_toReal (mergeRate_lt_top L A C).ne]

/-- The expected hit volume is controlled by the first attachment moment. -/
theorem exterior_total_le_attachMoment (L : ℕ) (β δ : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) :
    (∫⁻ ω, ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ENNReal.ofReal (1 - Real.exp (-((δ : ℝ) * (mergeRate L A C).toReal)))
      ∂percolationMeasure L β) ≤
      (δ : ℝ≥0∞) * attachMoment L β A 1 := by
  calc
    _ ≤ ∫⁻ ω, (δ : ℝ≥0∞) *
          (∑' C : clustersOff A ω,
            ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C)
          ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      change (∑' C : clustersOff A ω,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            ENNReal.ofReal (1 - Real.exp (-((δ : ℝ) * (mergeRate L A C).toReal)))) ≤
        (δ : ℝ≥0∞) * ∑' C : clustersOff A ω,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C
      rw [← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro C
      change ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          ENNReal.ofReal (1 - Real.exp (-((δ : ℝ) * (mergeRate L A C).toReal))) ≤
        (δ : ℝ≥0∞) *
          (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C)
      calc
        _ = ENNReal.ofReal (1 - Real.exp (-((δ : ℝ) * (mergeRate L A C).toReal))) *
              ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) := mul_comm _ _
        _ ≤ ((δ : ℝ≥0∞) * mergeRate L A C) *
              ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) := by
          exact mul_le_mul_left (hit_le_rate L δ A C) _
        _ = _ := by ac_rfl
    _ = (δ : ℝ≥0∞) *
          (∫⁻ ω, ∑' C : clustersOff A ω,
            ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C
            ∂percolationMeasure L β) := by
      rw [lintegral_const_mul _ (measurable_exterior_first_rate L A)]
    _ = _ := by rw [lintegral_exterior_first_rate_eq_attachMoment]

/-- The expected exterior volume hit by residual bonds is finite below criticality. -/
theorem exterior_total_lt_top {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0}
    (hβt : (c : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) :
    (∫⁻ ω, ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ENNReal.ofReal (1 - Real.exp (-((((c - b : ℝ≥0) : ℝ)) *
          (mergeRate L A C).toReal))) ∂percolationMeasure L c) < ⊤ := by
  calc
    _ ≤ ((c - b : ℝ≥0) : ℝ≥0∞) * attachMoment L c A 1 :=
      exterior_total_le_attachMoment L c (c - b) A
    _ ≤ ((c - b : ℝ≥0) : ℝ≥0∞) *
          ((A.card : ℝ≥0∞) * susceptibility L c) := by
      gcongr
      exact Auxiliary49.attachMoment_one_le hL c A
    _ < ⊤ := by
      have hχ := susceptibility_lt_top hβt
      finiteness

end Auxiliary57

end Z6

end
